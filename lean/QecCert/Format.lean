import QecCert.PathExec

/-!
# Interchange format, version 1 (parser)

Trusted: a parser bug could make the checker answer about a different problem. The grammar is
strict (single spaces, no leading zeros, no trailing text) and is described in `docs/FORMAT.md`.
Decoding a certificate is *not* trusted: whatever it returns is checked.
-/

namespace QecCert

abbrev Parse := Except String

def nat? (s : String) : Parse Nat :=
  if s.length = 0 || s.length > 18 || !s.all (fun c => '0' ≤ c && c ≤ '9')
      || (s.length > 1 && s.front == '0') then .error s!"bad number '{s.take 24}'"
  else .ok (s.foldl (fun n c => n * 10 + (c.toNat - 48)) 0)

def nats (l : List String) : Parse (List Nat) := l.mapM nat?

/-- Exactly `n` numbers and the rest. -/
def takeExact : Nat → List Nat → List Nat → Parse (List Nat × List Nat)
  | 0, acc, l => .ok (acc.reverse, l)
  | _ + 1, _, [] => .error "truncated list"
  | n + 1, acc, a :: l => takeExact n (a :: acc) l

/-- Read a length-prefixed list; return it and the rest. -/
def counted : List Nat → Parse (List Nat × List Nat)
  | [] => .error "missing length"
  | n :: l => takeExact n [] l

def countedAll (l : List Nat) : Parse (List Nat) := do
  let (a, r) ← counted l
  if r.isEmpty then return a else throw "trailing numbers"

def linesOf (s : String) : Parse (List String) :=
  match (s.splitOn "\n").reverse with
  | "" :: "end" :: l => .ok l.reverse
  | _ => .error (if s.contains '\r' then "file has CRLF line ends, the format asks for LF" else "file must finish with an 'end' line")

def parseDem (s : String) : Parse SDem := do
  match ← linesOf s with
  | "qecdem 1" :: dims :: es =>
    let (m, n, k) ← match dims.splitOn " " with
      | ["dims", m, n, k] => pure (← nat? m, ← nat? n, ← nat? k)
      | _ => throw "bad dims line"
    let cols ← es.toArray.mapM fun l => do
      match l.splitOn " " with
      | "e" :: r =>
        match ← nats r with
        | w :: r =>
          let (d, r) ← counted r
          let o ← countedAll r
          unless d.all (· < m) do throw "detector index out of range"
          return { rows := d ++ o.map (m + ·), w : Col }
        | [] => throw "bad mechanism line"
      | _ => throw "bad mechanism line"
    unless cols.size = n do throw "wrong number of mechanisms"
    let D : SDem := { m, k, cols }
    unless D.wf do throw "malformed error model"
    return D
  | _ => throw "not a 'qecdem 1' file"

structure Shot where
  fired : List Nat
  pred : List Nat

def parseShots (D : SDem) (s : String) : Parse (Array Shot) := do
  match ← linesOf s with
  | "qecshots 1" :: es => es.toArray.mapM fun l => do
    match l.splitOn " " with
    | "s" :: r =>
      let (fired, r) ← counted (← nats r)
      let pred ← countedAll r
      unless shotWf D fired pred do throw "malformed shot"
      return { fired, pred }
    | _ => throw "bad shot line"
  | _ => throw "not a 'qecshots 1' file"

/-- A certificate line is a sequence of segments: a letter followed by numbers, separated by single
spaces. Same rules for numbers as `nat?`, read byte by byte because certificates are long. -/
partial def segments (b : ByteArray) : Parse (List (Char × List Nat)) := start 0 []
where
  start (i : Nat) (done : List (Char × List Nat)) : Parse (List (Char × List Nat)) :=
    if h : i < b.size then
      let c := b[i]
      if (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) then
        after (i + 1) (Char.ofNat c.toNat) [] done
      else .error "letter expected"
    else .error "empty segment"
  /-- just behind a complete token -/
  after (i : Nat) (tag : Char) (acc : List Nat) (done : List (Char × List Nat)) :
      Parse (List (Char × List Nat)) :=
    if h : i < b.size then
      if b[i] != 32 then .error "space expected"
      else if h' : i + 1 < b.size then
        let c := b[i + 1]
        if 48 ≤ c && c ≤ 57 then number (i + 2) (c.toNat - 48) 1 tag acc done
        else start (i + 1) ((tag, acc.reverse) :: done)
      else .error "trailing space"
    else .ok ((tag, acc.reverse) :: done).reverse
  number (i v digits : Nat) (tag : Char) (acc : List Nat) (done : List (Char × List Nat)) :
      Parse (List (Char × List Nat)) :=
    if h : i < b.size then
      let c := b[i]
      if 48 ≤ c && c ≤ 57 then
        if digits ≥ 18 || v = 0 then .error "bad number"
        else number (i + 1) (v * 10 + (c.toNat - 48)) (digits + 1) tag acc done
      else after i tag (v :: acc) done
    else after i tag (v :: acc) done

/-- Add the twist of every observable row that `u` contains. -/
def addTwist (twist : List (Nat × List Nat)) (u : List Nat) : List Nat :=
  twist.foldl (fun u' (o, t) => if u.contains o then t ++ u' else u') u

/-- `c` items, each `y len r₁ … r_len`, or `arity y len r₁ … r_len` if `tree`. An item of a tree that
owns the row of an observable also gets the twist of that observable (a fixed set of detector rows). -/
def items (twist : List (Nat × List Nat)) (tree : Bool) : Nat → List Nat → Parse (List Node)
  | 0, [] => .ok []
  | 0, _ => .error "trailing numbers"
  | c + 1, l => do
    let (arity, l) ← match tree, l with
      | true, a :: l => pure (a, l)
      | true, [] => throw "truncated packing"
      | false, l => pure (0, l)
    match l with
    | [] => throw "truncated packing"
    | y :: l =>
      let (u, r) ← counted l
      return { arity, y, own := if tree then addTwist twist u else u } :: (← items twist tree c r)

/-- `c` links, each `y len r₁ … r_len`, with twists as in a tree. -/
def links (twist : List (Nat × List Nat)) : Nat → List Nat → Parse (List Link)
  | 0, [] => .ok []
  | 0, _ => .error "trailing numbers"
  | _ + 1, [] => .error "truncated chain"
  | c + 1, y :: l => do
    let (u, r) ← counted l
    return { y, own := addTwist twist u } :: (← links twist c r)

def parsePacking (twist : List (Nat × List Nat)) : List (Char × List Nat) → Parse SPacking
  | [('P', c :: l)] => return { items := ← items twist false c l }
  | [('T', c :: l)] => return { items := ← items twist true c l }
  | [('C', c :: l)] => return { chain := ← links twist c l }
  | [('C', c :: l), ('T', c' :: l')] =>
    return { chain := ← links twist c l, items := ← items twist true c' l' }
  | _ => throw "unknown packing encoding"

/-- Parts of one shot; each of `w c h a` at most once, one `o` per observable. -/
def parseCert (twist : List (Nat × List Nat)) (ls : List String) : Parse Cert :=
  ls.foldlM (init := {}) fun c l => do
    match ← segments l.toUTF8 with
    | [('w', r)] =>
      unless c.witness.isNone do throw "repeated part"
      return { c with witness := some (← countedAll r) }
    | [('c', r)] =>
      unless c.counter.isNone do throw "repeated part"
      return { c with counter := some (← countedAll r) }
    | ('h', []) :: r =>
      unless c.synd.isNone do throw "repeated part"
      return { c with synd := some (← parsePacking twist r) }
    | ('a', []) :: r =>
      unless c.same.isNone do throw "repeated part"
      return { c with same := some (← parsePacking twist r) }
    | ('o', []) :: r => return { c with opp := some (c.opp.getD [] ++ [← parsePacking twist r]) }
    | _ => throw "unknown part"

/-- Certificate for a path of models. Either `at p q` and the parts of an ordinary certificate, or a tree in postfix order: a leaf
is a line `w` and, for each of its two ends, a line `l` or `r` per observable; a line `s` joins the last two trees. -/
def parsePath (twist : List (Nat × List Nat)) (ls : List String) : Parse PathCert := do
  match ls with
  | [] => return .nothing
  | first :: rest =>
    match first.splitOn " " with
    | "at" :: r =>
      match ← nats r with
      | [p, q] => return .refute p q (← parseCert twist rest)
      | _ => throw "bad model"
    | _ =>
      let trees : List Path ← ls.foldlM (init := []) fun st l => do
        if l == "s" then
          match st with
          | b :: a :: st => return .split a b :: st
          | _ => throw "bad tree"
        else
          match ← segments l.toUTF8, st with
          | [('w', r)], st => return .leaf (← countedAll r) [] [] :: st
          | ('l', []) :: r, .leaf W a b :: st => return .leaf W (a ++ [← parsePacking twist r]) b :: st
          | ('r', []) :: r, .leaf W a b :: st => return .leaf W a (b ++ [← parsePacking twist r]) :: st
          | _, _ => throw "unknown part"
      match trees with
      | [t] => return .constant t
      | _ => throw "bad tree"

end QecCert
