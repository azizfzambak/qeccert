/-!
# Executable checker (no Mathlib)

Rows are numbered `0 .. m-1` for detectors and `m .. m+k-1` for observables.
Every list of indices is read modulo 2.
-/

namespace QecCert

/-- One error mechanism: the rows it flips and its (doubled) weight. -/
structure Col where
  rows : List Nat
  w : Nat
deriving Repr, DecidableEq

/-- Sparse detector error model. -/
structure SDem where
  m : Nat
  k : Nat
  cols : Array Col
deriving Repr

/-- One item of a packing in postfix form: the item's row set is the sum (mod 2) of `own` and of the
sets of the last `arity` items not yet used by a later one. With `arity = 0` this is a plain list of
rows; with larger arities a laminar family is stored, and checked, as a tree. -/
structure Node where
  arity : Nat := 0
  y : Nat
  own : List Nat
deriving Repr, DecidableEq

/-- One link of a chain. The row set of link `i` is the sum (mod 2) of `own` over links `0 … i`. -/
structure Link where
  y : Nat
  own : List Nat
deriving Repr, DecidableEq

/-- A packing: a chain (one long nested sequence of sets, checked in a single sweep) and further items. -/
structure SPacking where
  chain : List Link := []
  items : List Node := []
deriving Repr, DecidableEq

/-- Per-shot certificate. Every part is optional and untrusted. -/
structure Cert where
  /-- one packing per observable, on the opposite-bit systems -/
  opp : Option (List SPacking) := none
  /-- the decoder's correction -/
  witness : Option (List Nat) := none
  /-- packing on the syndrome-only system -/
  synd : Option SPacking := none
  /-- a lighter fault in another class -/
  counter : Option (List Nat) := none
  /-- packing on the same-class system -/
  same : Option SPacking := none

/-- What checking an explicit fault yields. -/
structure Found where
  /-- its weight -/
  w : Nat
  /-- its number of mechanisms -/
  size : Nat
  /-- is it in the predicted class? -/
  same : Bool

/-- `size` is the number of mechanisms of the explicit fault behind the verdict. It is what the transfer
to unrounded weights needs (`Real.lean`). -/
inductive Verdict
  | correct (Γ wHat size : Nat) (witnessOptimal : Bool)
  | wrong (wPrime Λ size : Nat)
  | radiusOnly (Γ : Nat)
  /-- some supplied part of the certificate is invalid -/
  | rejected
deriving Repr, DecidableEq

def SDem.col (D : SDem) (j : Nat) : Col := D.cols.getD j ⟨[], 0⟩

/-- Row `r` of `[H ; L]` as a list of mechanisms. -/
def SDem.row (D : SDem) (r : Nat) : List Nat :=
  (List.range D.cols.size).filter fun j => (D.col j).rows.count r % 2 = 1

/-- All rows; computed once per DEM. -/
def SDem.adj (D : SDem) : Array (List Nat) :=
  Array.ofFn (n := D.m + D.k) fun r => D.row r

/-- Flip the bits at the given positions. -/
def toggle (a : Array Bool) (js : List Nat) : Array Bool :=
  js.foldl (fun a j => a.modify j (! ·)) a

/-- Add `y` to the load of every marked mechanism in `js`, clearing the marks and collecting the
marked mechanisms in `sup`. Fails as soon as a capacity is exceeded. -/
def flush (cap : Nat → Nat) (y : Nat) : List Nat → Array Bool → Array Nat → List Nat →
    Option (Array Bool × Array Nat × List Nat)
  | [], mk, ld, sup => some (mk, ld, sup)
  | j :: js, mk, ld, sup =>
    if mk.getD j false then
      let t := ld.getD j 0 + y
      if t ≤ cap j then
        flush cap y js (mk.modify j fun _ => false) (ld.modify j fun _ => t) (j :: sup)
      else none
    else flush cap y js mk ld sup

/-- Parity of a row combination against a right-hand side. -/
def parity (rhs : Nat → Bool) (u : List Nat) : Bool :=
  u.foldl (fun b r => b ^^ rhs r) false

/-- Check the items of a packing one after the other; returns the value.
The stack holds, for every unused item, its support (as mechanisms) and its parity. -/
def checkItems (cap : Nat → Nat) (adj : Array (List Nat)) (allowed rhs : Nat → Bool) :
    List Node → List (List Nat × Bool) → Array Bool → Array Nat → Nat → Option Nat
  | [], _, _, _, v => some v
  | p :: P, st, mk, ld, v =>
    let sub := st.take p.arity
    let par := sub.foldl (fun b c => b ^^ c.2) (parity rhs p.own)
    if p.own.all allowed && par then
      let js := sub.flatMap (·.1) ++ p.own.flatMap fun r => adj.getD r []
      match flush cap p.y js (toggle mk js) ld [] with
      | none => none
      | some (mk', ld', sup) =>
        checkItems cap adj allowed rhs P ((sup, par) :: st.drop p.arity) mk' ld' (v + p.y)
    else none

/-- Bookkeeping of a sweep along a chain. If mechanism `j` is cut by the current link, `on[j]` is set and
`start[j]` is the total multiplicity before it was last switched on; `load[j]` counts earlier stretches. -/
structure Sweep where
  on : Array Bool
  start : Array Nat
  load : Array Nat

/-- Switch the mechanisms of `js` when the total multiplicity so far is `Y`. -/
def flipGo (Y : Nat) : List Nat → Array Bool → Array Nat → Array Nat → Sweep
  | [], on, start, load => ⟨on, start, load⟩
  | j :: js, on, start, load =>
    if on.getD j false then
      let t := Y - start.getD j 0
      flipGo Y js (on.modify j fun _ => false) start (load.modify j (· + t))
    else flipGo Y js (on.modify j fun _ => true) (start.modify j fun _ => Y) load

def flip (Y : Nat) (js : List Nat) (s : Sweep) : Sweep := flipGo Y js s.on s.start s.load

def sweep (adj : Array (List Nat)) (allowed rhs : Nat → Bool) :
    List Link → Bool → Nat → Sweep → Option (Nat × Sweep)
  | [], _, Y, s => some (Y, s)
  | l :: ls, par, Y, s =>
    let par' := par ^^ parity rhs l.own
    if l.own.all allowed && par' then
      sweep adj allowed rhs ls par' (Y + l.y) (l.own.foldl (fun s r => flip Y (adj.getD r []) s) s)
    else none

/-- Load of the whole chain on mechanism `j`. -/
def Sweep.total (s : Sweep) (Y j : Nat) : Nat :=
  s.load.getD j 0 + if s.on.getD j false then Y - s.start.getD j 0 else 0

def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

def checkPacking (D : SDem) (adj : Array (List Nat)) (allowed rhs : Nat → Bool) (P : SPacking) :
    Option Nat :=
  let n := D.cols.size
  let no := Array.replicate n false
  let zero := Array.replicate n 0
  match P.chain with
  | [] => checkItems (fun j => (D.col j).w) adj allowed rhs P.items [] no zero 0
  | chain =>
    match sweep adj allowed rhs chain false 0 ⟨no, zero, zero⟩ with
    | none => none
    | some (Y, s) =>
      if allBelow (fun j => decide (s.total Y j ≤ (D.col j).w)) n then
        checkItems (fun j => (D.col j).w - s.total Y j) adj allowed rhs P.items [] no zero Y
      else none

/-- Right-hand side `[s ; lhat]` as a bit array. -/
def rhsBits (D : SDem) (fired pred : List Nat) : Array Bool :=
  toggle (Array.replicate (D.m + D.k) false) (fired ++ pred.map (D.m + ·))

/-- Packing for observable `i` on the opposite-bit system. -/
def checkOpp (D : SDem) (adj : Array (List Nat)) (b : Array Bool) (i : Nat) (P : SPacking) :
    Option Nat :=
  checkPacking D adj (fun r => decide (r < D.m) || r == D.m + i)
    (fun r => b.getD r false ^^ (r == D.m + i)) P

def checkSynd (D : SDem) (adj : Array (List Nat)) (b : Array Bool) (P : SPacking) : Option Nat :=
  checkPacking D adj (fun r => decide (r < D.m)) (fun r => b.getD r false) P

def checkSame (D : SDem) (adj : Array (List Nat)) (b : Array Bool) (P : SPacking) : Option Nat :=
  checkPacking D adj (fun r => decide (r < D.m + D.k)) (fun r => b.getD r false) P

/-- Minimum over the observables `i, i+1, …, k-1`; there must be exactly one packing for each. -/
def checkRadius (D : SDem) (adj : Array (List Nat)) (b : Array Bool) :
    Nat → List SPacking → Option Nat
  | _, [] => none
  | i, [P] => if i + 1 = D.k then checkOpp D adj b i P else none
  | i, P :: Q :: Ps =>
    match checkOpp D adj b i P, checkRadius D adj b (i + 1) (Q :: Ps) with
    | some x, some y => some (min x y)
    | _, _ => none

/-- Strictly increasing, all below `n`. -/
def sortedBelow (n : Nat) : List Nat → Bool
  | [] => true
  | [a] => decide (a < n)
  | a :: b :: l => decide (a < b) && sortedBelow n (b :: l)

/-- Check that a fault has the given syndrome. -/
def checkFault (D : SDem) (b : Array Bool) (e : List Nat) : Option Found :=
  let d := toggle b (e.flatMap fun j => (D.col j).rows)
  if sortedBelow D.cols.size e && (List.range D.m).all fun r => ! d.getD r false then
    some { w := (e.map fun j => (D.col j).w).sum, size := e.length,
           same := (List.range D.k).all fun i => ! d.getD (D.m + i) false }
  else none

/-- Shape conditions on a DEM: known rows, no repeats, at least one observable. -/
def SDem.wf (D : SDem) : Bool :=
  decide (0 < D.k) && D.cols.all fun c => sortedBelow (D.m + D.k) c.rows

/-- Shape conditions on a shot. -/
def shotWf (D : SDem) (fired pred : List Nat) : Bool :=
  sortedBelow D.m fired && sortedBelow D.k pred

/-- Run a check on an optional part: `none` means the part is present and invalid. -/
def optCheck {α β : Type} (f : α → Option β) : Option α → Option (Option β)
  | none => some none
  | some a => (f a).map some

/-- Combine the validated parts. -/
def combine (Γ : Option Nat) (wit : Option Found) (syn : Option Nat)
    (ctr : Option Found) (same : Option Nat) : Verdict :=
  match Γ, wit with
  | some g, some ⟨wt, c, true⟩ =>
    if wt < g then .correct g wt c (decide (syn = some wt)) else fallback g ctr same
  | some g, _ => fallback g ctr same
  | none, _ => fallback 0 ctr same
where
  fallback (g : Nat) (ctr : Option Found) (same : Option Nat) : Verdict :=
    match ctr, same with
    | some ⟨wt, c, false⟩, some l => if wt < l then .wrong wt l c else .radiusOnly g
    | _, _ => .radiusOnly g

/-- The checker, with the row lists passed in so that they are computed once per DEM. -/
def verdictWith (D : SDem) (adj : Array (List Nat)) (fired pred : List Nat) (c : Cert) : Verdict :=
  if shotWf D fired pred then
  let b := rhsBits D fired pred
  match optCheck (checkRadius D adj b 0) c.opp, optCheck (checkFault D b) c.witness,
      optCheck (checkSynd D adj b) c.synd, optCheck (checkFault D b) c.counter,
      optCheck (checkSame D adj b) c.same with
  | some g, some wt, some syn, some ctr, some same => combine g wt syn ctr same
  | _, _, _, _, _ => .rejected
  else .rejected

def verdict (D : SDem) (fired pred : List Nat) (c : Cert) : Verdict :=
  verdictWith D D.adj fired pred c

end QecCert
