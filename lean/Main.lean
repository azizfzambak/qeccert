import QecCert.RobustExec
import QecCert.Format
import QecCert.Sha256

/-!
`qeccheck DEM SHOTS CERT [OTHER] [--path=E] [--quiet] [--time]`
`qeccheck DEM SHOTS CERT --point=FILE … --direction=FILE … [--quiet] [--time]`

Prints one verdict per shot. With OTHER, an error model with the same mechanisms, DEM and OTHER give the lower and the upper weights,
and the verdicts are the robust ones (`robustVerdict`): they hold for every choice of weights in between. A shot may also carry a branch certificate (`hybridVerdict`). With OTHER and `--path=E`,
the verdicts are those of `pathVerdict` for all models `a * DEM + b * OTHER`, weights in both files being rounded down by at most `E`
units. With `--point` and `--direction`, the verdicts are those of `coneVerdict` and `coneRefutes` for the set that these models generate;
DEM then only names the mechanisms, its weights play no role. Exit code 0: all files well formed and no shot rejected;
1: at least one shot rejected; 2: a file is malformed or a hash does not match.
`--time` appends, in nanoseconds, the time for the verdict and the time for the whole shot (reading its
lines, parsing, checking). Start-up, reading and hashing model and shots, and the row table are batch setup.
-/

open QecCert

def getOk {α : Type} (what : String) : Parse α → IO α
  | .ok a => pure a
  | .error e => throw <| IO.userError s!"{what}: {e}"

def chomp (l : String) : IO String :=
  if l.endsWith "\n" then pure (l.dropEnd 1).toString else throw <| IO.userError "cert: truncated line"

def showVerdict : Verdict → String
  | .correct g w n o => s!"correct {g} {w} {n} {if o then "optimal" else "-"}"
  | .wrong w l n => s!"wrong {w} {l} {n}"
  | .radiusOnly g => s!"radius {g}"
  | .rejected => "rejected"

def showRobust : Robust → String
  | .correct g => s!"correct {g}"
  | .wrong g => s!"wrong {g}"
  | .refutable g => s!"refutable {g}"
  | .undecided => "undecided"
  | .rejected => "rejected"

def showPath : PathVerdict → String
  | .constant => "constant"
  | .refutable p q => s!"refutable {p} {q}"
  | .undecided => "undecided"
  | .rejected => "rejected"

/-- What the second model means. -/
inductive Family where
  | single
  | box (upper : SDem) (big : Nat)
  | path (other : SDem) (e : Nat)
  | span (gens aligned : Gens)

/-- Parse the parts of a shot. The result, when called, checks them and gives the text of the verdict and the counter it belongs to. -/
def judge (D : SDem) (fam : Family) (adj : Array (List Nat)) (s : Shot) (twist : List (Nat × List Nat)) (parts : List String) :
    Parse (Unit → String × Nat) := do
  match fam with
  | .single =>
    let c ← parseCert twist parts
    return fun _ =>
      let v := verdictWith D adj s.fired s.pred c
      (showVerdict v, match v with
        | .correct _ _ _ true => 0 | .correct _ _ _ false => 1 | .wrong _ _ _ => 2 | .radiusOnly _ => 3 | .rejected => 4)
  | .box U big =>
    if let some first := parts.head? then
      if first.startsWith "branch " then
        let (g, t) ← parseBranch twist (first.drop 7).toString parts.tail
        return fun _ => if hybridVerdictWith D U adj big s.fired s.pred g t then (showRobust (.correct g), 0) else ("rejected", 4)
    let c ← parseCert twist parts
    return fun _ =>
      let v := robustVerdictWith D U adj s.fired s.pred c
      (showRobust v, match v with
        | .correct _ => 0 | .wrong _ => 1 | .refutable _ => 2 | .undecided => 3 | .rejected => 4)
  | .path B e =>
    let c ← parsePath twist parts
    return fun _ =>
      let v := pathVerdictWith D B adj e s.fired s.pred c
      (showPath v, match v with
        | .constant => 0 | .refutable _ _ => 1 | .undecided => 2 | .rejected => 4)
  | .span gens gs =>
    match ← parseCone twist parts with
    | .nothing => return fun _ => ("undecided", 2)
    | .holds t => return fun _ => if coneVerdictWith D gens gs adj s.fired s.pred t then ("holds", 0) else ("rejected", 4)
    | .fails c F t =>
      return fun _ => if coneRefutes D gens s.fired s.pred c F t then (String.intercalate " " ("fails" :: c.map toString), 1) else ("rejected", 4)

partial def takeTwists (h : IO.FS.Handle) (acc : List (Nat × List Nat)) :
    IO (List (Nat × List Nat) × String) := do
  let l ← chomp (← h.getLine)
  match l.splitOn " " with
  | "twist" :: r =>
    match ← getOk "cert" (nats r) with
    | o :: r => takeTwists h ((o, ← getOk "cert" (countedAll r)) :: acc)
    | [] => throw <| IO.userError "cert: bad twist"
  | _ => return (acc, l)

/-- Read lines up to the next `shot` or `end`. -/
partial def takeParts (h : IO.FS.Handle) (acc : List String) : IO (List String × String) := do
  let l ← chomp (← h.getLine)
  if l == "end" || l.startsWith "shot " then return (acc.reverse, l) else takeParts h (l :: acc)

def readText (path : String) : IO (String × String) := do
  let b ← IO.FS.readBinFile path
  match String.fromUTF8? b with
  | some s => return (s, Sha256.digest b)
  | none => throw <| IO.userError s!"{path}: not UTF-8"

def run (dem shots cert : String) (other : Option String) (path : Option Nat) (span : List (String × Bool)) (quiet time : Bool) : IO UInt32 := do
  let out ← IO.getStdout
  let t0 ← IO.monoNanosNow
  let (demS, demH) ← readText dem
  let D ← getOk "dem" (parseDem demS)
  let adj := D.adj
  let (shotS, shotH) ← readText shots
  let S ← getOk "shots" (parseShots D shotS)
  let h ← IO.FS.Handle.mk cert .read
  unless (← chomp (← h.getLine)) == "qeccert 1" do throw <| IO.userError "cert: not a 'qeccert 1' file"
  unless (← chomp (← h.getLine)) == s!"dem {demH}" do throw <| IO.userError "cert: error-model hash mismatch"
  unless (← chomp (← h.getLine)) == s!"shots {shotH}" do throw <| IO.userError "cert: shots hash mismatch"
  let fam ← match other, path with
    | none, none =>
      if span.isEmpty then pure Family.single else
      let gens ← span.mapM fun (file, point) => do
        let (gS, gH) ← readText file
        let G ← getOk file (parseDem gS)
        unless sameShape D G do throw <| IO.userError s!"{file}: not the same mechanisms"
        unless (← chomp (← h.getLine)) == s!"{if point then "point" else "direction"} {gH}" do
          throw <| IO.userError "cert: not for this set of models"
        pure (G, point)
      unless gens.any (·.2) do throw <| IO.userError "at least one --point is needed"
      pure (Family.span gens (align D gens))
    | none, some _ => throw <| IO.userError "--path needs a second model"
    | some file, some e => do
      let (otS, otH) ← readText file
      let B ← getOk "other" (parseDem otS)
      unless sameShape D B do throw <| IO.userError "other: not the same mechanisms"
      unless (← chomp (← h.getLine)) == s!"path {e} {otH}" do throw <| IO.userError "cert: not for this second model and rounding"
      pure (Family.path B e)
    | some file, none => do
      let (upS, upH) ← readText file
      let U ← getOk "upper" (parseDem upS)
      unless isBox D U do throw <| IO.userError "upper: not the same mechanisms, or a weight below the lower one"
      unless (← chomp (← h.getLine)) == s!"upper {upH}" do throw <| IO.userError "cert: hash mismatch of the upper weights"
      pure (Family.box U (bigWeight U))
  let (twist, first) ← takeTwists h []
  let mut line := first
  let mut counts : Array Nat := #[0, 0, 0, 0, 0]
  if adj.size != D.m + D.k then throw <| IO.userError "internal: adjacency size"
  let t1 ← IO.monoNanosNow
  for hi : i in [0:S.size] do
    unless line == s!"shot {i}" do throw <| IO.userError s!"cert: expected 'shot {i}'"
    let a ← IO.monoNanosNow
    let (parts, next) ← takeParts h []
    line := next
    let shot := S[i]
    let parsed := judge D fam adj shot twist parts
    let ok ← IO.lazyPure fun _ => parsed.isOk
    let p ← IO.monoNanosNow
    let ((v, slot), why) := match ok, parsed with
      | _, .ok check => (check (), "")
      | _, .error e => (("rejected", 4), " " ++ e)
    counts := counts.modify slot (· + 1)
    let b ← IO.monoNanosNow
    unless quiet do
      out.putStrLn (s!"{i} {v}{why}" ++ if time then s!" {b - p} {b - a}" else "")
  unless line == "end" do throw <| IO.userError "cert: expected 'end'"
  unless (← h.getLine) == "" do throw <| IO.userError "cert: text after 'end'"
  let names := match fam with
    | .single => ["correct+optimal", "correct", "wrong", "radius-only", "rejected"]
    | .box _ _ => ["correct", "wrong", "refutable", "undecided", "rejected"]
    | .path _ _ => ["constant", "refutable", "undecided", "-", "rejected"]
    | .span _ _ => ["holds", "fails", "undecided", "-", "rejected"]
  out.putStrLn <| s!"# shots {S.size}" ++ String.join (names.zip counts.toList |>.map fun (n, c) => s!" {n} {c}")
  if time then out.putStrLn s!"# batch setup {(t1 - t0) / 1000} us"
  return if counts[4]! == 0 then 0 else 1

def usage := "usage: qeccheck DEM SHOTS CERT [OTHER] [--path=E] [--quiet] [--time]\n       qeccheck DEM SHOTS CERT --point=FILE … [--direction=FILE …] [--quiet] [--time]"

def main (args : List String) : IO UInt32 := do
  let flags := args.filter (·.startsWith "--")
  let (paths, flags) := flags.partition (·.startsWith "--path=")
  let (span, plain) := flags.partition fun f => f.startsWith "--point=" || f.startsWith "--direction="
  match args.filter (!·.startsWith "--"), plain.all (["--quiet", "--time"].contains ·) with
  | d :: s :: c :: other, true =>
    if other.length > 1 || paths.length > 1 || (!span.isEmpty && !(other.isEmpty && paths.isEmpty)) then IO.eprintln usage; return 2
    try
      let path ← paths.head?.mapM fun f => getOk "--path" (nat? (f.drop 7).toString)
      run d s c other.head? path (span.map fun f => ((f.dropWhile (· != '=')).drop 1 |>.toString, f.startsWith "--point=")) (plain.contains "--quiet") (plain.contains "--time")
    catch e => IO.eprintln s!"REJECTED {e}"; return 2
  | _, _ => IO.eprintln usage; return 2
