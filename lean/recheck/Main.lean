import Recheck
open QecCert.Recheck

/-- `0.00123` or `1.5e-05` as an exact fraction: numerator and denominator (a power of ten). -/
def decimal (t : String) : Option (Nat × Nat) := do
  let (m, e) ← match t.splitOn "e" with
    | [m] => some (m, (0 : Int))
    | [m, e] => do some (m, ← ((e.dropWhile (· == '+')).toString).toInt?)
    | _ => none
  let (i, f) ← match m.splitOn "." with
    | [i] => some (i, "")
    | [i, f] => some (i, f)
    | _ => none
  let d ← (i ++ f).toNat?
  let k : Int := f.length - e
  if k ≥ 0 then some (d, 10 ^ k.toNat) else some (d * 10 ^ (-k).toNat, 1)

/-- One line of a flat detector error model: a mechanism, or the largest detector that is declared. -/
def line (t : String) : Except String (Option Mech × Nat) := do
  match (t.splitOn " ").filter (· ≠ "") with
  | [] => return (none, 0)
  | h :: targets =>
    if h.startsWith "error(" then
      let some (a, d) := decimal (((h.drop 6).dropEnd 1).toString) | throw s!"bad probability: {t}"
      if a ≥ d then throw s!"probability not below 1: {t}"
      let mut f := 0
      let mut n := 0
      for x in targets do
        if x == "^" then continue
        let some k := ((x.drop 1).toString).toNat? | throw s!"bad target: {t}"
        if x.startsWith "D" then f := f ^^^ (1 <<< (k + 1)); n := max n (k + 1)
        else if x == "L0" then f := f ^^^ 1
        else throw s!"bad target: {t}"
      return (some ⟨f, a, d - a⟩, n)
    else if h.startsWith "detector" || h.startsWith "logical_observable" then
      let mut n := 0
      for x in targets do
        if x.startsWith "D" then n := max n ((((x.drop 1).toString).toNat?.getD 0) + 1)
      return (none, n)
    else throw s!"unsupported line: {t}"

def readModel (text : String) : Except String (List Mech × Nat) := do
  let mut ms := #[]
  let mut n := 0
  for t in text.splitOn "\n" do
    let (m, k) ← line t.trimAscii.toString
    if let some m := m then ms := ms.push m
    n := max n k
  return (ms.toList, n)

/-- Detection events of a shot from Stim's `b8` format. -/
def events (b : ByteArray) (n shot : Nat) : Nat := Id.run do
  let w := (n + 7) / 8
  let mut s := 0
  for i in [0:w] do s := s ||| (b.get! (shot * w + i)).toNat <<< (8 * i)
  return s

def pairs : List Nat → List Nat
  | k :: e :: l => k <<< e :: pairs l
  | _ => []

/-- `recheck MODEL.dem EVENTS.b8 HINTS` prints for every line of advice: shot, class, `proven` or `not`, milliseconds.
`recheck --risk MODEL.dem EVENTS.b8 HINTS` prints instead of the word an upper limit on the probability that the class
is wrong, in units of 10^-12, or `none`.
`recheck --print MODEL.dem` prints the model as it was read, `recheck --weights MODEL.dem S` both class weights of a
tiny model by the definition itself (exponential time). -/
def main (args : List String) : IO UInt32 := do
  if let ["--print", dem] := args then
    match readModel (← IO.FS.readFile dem) with
    | .ok (ms, n) =>
      IO.println n
      for m in ms do IO.println s!"{m.flip} {m.a} {m.b}"
      return 0
    | .error e => IO.eprintln e; return 2
  if let ["--weights", dem, s] := args then
    match readModel (← IO.FS.readFile dem) with
    | .ok (ms, _) => IO.println s!"{classWeight ms s.toNat! 0} {classWeight ms s.toNat! 1}"; return 0
    | .error e => IO.eprintln e; return 2
  let risk := args.head? == some "--risk"
  let args := if risk then args.drop 1 else args
  let [dem, ev, hints] := args | IO.eprintln "usage: recheck MODEL.dem EVENTS.b8 HINTS"; return 2
  let (ms, n) ← match readModel (← IO.FS.readFile dem) with
    | .ok r => pure r
    | .error e => IO.eprintln e; return 2
  let b ← IO.FS.readBinFile ev
  let srt := prepare ms
  IO.println s!"# {ms.length} mechanisms, {n} detectors"
  let out ← IO.getStdout
  for t in (← IO.FS.readFile hints).splitOn "\n" do
    match t.splitOn " " with
    | shot :: a :: level :: bu :: bd :: _ :: rest =>
      let l := (rest.map fun x => x.toNat!).toArray
      let h : Hint := ⟨decide (level.toNat! ≥ 4), (l.extract 0 n).toList, bu.toNat!, pairs (l.extract n (3 * n)).toList, bd.toNat!,
        pairs (l.extract (3 * n) (5 * n)).toList⟩
      let i := shot.toNat!
      if (i + 1) * ((n + 7) / 8) > b.size then IO.eprintln s!"no shot {i}"; return 2
      let t0 ← IO.monoMsNow
      if risk then
        let r := riskSorted srt n (events b n i) a.toNat! h
        out.putStr s!"{i} {a} {(r.map toString).getD "none"} "
        let t1 ← IO.monoMsNow
        out.putStrLn s!"{t1 - t0}"
        out.flush
        continue
      let r := checkSorted srt n (events b n i) a.toNat! h
      let word := if r then "proven" else "not"
      out.putStr s!"{i} {a} {word} "
      let t1 ← IO.monoMsNow
      out.putStrLn s!"{t1 - t0}"
      out.flush
    | _ => pure ()
  return 0
