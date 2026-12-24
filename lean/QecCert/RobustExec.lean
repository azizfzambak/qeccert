import QecCert.Exec

/-!
# Robust verdicts: executable part (no Mathlib)

Every weight is only known to lie in an interval, `lo ≤ w ≤ hi`. For a fixed fault `W`, the whole box of models is decided by
one of them, its corner: weight `hi` on the mechanisms of `W`, `lo` on all others. A certificate is an ordinary one for the
corner of the fault that it lists itself, so nothing about corners has to be written into the file.
-/

namespace QecCert

/-- `base` with the weights of `other` on the mechanisms in `W`. -/
def corner (base other : SDem) (W : List Nat) : SDem :=
  { base with cols := W.foldl (fun a j => a.modify j fun c => { c with w := (other.col j).w }) base.cols }

/-- Same mechanisms, and no lower weight above its upper weight. -/
def isBox (lo hi : SDem) : Bool :=
  decide (lo.m = hi.m) && decide (lo.k = hi.k) && decide (lo.cols.size = hi.cols.size) &&
    (List.range lo.cols.size).all fun j => decide ((lo.col j).rows = (hi.col j).rows) && decide ((lo.col j).w ≤ (hi.col j).w)

inductive Robust where
  /-- in every model of the box all lightest faults are in the predicted class, with at least this gap -/
  | correct (gap : Nat)
  /-- in no model of the box is a lightest fault in the predicted class; at least this margin -/
  | wrong (gap : Nat)
  /-- in some model of the box no lightest fault is in the predicted class; margin there -/
  | refutable (gap : Nat)
  /-- valid certificate, no statement -/
  | undecided
  | rejected
deriving Repr, DecidableEq

/-- Margin of a `correct` verdict. -/
def Verdict.correctGap : Verdict → Option Nat
  | .correct g w _ _ => some (g - w)
  | .wrong _ _ _ => none
  | .radiusOnly _ => none
  | .rejected => none

/-- Margin of a `wrong` verdict. -/
def Verdict.wrongGap : Verdict → Option Nat
  | .correct _ _ _ _ => none
  | .wrong w l _ => some (l - w)
  | .radiusOnly _ => none
  | .rejected => none

def Verdict.isRejected : Verdict → Bool
  | .correct _ _ _ _ => false
  | .wrong _ _ _ => false
  | .radiusOnly _ => false
  | .rejected => true

/-- `adj` is the row table of `lo`; every corner has the same rows. A certificate that lists a counterexample `F` is tried at the
corner that is worst for `F` (then the prediction is wrong everywhere) and at the one that is best for `F` (wrong there). -/
def robustVerdictWith (lo hi : SDem) (adj : Array (List Nat)) (fired pred : List Nat) (c : Cert) : Robust :=
  match c.counter, c.witness with
  | some F, _ =>
    let worst := verdictWith (corner lo hi F) adj fired pred c
    match worst.wrongGap with
    | some g => .wrong g
    | none =>
      let best := verdictWith (corner hi lo F) adj fired pred c
      match best.wrongGap with
      | some g => .refutable g
      | none => if worst.isRejected && best.isRejected then .rejected else .undecided
  | none, some W =>
    let v := verdictWith (corner lo hi W) adj fired pred c
    match v.correctGap with
    | some g => .correct g
    | none => if v.isRejected then .rejected else .undecided
  | none, none => .undecided

def robustVerdict (lo hi : SDem) (fired pred : List Nat) (c : Cert) : Robust :=
  robustVerdictWith lo hi lo.adj fired pred c

end QecCert
