import QecCert.Exec

/-!
# Verdicts along a path of models: executable part (no Mathlib)

Two models `A` and `B` with the same mechanisms span the models `a * A + b * B` with `a, b ≥ 0`: the whole segment between them and
all common scales. If one fault beats every fault of the other classes in `A` and in `B`, it does so in all of them, because the
difference of two weights is linear. If no single fault works for the whole segment, the segment is split at `A + B`, and so on.
Points on the way are the integer models `p * A + q * B`; the checker computes them itself.
-/

namespace QecCert

/-- The model with weights `p * A + q * B`. -/
def comb (A B : SDem) (p q : Nat) : SDem :=
  { A with cols := (Array.range A.cols.size).map fun j => ⟨(A.col j).rows, p * (A.col j).w + q * (B.col j).w⟩ }

/-- Same detectors, observables and mechanisms; the weights may differ. -/
def sameShape (A B : SDem) : Bool :=
  decide (A.m = B.m) && decide (A.k = B.k) && decide (A.cols.size = B.cols.size) &&
    (List.range A.cols.size).all fun j => decide ((A.col j).rows = (B.col j).rows)

/-- A proof that the prediction is right on a segment. `leaf W l r`: the fault `W`, and packings for the models at the two ends. -/
inductive Path where
  | leaf (W : List Nat) (l r : List SPacking)
  | split (l r : Path)

/-- Certificate of a shot. `refute p q c`: an ordinary certificate that the prediction is wrong in `p * A + q * B`. -/
inductive PathCert where
  | constant (path : Path)
  | refute (p q : Nat) (c : Cert)
  | nothing

inductive PathVerdict where
  /-- the prediction is right for every `a * A + b * B` -/
  | constant
  /-- it is wrong for `p * A + q * B` -/
  | refutable (p q : Nat)
  | undecided
  | rejected
deriving Repr, DecidableEq

/-- `correct`, with a margin of more than `t` for every mechanism of the explicit fault. -/
def Verdict.correctBy (t : Nat) : Verdict → Bool
  | .correct g w s _ => decide (w + s * t < g)
  | .wrong _ _ _ => false
  | .radiusOnly _ => false
  | .rejected => false

/-- `wrong`, with a margin of more than `t` for every mechanism of the explicit fault. -/
def Verdict.wrongBy (t : Nat) : Verdict → Bool
  | .correct _ _ _ _ => false
  | .wrong w l s => decide (w + s * t < l)
  | .radiusOnly _ => false
  | .rejected => false

/-- Check a proof for the segment from `p * A + q * B` to `p' * A + q' * B`. The weights of `A` and `B` are rounded down by at most
`e` units, those of `p * A + q * B` hence by at most `(p + q) * e`. -/
def Path.check (A B : SDem) (adj : Array (List Nat)) (e : Nat) (fired pred : List Nat) : Path → Nat → Nat → Nat → Nat → Bool
  | .leaf W l r, p, q, p', q' =>
    (verdictWith (comb A B p q) adj fired pred { witness := some W, opp := some l }).correctBy ((p + q) * e) &&
      (verdictWith (comb A B p' q') adj fired pred { witness := some W, opp := some r }).correctBy ((p' + q') * e)
  | .split l r, p, q, p', q' =>
    l.check A B adj e fired pred p q (p + p') (q + q') && r.check A B adj e fired pred (p + p') (q + q') p' q'

/-- `adj` is the row table of `A`. -/
def pathVerdictWith (A B : SDem) (adj : Array (List Nat)) (e : Nat) (fired pred : List Nat) (c : PathCert) : PathVerdict :=
  match c with
  | .constant path => if path.check A B adj e fired pred 1 0 0 1 then .constant else .rejected
  | .refute p q c =>
    if decide (0 < p + q) && (verdictWith (comb A B p q) adj fired pred c).wrongBy ((p + q) * e) then .refutable p q else .rejected
  | .nothing => .undecided

def pathVerdict (A B : SDem) (e : Nat) (fired pred : List Nat) (c : PathCert) : PathVerdict :=
  pathVerdictWith A B A.adj e fired pred c

end QecCert
