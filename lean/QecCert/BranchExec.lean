import QecCert.RobustExec

/-!
# Branch certificates: the program

A robust certificate has one witness for the whole box. A branch certificate is a tree. Each inner node asks whether the unknown
outside fault uses mechanism `j`. A leaf knows some used mechanisms `A` and some unused ones `R`, and has its own witness. This file
imports no mathematics library, so that it can be compiled.
-/

namespace QecCert

/-- A branch certificate. -/
inductive BTree where
  /-- a witness and one packing per observable for what is left of the outside fault -/
  | leaf (W : List Nat) (opp : List SPacking)
  /-- every mechanism is decided, so the outside fault is known; `W` beats it -/
  | done (W : List Nat)
  /-- does the outside fault use mechanism `j`? -/
  | split (j : Nat) (used unused : BTree)

/-- The witnesses at the leaves, one for each. -/
def BTree.witnesses : BTree → List (List Nat)
  | .leaf W _ => [W]
  | .done W => [W]
  | .split _ t t' => t.witnesses ++ t'.witnesses

/-- How many mechanisms of the list `F` touch row `r`. -/
def touchL (D : SDem) (F : List Nat) (r : Nat) : Nat := (F.filter fun j => (D.col j).rows.contains r).length

/-- `F` touches exactly the rows `off + i`, `i < n`, with `i` in `s` an odd number of times. -/
def matchesOn (D : SDem) (F : List Nat) (off n : Nat) (s : List Nat) : Bool :=
  (List.range n).all fun i => s.contains i == (touchL D F (off + i) % 2 == 1)

/-- No repeats, and only known mechanisms. -/
def faultWf (D : SDem) (F : List Nat) : Bool := decide F.Nodup && F.all fun j => decide (j < D.cols.size)

def costL (D : SDem) (F : List Nat) : Nat := (F.map fun j => (D.col j).w).sum

/-- `W` is a fault that explains the syndrome and is in the predicted class. -/
def insideB (D : SDem) (fired pred W : List Nat) : Bool :=
  faultWf D W && matchesOn D W 0 D.m fired && matchesOn D W D.m D.k pred

/-- What is left of `s` after the mechanisms `A` have acted. -/
def residual (D : SDem) (A : List Nat) (off n : Nat) (s : List Nat) : List Nat :=
  (List.range n).filter fun i => (touchL D A (off + i) + if s.contains i then 1 else 0) % 2 == 1

/-- Same rows as `D`, but the mechanisms of `X` weigh `big`. They are decided, so they no longer limit a packing. -/
def relax (D : SDem) (big : Nat) (X : List Nat) : SDem :=
  corner D { D with cols := Array.replicate D.cols.size ⟨[], big⟩ } X

/-- A radius `Γ` with `a ≤ b + Γ`. -/
def Verdict.reaches (a b : Nat) : Verdict → Bool
  | .correct _ _ _ _ => false
  | .wrong _ _ _ => false
  | .radiusOnly Γ => decide (a ≤ b + Γ)
  | .rejected => false

/-- Check a tree. `A` holds the used and `R` the unused mechanisms on the way to this node. -/
def checkBranch (lo hi : SDem) (adj : Array (List Nat)) (fired pred : List Nat) (big gap : Nat) :
    BTree → List Nat → List Nat → Bool
  | .leaf W opp, A, R =>
    let c := corner lo hi W
    insideB lo fired pred W &&
      (verdictWith (relax c big (A ++ R)) adj (residual lo A 0 lo.m fired) (residual lo A lo.m lo.k pred)
        { opp := some opp }).reaches (costL c W + gap) (costL c A)
  | .done W, A, R =>
    let F := (List.range lo.cols.size).filter A.contains
    (List.range lo.cols.size).all (fun j => A.contains j || R.contains j) &&
      (!matchesOn lo F 0 lo.m fired || matchesOn lo F lo.m lo.k pred ||
        (insideB lo fired pred W && decide (costL (corner lo hi W) W + gap ≤ costL (corner lo hi W) F)))
  | .split j t t', A, R =>
    decide (j < lo.cols.size) && !A.contains j && !R.contains j &&
      checkBranch lo hi adj fired pred big gap t (j :: A) R && checkBranch lo hi adj fired pred big gap t' A (j :: R)

/-- A weight that no packing can exhaust. -/
def bigWeight (hi : SDem) : Nat := (hi.cols.toList.map Col.w).sum + 1

/-- The verdict of a tree, for models that were already checked and with the row lists and `bigWeight` computed once. -/
def branchVerdictWith (lo hi : SDem) (adj : Array (List Nat)) (big : Nat) (fired pred : List Nat) (gap : Nat) (t : BTree) : Bool :=
  decide (0 < gap) && checkBranch lo hi adj fired pred big gap t [] []

/-- The branch verdict: `true` means that the decision holds on the whole box with margin at least `gap > 0`. -/
def branchVerdict (lo hi : SDem) (fired pred : List Nat) (gap : Nat) (t : BTree) : Bool :=
  lo.wf && isBox lo hi && branchVerdictWith lo hi lo.adj (bigWeight hi) fired pred gap t

end QecCert
