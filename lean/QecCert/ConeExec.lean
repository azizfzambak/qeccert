import QecCert.BranchExec
import QecCert.PathExec

/-!
# Certificates over all weights that finitely many models generate: the program

The set of weights is given by generators, models with the same mechanisms. A generator marked `true` is a point, one marked `false` only
a direction. The set consists of all nonnegative combinations with a positive share of some point: every rational polyhedron of
nonnegative weights, with all its positive multiples, has this form.

A tree branches on the mechanisms of the unknown fault, as in `BranchExec`. A leaf now has a *mix* of witnesses with whole multiplicities,
and a packing for every generator. The same trees prove that a decision fails, with the two sides exchanged, at one model of the set.
-/

namespace QecCert

abbrev Gens := List (SDem × Bool)

inductive CTree where
  /-- witnesses with multiplicities; for each generator the packings for what is left of the unknown fault -/
  | leaf (mix : List (Nat × List Nat)) (packs : List (List SPacking))
  /-- every mechanism is decided -/
  | done (mix : List (Nat × List Nat))
  /-- does the unknown fault use mechanism `j`? -/
  | split (j : Nat) (used unused : CTree)

/-- With `out = true` the unknown fault lies outside the predicted class and the witnesses inside; with `out = false` the reverse. -/
def witnessB (D : SDem) (out : Bool) (fired pred W : List Nat) : Bool :=
  faultWf D W && matchesOn D W 0 D.m fired && (matchesOn D W D.m D.k pred == out)

def mixTotal (mix : List (Nat × List Nat)) : Nat := (mix.map (·.1)).sum
def mixCost (M : SDem) (mix : List (Nat × List Nat)) : Nat := (mix.map fun p => p.1 * costL M p.2).sum

def mixOK (D : SDem) (out : Bool) (fired pred : List Nat) (mix : List (Nat × List Nat)) : Bool :=
  decide (0 < mixTotal mix) && mix.all fun p => witnessB D out fired pred p.2

/-- The mix is lighter on average than `v`; for a direction it may be equal. -/
def lighter (g : SDem × Bool) (mix : List (Nat × List Nat)) (v : Nat) : Bool :=
  decide (mixCost g.1 mix + (if g.2 then 1 else 0) ≤ mixTotal mix * v)

def Verdict.radiusVal : Verdict → Option Nat
  | .correct _ _ _ _ => none
  | .wrong _ _ _ => none
  | .radiusOnly g => some g
  | .rejected => none

/-- Lower bound for the faults on the unknown side. -/
def sideBound (M : SDem) (adj : Array (List Nat)) (out : Bool) (fired pred : List Nat) (Ps : List SPacking) : Option Nat :=
  if out then (verdictWith M adj fired pred { opp := some Ps }).radiusVal
  else match Ps with
    | [P] => if shotWf M fired pred then checkSame M adj (rhsBits M fired pred) P else none
    | _ => none

/-- Check the generators of a leaf one after the other; there must be as many packing lists. -/
def leafOK (D : SDem) (adj : Array (List Nat)) (out : Bool) (fired pred : List Nat) (mix : List (Nat × List Nat)) (A X : List Nat) :
    Gens → List (List SPacking) → Bool
  | [], [] => true
  | g :: gs, Ps :: Pss =>
    (match sideBound (relax g.1 (bigWeight g.1) X) adj out (residual D A 0 D.m fired) (residual D A D.m D.k pred) Ps with
      | some v => lighter g mix (costL g.1 A + v)
      | none => false) && leafOK D adj out fired pred mix A X gs Pss
  | [], _ :: _ => false
  | _ :: _, [] => false

def checkCone (D : SDem) (gens : Gens) (adj : Array (List Nat)) (out : Bool) (fired pred : List Nat) :
    CTree → List Nat → List Nat → Bool
  | .leaf mix packs, A, R => mixOK D out fired pred mix && leafOK D adj out fired pred mix A (A ++ R) gens packs
  | .done mix, A, R =>
    let F := (List.range D.cols.size).filter A.contains
    (List.range D.cols.size).all (fun j => A.contains j || R.contains j) &&
      (!matchesOn D F 0 D.m fired || (matchesOn D F D.m D.k pred == out) ||
        (mixOK D out fired pred mix && gens.all fun g => lighter g mix (costL g.1 F)))
  | .split j t t', A, R =>
    decide (j < D.cols.size) && !A.contains j && !R.contains j &&
      checkCone D gens adj out fired pred t (j :: A) R && checkCone D gens adj out fired pred t' A (j :: R)

/-- The generators with the mechanisms of `D` and their own weights. -/
def align (D : SDem) (gens : Gens) : Gens := gens.map fun g => (comb D g.1 0 1, g.2)

/-- `true`: the decision holds for every weight function that the generators span. -/
def coneVerdict (D : SDem) (gens : Gens) (fired pred : List Nat) (t : CTree) : Bool :=
  D.wf && gens.any (·.2) && checkCone D (align D gens) D.adj true fired pred t [] []

/-- For many shots: `gs` and `adj` are computed once. -/
def coneVerdictWith (D : SDem) (gens gs : Gens) (adj : Array (List Nat)) (fired pred : List Nat) (t : CTree) : Bool :=
  D.wf && gens.any (·.2) && checkCone D gs adj true fired pred t [] []

theorem coneVerdict_eq (D : SDem) (gens : Gens) (fired pred : List Nat) (t : CTree) :
    coneVerdict D gens fired pred t = coneVerdictWith D gens (align D gens) D.adj fired pred t := rfl

/-- The model `∑ c t * gens t`. -/
def combo (D : SDem) (gens : Gens) (c : List Nat) : SDem :=
  { D with cols := (Array.range D.cols.size).map fun j => ⟨(D.col j).rows, ((c.zip gens).map fun p => p.1 * (p.2.1.col j).w).sum⟩ }

/-- `true`: at the model `M` some fault outside the predicted class is lighter than every fault inside. `F` only shows that there is
one outside. -/
def pointRefutes (D M : SDem) (fired pred F : List Nat) (t : CTree) : Bool :=
  D.wf && witnessB D false fired pred F && checkCone D (align D [(M, true)]) D.adj false fired pred t [] []

/-- `true`: the decision fails strictly at the model `∑ c t * gens t`, which belongs to the set. -/
def coneRefutes (D : SDem) (gens : Gens) (fired pred c F : List Nat) (t : CTree) : Bool :=
  decide (c.length = gens.length) && (c.zip gens).any (fun p => decide (0 < p.1) && p.2.2) &&
    pointRefutes D (combo D gens c) fired pred F t

/-- `true`: the decision fails strictly at the corner of `F`, with lower weights on `F` and upper weights elsewhere. -/
def boxRefutes (lo hi : SDem) (fired pred F : List Nat) (t : CTree) : Bool :=
  isBox lo hi && pointRefutes lo (corner hi lo F) fired pred F t

end QecCert
