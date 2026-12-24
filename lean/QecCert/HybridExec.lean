import QecCert.BranchExec

/-!
# Trees with rerouting leaves: the program

For models in which every mechanism joins two vertices: a detector or one of the two boundaries. The vertex `m` stands for the boundary whose
mechanisms flip the observable (it has the number of the observable's row), the vertex `m + 1` for the other one. A rerouting certificate
proves for every fault `F` outside the predicted class that one can follow `F` from the boundary where its parity is wrong to some vertex,
continue from there on a known path to the other boundary, and get a fault in the class that is lighter by the gap. It holds two numbers per
vertex and a tree of mechanisms. This file imports no mathematics library, so that it can be compiled.
-/

namespace QecCert

/-- `tree` lists vertices with the mechanism that leads them on towards the good boundary, nearest first. `pot` has a number for each vertex:
a fault that reaches the vertex from the bad boundary has spent at least that much, unless it could have been rerouted before. -/
structure Reroute where
  tree : List (Nat × Nat)
  pot : List Nat
deriving Repr

/-- The two vertices of a mechanism, or none if it touches nothing. -/
def ends (D : SDem) (j : Nat) : List Nat :=
  match (D.col j).rows with
  | [a, b] => [a, b]
  | [a] => [a, D.m + 1]
  | _ => []

/-- Weight of a mechanism on a rerouting path: the lower one if every fault here uses it, else the upper one. -/
def pathCost (lo hi : SDem) (A : List Nat) (j : Nat) : Nat := if A.contains j then (lo.col j).w else (hi.col j).w

/-- Enter one line of the tree: the way from `v` over mechanism `j` and on from its other end. -/
def reach (lo hi : SDem) (A : List Nat) (up : Array (Option Nat)) (x : Nat × Nat) : Array (Option Nat) :=
  match ends lo x.2 with
  | [a, b] =>
    let y := if a = x.1 then b else a
    if (a = x.1 || b = x.1) && decide (x.2 < lo.cols.size) then
      match up.getD y none with
      | some d => up.setIfInBounds x.1 (some (d + pathCost lo hi A x.2))
      | none => up
    else up
  | _ => up

/-- Costs of the rerouting paths to the good boundary `good`. -/
def upper (lo hi : SDem) (A : List Nat) (good : Nat) (tree : List (Nat × Nat)) : Array (Option Nat) :=
  tree.foldl (reach lo hi A) ((Array.replicate (lo.m + 2) none).setIfInBounds good (some 0))

/-- A fault that gets to `x` can be rerouted there with profit `gap`. -/
def crossed (up : Array (Option Nat)) (pot : Array Nat) (gap x : Nat) : Bool :=
  match up.getD x none with
  | some d => decide (d + gap ≤ pot.getD x 0)
  | none => false

/-- Check a rerouting certificate for the faults that use all of `A` and none of `R`. -/
def checkReroute (lo hi : SDem) (fired pred : List Nat) (gap : Nat) (c : Reroute) (A R : List Nat) : Bool :=
  let flip := pred.contains 0
  let bad := if flip then lo.m + 1 else lo.m
  let good := if flip then lo.m else lo.m + 1
  let up := upper lo hi A good c.tree
  let pot := c.pot.toArray
  decide (lo.k = 1) && lo.cols.all (fun x => decide (x.rows.length ≤ 2)) && sortedBelow lo.m fired && (!flip || fired.length % 2 == 1) &&
    decide (pot.getD bad 0 = 0) && crossed up pot gap good && fired.all (crossed up pot gap) &&
    (List.range lo.cols.size).all fun j => R.contains j ||
      match ends lo j with
      | [a, b] => (crossed up pot gap a || decide (pot.getD b 0 ≤ pot.getD a 0 + (lo.col j).w)) &&
          (crossed up pot gap b || decide (pot.getD a 0 ≤ pot.getD b 0 + (lo.col j).w))
      | _ => true

/-- A tree whose leaves may also be rerouting certificates. -/
inductive HTree where
  | tree (t : BTree)
  | reroute (c : Reroute)
  | split (j : Nat) (used unused : HTree)

def checkHybrid (lo hi : SDem) (adj : Array (List Nat)) (fired pred : List Nat) (big gap : Nat) : HTree → List Nat → List Nat → Bool
  | .tree t, A, R => checkBranch lo hi adj fired pred big gap t A R
  | .reroute c, A, R => checkReroute lo hi fired pred gap c A R
  | .split j t t', A, R =>
    decide (j < lo.cols.size) && !A.contains j && !R.contains j &&
      checkHybrid lo hi adj fired pred big gap t (j :: A) R && checkHybrid lo hi adj fired pred big gap t' A (j :: R)

/-- As `branchVerdictWith`: models already checked, row lists and `bigWeight` computed once. -/
def hybridVerdictWith (lo hi : SDem) (adj : Array (List Nat)) (big : Nat) (fired pred : List Nat) (gap : Nat) (t : HTree) : Bool :=
  decide (0 < gap) && checkHybrid lo hi adj fired pred big gap t [] []

/-- `true` means that the decision holds on the whole box with margin at least `gap > 0`. -/
def hybridVerdict (lo hi : SDem) (fired pred : List Nat) (gap : Nat) (t : HTree) : Bool :=
  lo.wf && isBox lo hi && hybridVerdictWith lo hi lo.adj (bigWeight hi) fired pred gap t

end QecCert
