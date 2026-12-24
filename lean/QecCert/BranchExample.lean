import QecCert.Branch

/-!
# A box that no single witness settles

One detector `0` fired. Mechanisms `a = 0` and `b = 1` lead to the detectors 1 and 2 and have weights between 0 and 10. From there one
leaves without a flip (`2`, `3`, weight 1) or with a flip (`4`, `5`, weight 5). The prediction "no flip" is always right, but its
best explanation is `{a, 2}` or `{b, 3}` depending on the weights. Branching on `a` gives a certificate with two leaves.
-/

namespace QecCert.BranchExample

def model (w : ℕ) : SDem :=
  { m := 3, k := 1, cols := #[⟨[0, 1], w⟩, ⟨[0, 2], w⟩, ⟨[1], 1⟩, ⟨[2], 1⟩, ⟨[1, 3], 5⟩, ⟨[2, 3], 5⟩] }

def tree : BTree :=
  .split 0 (.leaf [0, 2] [{ items := [⟨0, 1, [1]⟩, ⟨0, 4, [3]⟩] }])
    (.leaf [1, 3] [{ items := [⟨0, 10, [0]⟩, ⟨0, 1, [0, 2]⟩, ⟨0, 4, [3]⟩] }])

/-- The decision holds in the whole box, with margin 4. -/
theorem branches : branchVerdict (model 0) (model 10) [0] [] 4 tree = true := by decide +kernel

/-- The margin 4 is exact, so 5 is refused. -/
theorem margin_exact : branchVerdict (model 0) (model 10) [0] [] 5 tree = false := by decide +kernel

open Plain Finset

instance (D : SDem) (fired : List ℕ) (F : Finset ℕ) : Decidable (Explains D fired F) := by unfold Explains; infer_instance
instance (D : SDem) (pred : List ℕ) (F : Finset ℕ) : Decidable (Agrees D pred F) := by unfold Agrees; infer_instance

/-- No fixed inside explanation beats every outside one everywhere in the box. -/
theorem no_single_witness (W : Finset ℕ) (hW : Explains (model 0) [0] W) (hA : Agrees (model 0) [] W) :
    ∃ F, Explains (model 0) [0] F ∧ ¬ Agrees (model 0) [] F ∧ cornerVal (model 0) (model 10) F W < 0 := by
  have hsub : W ∈ (range 6).powerset := mem_powerset.mpr fun j hj => mem_range.mpr (hW.1 j hj)
  have key : ∀ V ∈ (range 6).powerset, Explains (model 0) [0] V → Agrees (model 0) [] V →
      ∃ F ∈ [({0, 4} : Finset ℕ), {1, 5}], Explains (model 0) [0] F ∧ ¬ Agrees (model 0) [] F ∧
        cornerVal (model 0) (model 10) F V < 0 := by
    decide +kernel
  obtain ⟨F, _, h⟩ := key W hsub hW hA
  exact ⟨F, h⟩

end QecCert.BranchExample
