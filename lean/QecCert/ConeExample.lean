import QecCert.Cone

/-!
# A set of two models that needs a mix of witnesses, and one in which the decision fails

One detector fired. Mechanisms `0` and `1` explain it without a flip, mechanism `2` with a flip and weight 4. In the first pair of models the
weights of `0` and `1` are 0, 6 and 6, 0. Neither fault beats `{2}` in both models, but half of each does: 3 is less than 4. In the
second pair they are 0, 10 and 10, 0. The decision holds in both models and fails in the middle.
-/

namespace QecCert.ConeExample

def model (a b : ℕ) : SDem := { m := 1, k := 1, cols := #[⟨[0], a⟩, ⟨[0], b⟩, ⟨[0, 1], 4⟩] }

def four : SPacking := { items := [⟨0, 4, [1]⟩] }

theorem mix_holds : coneVerdict (model 0 0) [(model 0 6, true), (model 6 0, true)] [0] []
    (.leaf [(1, [0]), (1, [1])] [[four], [four]]) = true := by decide +kernel

/-- Neither fault alone is accepted at this leaf. -/
theorem single_fails : ∀ W ∈ [[0], [1]], coneVerdict (model 0 0) [(model 0 6, true), (model 6 0, true)] [0] []
    (.leaf [(1, W)] [[four], [four]]) = false := by decide +kernel

theorem ends_hold : coneVerdict (model 0 0) [(model 0 10, true)] [0] [] (.leaf [(1, [0])] [[four]]) = true ∧
    coneVerdict (model 0 0) [(model 10 0, true)] [0] [] (.leaf [(1, [1])] [[four]]) = true := by decide +kernel

theorem middle_fails : coneRefutes (model 0 0) [(model 0 10, true), (model 10 0, true)] [0] [] [1, 1] [2]
    (.leaf [(1, [2])] [[{ items := [⟨0, 10, [0, 1]⟩] }]]) = true := by decide +kernel

open Plain Finset

/-- The models between the ends of the first pair. -/
def between (t : ℚ) (j : ℕ) : ℚ := (1 - t) * ((model 0 6).col j).w + t * ((model 6 0).col j).w

theorem between_cost (t : ℚ) : ucost (between t) {0} = 6 * t ∧ ucost (between t) {1} = 6 * (1 - t) ∧ ucost (between t) {2} = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ucost, between, SDem.col, model] <;> ring

/-- **One witness per competitor is not enough on a segment.** Against the fault `{2}` each of the two witnesses is worth `-2` at its worst,
but at every model one of them is worth at least `1`, and `1` is exact. -/
theorem pairwise_falls_behind :
    IsLeast ((fun t => ucost (between t) {2} - ucost (between t) {0}) '' Set.Icc 0 1) (-2) ∧
    IsLeast ((fun t => ucost (between t) {2} - ucost (between t) {1}) '' Set.Icc 0 1) (-2) ∧
    IsLeast ((fun t => max (ucost (between t) {2} - ucost (between t) {0}) (ucost (between t) {2} - ucost (between t) {1})) '' Set.Icc 0 1) 1 := by
  simp only [between_cost]
  refine ⟨⟨⟨1, by norm_num, by norm_num⟩, ?_⟩, ⟨⟨0, by norm_num, by norm_num⟩, ?_⟩, ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩⟩
  · rintro _ ⟨t, ⟨h0, h1⟩, rfl⟩; simp only; linarith
  · rintro _ ⟨t, ⟨h0, h1⟩, rfl⟩; simp only; linarith
  · rintro _ ⟨t, _, rfl⟩
    rcases le_total t (1 / 2) with h | h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)

instance (D : SDem) (fired : List ℕ) (F : Finset ℕ) : Decidable (Explains D fired F) := by unfold Explains; infer_instance
instance (D : SDem) (pred : List ℕ) (F : Finset ℕ) : Decidable (Agrees D pred F) := by unfold Agrees; infer_instance

/-- These are all faults: `{0}` and `{1}` inside, `{2}` and the heavier `{0, 1, 2}` outside. -/
theorem all_faults (F : Finset ℕ) (hF : Explains (model 0 0) [0] F) :
    if Agrees (model 0 0) [] F then F = {0} ∨ F = {1} else F = {2} ∨ F = {0, 1, 2} := by
  have key : ∀ V ∈ (range 3).powerset, Explains (model 0 0) [0] V →
      if Agrees (model 0 0) [] V then V = {0} ∨ V = {1} else V = {2} ∨ V = {0, 1, 2} := by decide +kernel
  exact key F (mem_powerset.mpr fun j hj => mem_range.mpr (hF.1 j hj)) hF

end QecCert.ConeExample
