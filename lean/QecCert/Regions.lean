import QecCert.Path

/-!
# Decision regions

Semantics for the second paper. The margin of a prediction for weights `u` is the weight of a lightest explanation outside the
predicted class minus that of a lightest one inside. Instead of minima, which need care when a class is empty, the statements say
"every outside explanation is beaten by some inside one by at least so much". For finitely many faults this is the same.

`box_margin_exact` is theorem T1 of the plan: the smallest margin over a box is decided fault by fault at one corner, `lo` on the
outside fault and `hi` everywhere else, and its value is `cornerVal`.
-/

namespace QecCert.Plain
open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The prediction is beaten by at least `v`: every explanation outside the class is heavier than some explanation inside by at
least `v`. With `v > 0` this says that every lightest explanation is in the predicted class. -/
def MarginAtLeast (D : SDem) (fired pred : List ℕ) (u : ℕ → K) (v : K) : Prop :=
  ∀ F, Explains D fired F → ¬ Agrees D pred F → ∃ W, Explains D fired W ∧ Agrees D pred W ∧ v ≤ ucost u F - ucost u W

/-- The decision region: weights for which the margin is positive. -/
def Holds (D : SDem) (fired pred : List ℕ) (u : ℕ → K) : Prop :=
  ∃ v : K, 0 < v ∧ MarginAtLeast D fired pred u v

/-- The decision holds on a set `U` of weight functions. -/
def HoldsOn (D : SDem) (fired pred : List ℕ) (U : Set (ℕ → K)) : Prop :=
  ∀ u ∈ U, Holds D fired pred u

/-- The decision fails somewhere in `U`: for some member a lightest explanation lies outside the class. -/
def FailsIn (D : SDem) (fired pred : List ℕ) (U : Set (ℕ → K)) : Prop :=
  ∃ u ∈ U, ∃ G, LightestFor D fired u G ∧ ¬ Agrees D pred G

/-- The box as a set. -/
def boxSet (lo hi : SDem) (δ : K) : Set (ℕ → K) := { u | InBox lo hi δ u }

/-- Value of the corner of `F` against `W`: `lo` on the mechanisms only in `F`, `hi` on those only in `W`. -/
def cornerVal (lo hi : SDem) (F W : Finset ℕ) : ℤ :=
  ∑ j ∈ F.filter (· ∉ W), ((lo.col j).w : ℤ) - ∑ j ∈ W.filter (· ∉ F), ((hi.col j).w : ℤ)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The difference of two costs, with the shared mechanisms cancelled. -/
theorem ucost_sub (u : ℕ → K) (F W : Finset ℕ) :
    ucost u F - ucost u W = ∑ j ∈ F.filter (· ∉ W), u j - ∑ j ∈ W.filter (· ∉ F), u j := by
  classical
  have hF := sum_filter_add_sum_filter_not F (· ∈ W) u
  have hW := sum_filter_add_sum_filter_not W (· ∈ F) u
  have e : F.filter (· ∈ W) = W.filter (· ∈ F) := by
    ext j; simp only [mem_filter]; tauto
  unfold ucost
  rw [← hF, ← hW, e]
  ring

private theorem box_le {lo hi : SDem} (hB : isBox lo hi = true) : ∀ j < lo.cols.size, (lo.col j).w ≤ (hi.col j).w := by
  simp only [isBox, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hB
  exact fun j hj => (hB.2 j hj).2

/-- **T1, exact margin over a box.** A margin of at least `δ * v` holds for every weight function in the box exactly when, for
every outside explanation `F`, some inside explanation `W` has `cornerVal lo hi F W ≥ v`. -/
theorem box_margin_exact {lo hi : SDem} (hB : isBox lo hi = true) {fired pred : List ℕ} {δ : K} (hδ : 0 < δ) (v : K) :
    (∀ u, InBox lo hi δ u → MarginAtLeast lo fired pred u (δ * v)) ↔
      ∀ F, Explains lo fired F → ¬ Agrees lo pred F →
        ∃ W, Explains lo fired W ∧ Agrees lo pred W ∧ v ≤ (cornerVal lo hi F W : K) := by
  classical
  constructor
  · intro h F hF hA
    let u : ℕ → K := fun j => δ * (if j ∈ F then (lo.col j).w else (hi.col j).w : ℕ)
    have hu : InBox lo hi δ u := fun j hj => by
      have := box_le hB j hj
      simp only [u]
      split
      · exact ⟨le_refl _, mul_le_mul_of_nonneg_left (by exact_mod_cast this) hδ.le⟩
      · exact ⟨mul_le_mul_of_nonneg_left (by exact_mod_cast this) hδ.le, le_refl _⟩
    obtain ⟨W, hW, hWa, hv⟩ := h u hu F hF hA
    refine ⟨W, hW, hWa, ?_⟩
    have e : ucost u F - ucost u W = δ * (cornerVal lo hi F W : K) := by
      rw [ucost_sub, cornerVal]
      push_cast
      rw [mul_sub, mul_sum, mul_sum]
      congr 1
      · exact sum_congr rfl fun j hj => by simp only [u, (mem_filter.mp hj).1, ite_true]
      · exact sum_congr rfl fun j hj => by simp only [u, (mem_filter.mp hj).2, ite_false]
    rw [e] at hv
    exact le_of_mul_le_mul_left hv hδ
  · intro h u hu F hF hA
    obtain ⟨W, hW, hWa, hv⟩ := h F hF hA
    refine ⟨W, hW, hWa, ?_⟩
    rw [ucost_sub]
    have h1 : δ * ∑ j ∈ F.filter (· ∉ W), ((lo.col j).w : K) ≤ ∑ j ∈ F.filter (· ∉ W), u j := by
      rw [mul_sum]
      exact sum_le_sum fun j hj => (hu j (hF.1 j (mem_filter.mp hj).1)).1
    have h2 : ∑ j ∈ W.filter (· ∉ F), u j ≤ δ * ∑ j ∈ W.filter (· ∉ F), ((hi.col j).w : K) := by
      rw [mul_sum]
      exact sum_le_sum fun j hj => (hu j (hW.1 j (mem_filter.mp hj).1)).2
    have h3 : δ * v ≤ δ * (cornerVal lo hi F W : K) := mul_le_mul_of_nonneg_left hv hδ.le
    rw [cornerVal] at h3
    push_cast at h3
    linarith [mul_sub δ (∑ j ∈ F.filter (· ∉ W), ((lo.col j).w : K)) (∑ j ∈ W.filter (· ∉ F), ((hi.col j).w : K))]

/-- A positive margin means that every lightest explanation is in the class. -/
theorem Holds.lightest {D : SDem} {fired pred : List ℕ} {u : ℕ → K} (h : Holds D fired pred u) {G : Finset ℕ}
    (hG : LightestFor D fired u G) : Agrees D pred G := by
  obtain ⟨v, hv, hm⟩ := h
  by_contra hne
  obtain ⟨W, hW, _, hle⟩ := hm G hG.1 hne
  have := hG.2 W hW
  linarith

/-- Holding on `U` and failing in `U` exclude each other. -/
theorem not_holdsOn_and_failsIn {D : SDem} {fired pred : List ℕ} {U : Set (ℕ → K)} :
    ¬ (HoldsOn D fired pred U ∧ FailsIn D fired pred U) := by
  rintro ⟨h, u, hu, G, hG, hne⟩
  exact hne ((h u hu).lightest hG)

/-- The verdict `correct` of the robust checker means that the decision holds on the box. -/
theorem robust_correct_holdsOn {lo hi : SDem} (hD : lo.wf = true) {fired pred : List ℕ} {c : Cert} {gap : ℕ}
    (h : robustVerdict lo hi fired pred c = .correct gap) {δ : K} (hδ : 0 < δ) :
    HoldsOn lo fired pred (boxSet lo hi δ) := by
  obtain ⟨hg, F, hF, hA, hall⟩ := robust_correct_gap (K := K) hD h
  intro u hu
  refine ⟨δ * gap, mul_pos hδ (by exact_mod_cast hg), fun G hG hne => ⟨F, hF, hA, ?_⟩⟩
  have := hall δ u hδ hu G hG hne
  linarith

omit [IsStrictOrderedRing K] in
/-- If the syndrome has an explanation, it has a lightest one, for any real weights. -/
theorem exists_lightestFor {D : SDem} {fired : List ℕ} (u : ℕ → K) (h : ∃ F, Explains D fired F) :
    ∃ G, LightestFor D fired u G := by
  classical
  let S := (range D.cols.size).powerset.filter (Explains D fired)
  obtain ⟨F, hF⟩ := h
  have hS : F ∈ S := mem_filter.mpr ⟨mem_powerset.mpr fun j hj => mem_range.mpr (hF.1 j hj), hF⟩
  obtain ⟨G, hG, hmin⟩ := S.exists_min_image (ucost u) ⟨F, hS⟩
  refine ⟨G, (mem_filter.mp hG).2, fun H hH => hmin H ?_⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr fun j hj => mem_range.mpr (hH.1 j hj), hH⟩

/-- The verdict `refutable` of the robust checker means that the decision fails in the box. -/
theorem robust_refutable_failsIn {lo hi : SDem} (hD : lo.wf = true) (hB : isBox lo hi = true) {fired pred : List ℕ}
    {c : Cert} {gap : ℕ} (h : robustVerdict lo hi fired pred c = .refutable gap) {δ : K} (hδ : 0 < δ) :
    FailsIn lo fired pred (boxSet lo hi δ) := by
  obtain ⟨_, u, hu, F, hF, _, _⟩ := robust_refutable_gap (K := K) hD hB h hδ
  obtain ⟨u', hu', hall⟩ := robust_refutable (K := K) hD hB h hδ
  obtain ⟨G, hG⟩ := exists_lightestFor (D := lo) (fired := fired) u' ⟨F, hF⟩
  exact ⟨u', hu', G, hG, hall G hG⟩

/-- The decision holds for `u` exactly when every lightest explanation is in the predicted class. -/
theorem holds_iff_lightest {D : SDem} {fired pred : List ℕ} {u : ℕ → K} :
    Holds D fired pred u ↔ ∀ G, LightestFor D fired u G → Agrees D pred G := by
  classical
  refine ⟨fun h G hG => h.lightest hG, fun h => ?_⟩
  by_cases hne : ∃ F, Explains D fired F
  swap
  · exact ⟨1, one_pos, fun F hF => absurd ⟨F, hF⟩ hne⟩
  obtain ⟨W, hW⟩ := exists_lightestFor u hne
  have hWa := h W hW
  let S := (range D.cols.size).powerset.filter fun F => Explains D fired F ∧ ¬ Agrees D pred F
  have hS : ∀ F, Explains D fired F → ¬ Agrees D pred F → F ∈ S := fun F hF ha =>
    mem_filter.mpr ⟨mem_powerset.mpr fun j hj => mem_range.mpr (hF.1 j hj), hF, ha⟩
  have hpos : ∀ F ∈ S, 0 < ucost u F - ucost u W := fun F hF => by
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hF
    by_contra hle
    exact h2 (h F ⟨h1, fun G hG => (by linarith : ucost u F ≤ ucost u W).trans (hW.2 G hG)⟩)
  by_cases hSe : S.Nonempty
  · obtain ⟨F₀, hF₀, hmin⟩ := S.exists_min_image (fun F => ucost u F - ucost u W) hSe
    exact ⟨_, hpos F₀ hF₀, fun F hF ha => ⟨W, hW.1, hWa, hmin F (hS F hF ha)⟩⟩
  · exact ⟨1, one_pos, fun F hF ha => absurd ⟨F, hS F hF ha⟩ hSe⟩

/-- On every set of weights exactly one of the two answers is true. -/
theorem failsIn_iff_not_holdsOn {D : SDem} {fired pred : List ℕ} {U : Set (ℕ → K)} :
    FailsIn D fired pred U ↔ ¬ HoldsOn D fired pred U := by
  unfold FailsIn HoldsOn
  simp only [holds_iff_lightest]
  push Not
  rfl

/-- All combinations `a * u + b * v` with `a, b ≥ 0`, not both zero. -/
def coneSet (u v : ℕ → K) : Set (ℕ → K) := { x | ∃ a b : K, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧ x = mix a b u v }

/-- The path verdict `constant` means that the decision holds on the cone of the two models. -/
theorem path_constant_holdsOn {A B : SDem} {e : ℕ} {fired pred : List ℕ} {δ : K} {u v : ℕ → K} (hA : A.wf = true)
    (hAB : sameShape A B = true) {c : PathCert} (h : pathVerdict A B e fired pred c = .constant) (hδ : 0 < δ)
    (hu : Rounded A δ e u) (hv : Rounded B δ e v) : HoldsOn A fired pred (coneSet u v) := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  exact holds_iff_lightest.mpr fun G hG => path_constant hA hAB h hδ hu hv ha hb hab hG

/-- The path verdict `refutable` means that the decision fails somewhere in the cone, if the syndrome can occur at all. -/
theorem path_refutable_failsIn {A B : SDem} {e : ℕ} {fired pred : List ℕ} {δ : K} {u v : ℕ → K} (hA : A.wf = true)
    (hAB : sameShape A B = true) {c : PathCert} {p q : ℕ} (h : pathVerdict A B e fired pred c = .refutable p q) (hδ : 0 < δ)
    (hu : Rounded A δ e u) (hv : Rounded B δ e v) (hne : ∃ F, Explains A fired F) : FailsIn A fired pred (coneSet u v) := by
  obtain ⟨hpq, hall⟩ := path_refutable (K := K) hA hAB h hδ hu hv
  obtain ⟨G, hG⟩ := exists_lightestFor (mix (p : K) q u v) hne
  exact ⟨_, ⟨p, q, Nat.cast_nonneg p, Nat.cast_nonneg q, by exact_mod_cast hpq, rfl⟩, G, hG, hall G hG⟩

end QecCert.Plain
