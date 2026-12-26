import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Robust degenerate maximum-likelihood decisions over boxes of rates

A model is a finite set `ι` of independent mechanisms. For a fixed syndrome, the errors of the two
logical classes are two finite families `F0`, `F1` of subsets of `ι` (how they arise from a parity-check
matrix plays no role here). With rates `r : ι → ℚ` (odds `p / (1 - p)`), the weight of a class is
`Zc F r = ∑_{e ∈ F} ∏_{j ∈ e} r j`, and degenerate ML prefers class 0 when `D r = Zc F0 r - Zc F1 r ≥ 0`.
The decision is *robust* on a box `lo ≤ r ≤ hi` when `0 ≤ D r` at every point of the box.

Main statements (items 1–3 of the robust-decoding report of 26 December 2026):

* `corner_le`, `robust_iff_corners`: `D` attains its minimum over a box at a corner. No positivity is
  needed; only that every mechanism occurs at most once in an error (multilinearity).
* `check_sound`: a certificate tree whose leaves pass the corner test `Zc F1 hi ≤ Zc F0 lo`, and whose
  inner nodes either fix a coordinate to both ends of its interval or cut it strictly inside, proves
  robustness. Box with positive lower ends.
* `robust_iff_cert`: robustness holds if and only if some certificate is accepted (no margin needed);
  `full` gives one, branching on every coordinate.
* `no_cut_certificate`, `example_fix_certificate`: with cuts only, completeness fails when the margin is
  zero, while fixing works on the same box.
* `root_exact`: the single corner test at the root is exact when no uncertain mechanism occurs in both
  classes; `root_test_not_necessary` shows it is not necessary otherwise.
* `leaf_criterion`, `cut_complete_of_margin`: with a strict relative margin `Zc F1 ≤ q * Zc F0`, `q < 1`,
  a tree of strict cuts alone is complete.
-/

set_option linter.unusedSectionVars false

namespace QecCert.Degenerate
open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Weight of an error: product of the rates of its mechanisms. -/
def wt (r : ι → ℚ) (e : Finset ι) : ℚ := ∏ j ∈ e, r j

/-- Weight of a class. -/
def Zc (F : Finset (Finset ι)) (r : ι → ℚ) : ℚ := ∑ e ∈ F, wt r e

/-- Difference of the two class weights. -/
def D (F0 F1 : Finset (Finset ι)) (r : ι → ℚ) : ℚ := Zc F0 r - Zc F1 r

/-- `r` lies in the box `[lo, hi]`. -/
def InBox (lo hi r : ι → ℚ) : Prop := ∀ j, lo j ≤ r j ∧ r j ≤ hi j

/-- The decision for class 0 holds on the whole box. -/
def Robust (F0 F1 : Finset (Finset ι)) (lo hi : ι → ℚ) : Prop :=
  ∀ r, InBox lo hi r → 0 ≤ D F0 F1 r

/-! ## Multilinearity -/

/-- Coefficient of `r j` in `Zc F r`. It does not depend on `r j`. -/
def slope (F : Finset (Finset ι)) (r : ι → ℚ) (j : ι) : ℚ :=
  ∑ e ∈ F with j ∈ e, wt r (e.erase j)

/-- Part of `Zc F r` free of `r j`. -/
def icpt (F : Finset (Finset ι)) (r : ι → ℚ) (j : ι) : ℚ :=
  ∑ e ∈ F with j ∉ e, wt r e

theorem wt_update (r : ι → ℚ) (e : Finset ι) (j : ι) (t : ℚ) :
    wt (Function.update r j t) e = if j ∈ e then t * wt r (e.erase j) else wt r e := by
  unfold wt
  split_ifs with h
  · rw [← mul_prod_erase e _ h, Function.update_self]
    congr 1
    exact prod_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_erase hi) _ _
  · exact prod_congr rfl fun i hi => Function.update_of_ne (by rintro rfl; exact h hi) _ _

theorem Zc_update (F : Finset (Finset ι)) (r : ι → ℚ) (j : ι) (t : ℚ) :
    Zc F (Function.update r j t) = t * slope F r j + icpt F r j := by
  unfold Zc slope icpt
  rw [← sum_filter_add_sum_filter_not F (fun e => j ∈ e), mul_sum]
  congr 1
  · exact sum_congr rfl fun e he => by rw [wt_update, if_pos (mem_filter.1 he).2]
  · exact sum_congr rfl fun e he => by rw [wt_update, if_neg (mem_filter.1 he).2]

theorem Zc_eq (F : Finset (Finset ι)) (r : ι → ℚ) (j : ι) :
    Zc F r = r j * slope F r j + icpt F r j := by
  conv_lhs => rw [← Function.update_eq_self j r]
  exact Zc_update F r j (r j)

theorem D_update (F0 F1 : Finset (Finset ι)) (r : ι → ℚ) (j : ι) (t : ℚ) :
    D F0 F1 (Function.update r j t) =
      t * (slope F0 r j - slope F1 r j) + (icpt F0 r j - icpt F1 r j) := by
  unfold D; rw [Zc_update, Zc_update]; ring

theorem D_eq (F0 F1 : Finset (Finset ι)) (r : ι → ℚ) (j : ι) :
    D F0 F1 r = r j * (slope F0 r j - slope F1 r j) + (icpt F0 r j - icpt F1 r j) := by
  unfold D; rw [Zc_eq F0 r j, Zc_eq F1 r j]; ring

/-- An affine function of `t` that is nonnegative at both ends of `[l, u]` is nonnegative at every
`t ∈ [l, u]`. -/
theorem affine_nonneg {A B l u t : ℚ} (hl : 0 ≤ l * A + B) (hu : 0 ≤ u * A + B) (h1 : l ≤ t)
    (h2 : t ≤ u) : 0 ≤ t * A + B := by
  rcases le_total 0 A with hA | hA
  · nlinarith
  · nlinarith

/-! ## Corner principle -/

/-- The corner of the box chosen by `σ`: upper end where `σ j`, lower end elsewhere. -/
def corner (lo hi : ι → ℚ) (σ : ι → Bool) : ι → ℚ := fun j => if σ j then hi j else lo j

theorem corner_inBox {lo hi : ι → ℚ} (hle : ∀ j, lo j ≤ hi j) (σ : ι → Bool) :
    InBox lo hi (corner lo hi σ) := by
  intro j; unfold corner; split_ifs <;> exact ⟨by linarith [hle j], by linarith [hle j]⟩

/-- Moving the coordinates in `S` one by one to the better end of their intervals never increases `D`. -/
theorem corner_le_aux (F0 F1 : Finset (Finset ι)) (lo hi r : ι → ℚ) (hr : InBox lo hi r)
    (S : Finset ι) : ∃ v : ι → ℚ, (∀ j ∉ S, v j = r j) ∧ (∀ j ∈ S, v j = lo j ∨ v j = hi j) ∧
      D F0 F1 v ≤ D F0 F1 r := by
  induction S using Finset.induction_on with
  | empty => exact ⟨r, fun _ _ => rfl, by simp, le_rfl⟩
  | @insert j S hj ih =>
    obtain ⟨v, hv1, hv2, hv3⟩ := ih
    have hvj : v j = r j := hv1 j hj
    set A := slope F0 v j - slope F1 v j
    set B := icpt F0 v j - icpt F1 v j
    have hD : D F0 F1 v = v j * A + B := D_eq F0 F1 v j
    have key : ∀ t, (∀ i ∈ insert j S, Function.update v j t i = lo i ∨ Function.update v j t i = hi i) →
        t * A + B ≤ D F0 F1 r → ∃ w : ι → ℚ, (∀ i ∉ insert j S, w i = r i) ∧
          (∀ i ∈ insert j S, w i = lo i ∨ w i = hi i) ∧ D F0 F1 w ≤ D F0 F1 r := by
      intro t h1 h2
      refine ⟨Function.update v j t, fun i hi => ?_, h1, by rw [D_update]; exact h2⟩
      have hij : i ≠ j := fun h => hi (h ▸ mem_insert_self _ _)
      rw [Function.update_of_ne hij]; exact hv1 i fun h => hi (mem_insert_of_mem h)
    have hcases : ∀ t, (t = lo j ∨ t = hi j) →
        ∀ i ∈ insert j S, Function.update v j t i = lo i ∨ Function.update v j t i = hi i := by
      intro t ht i hi
      by_cases hij : i = j
      · subst hij; rw [Function.update_self]; exact ht
      · rw [Function.update_of_ne hij]
        exact hv2 i ((mem_insert.1 hi).resolve_left hij)
    rcases le_total 0 A with hA | hA
    · refine key (lo j) (hcases _ (Or.inl rfl)) ?_
      have := (hr j).1
      calc lo j * A + B ≤ v j * A + B := by rw [hvj]; nlinarith
        _ ≤ D F0 F1 r := hD ▸ hv3
    · refine key (hi j) (hcases _ (Or.inr rfl)) ?_
      have := (hr j).2
      calc hi j * A + B ≤ v j * A + B := by rw [hvj]; nlinarith
        _ ≤ D F0 F1 r := hD ▸ hv3

/-- **Corner principle.** For every point of the box some corner has a value of `D` at most as large. -/
theorem corner_le [Fintype ι] (F0 F1 : Finset (Finset ι)) (lo hi r : ι → ℚ) (hr : InBox lo hi r) :
    ∃ σ : ι → Bool, D F0 F1 (corner lo hi σ) ≤ D F0 F1 r := by
  obtain ⟨v, -, hv2, hv3⟩ := corner_le_aux F0 F1 lo hi r hr univ
  refine ⟨fun j => decide (v j ≠ lo j), ?_⟩
  have : corner lo hi (fun j => decide (v j ≠ lo j)) = v := by
    funext j; unfold corner
    by_cases h : v j = lo j
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, decide_true, ite_true]
      exact ((hv2 j (mem_univ j)).resolve_left h).symm
  rw [this]; exact hv3

/-- Robustness on a box is decided by its `2^|ι|` corners. -/
theorem robust_iff_corners [Fintype ι] (F0 F1 : Finset (Finset ι)) {lo hi : ι → ℚ}
    (hle : ∀ j, lo j ≤ hi j) :
    Robust F0 F1 lo hi ↔ ∀ σ : ι → Bool, 0 ≤ D F0 F1 (corner lo hi σ) := by
  constructor
  · intro h σ; exact h _ (corner_inBox hle σ)
  · intro h r hr
    obtain ⟨σ, hσ⟩ := corner_le F0 F1 lo hi r hr
    exact (h σ).trans hσ

/-! ## Monotonicity and the corner (leaf) test -/

theorem wt_mono {lo r : ι → ℚ} (h0 : ∀ j, 0 ≤ lo j) (h : ∀ j, lo j ≤ r j) (e : Finset ι) :
    wt lo e ≤ wt r e :=
  prod_le_prod₀ (fun j _ => h0 j) (fun j _ => h j)

theorem Zc_mono (F : Finset (Finset ι)) {lo r : ι → ℚ} (h0 : ∀ j, 0 ≤ lo j) (h : ∀ j, lo j ≤ r j) :
    Zc F lo ≤ Zc F r :=
  sum_le_sum fun e _ => wt_mono h0 h e

theorem Zc_nonneg (F : Finset (Finset ι)) {r : ι → ℚ} (h0 : ∀ j, 0 ≤ r j) : 0 ≤ Zc F r :=
  sum_nonneg fun _ _ => prod_nonneg fun j _ => h0 j

/-- The corner test of a box is sound: `Zc F1 hi ≤ Zc F0 lo` gives `0 ≤ D r` on the box. -/
theorem leaf_sound (F0 F1 : Finset (Finset ι)) {lo hi : ι → ℚ} (h0 : ∀ j, 0 ≤ lo j)
    (htest : Zc F1 hi ≤ Zc F0 lo) : Robust F0 F1 lo hi := by
  intro r hr
  have h1 := Zc_mono F0 h0 fun j => (hr j).1
  have h2 := Zc_mono F1 (fun j => (h0 j).trans ((hr j).1)) fun j => (hr j).2
  unfold D; linarith

/-! ## Certificate trees -/

/-- A certificate tree. `fix j` branches on the two ends of coordinate `j` (two faces of the box);
`cut j m` splits coordinate `j` at `m`, strictly inside its interval. -/
inductive Cert (ι : Type*) where
  | leaf : Cert ι
  | fix (j : ι) (c₁ c₂ : Cert ι) : Cert ι
  | cut (j : ι) (m : ℚ) (c₁ c₂ : Cert ι) : Cert ι

/-- The checker. Executable for a finite type of mechanisms. -/
def check (F0 F1 : Finset (Finset ι)) : Cert ι → (ι → ℚ) → (ι → ℚ) → Bool
  | .leaf, lo, hi => decide (Zc F1 hi ≤ Zc F0 lo)
  | .fix j c₁ c₂, lo, hi =>
      check F0 F1 c₁ lo (Function.update hi j (lo j)) && check F0 F1 c₂ (Function.update lo j (hi j)) hi
  | .cut j m c₁ c₂, lo, hi =>
      decide (lo j < m) && decide (m < hi j) &&
        check F0 F1 c₁ lo (Function.update hi j m) && check F0 F1 c₂ (Function.update lo j m) hi

/-- Certificates that use cuts only. -/
def Cert.cutOnly : Cert ι → Prop
  | .leaf => True
  | .fix _ _ _ => False
  | .cut _ _ c₁ c₂ => c₁.cutOnly ∧ c₂.cutOnly

theorem inBox_update_low {lo hi r : ι → ℚ} (hr : InBox lo hi r) (j : ι) :
    InBox lo (Function.update hi j (lo j)) (Function.update r j (lo j)) := by
  intro i
  by_cases h : i = j
  · subst h; simp
  · simp only [Function.update_of_ne h]; exact hr i

theorem inBox_update_high {lo hi r : ι → ℚ} (hr : InBox lo hi r) (j : ι) :
    InBox (Function.update lo j (hi j)) hi (Function.update r j (hi j)) := by
  intro i
  by_cases h : i = j
  · subst h; simp
  · simp only [Function.update_of_ne h]; exact hr i

/-- **Soundness.** An accepted certificate proves robustness on the box (lower ends nonnegative). -/
theorem check_sound (F0 F1 : Finset (Finset ι)) (c : Cert ι) :
    ∀ lo hi : ι → ℚ, (∀ j, 0 ≤ lo j) → check F0 F1 c lo hi = true → Robust F0 F1 lo hi := by
  induction c with
  | leaf =>
    intro lo hi h0 h
    exact leaf_sound F0 F1 h0 (of_decide_eq_true h)
  | fix j c₁ c₂ ih₁ ih₂ =>
    intro lo hi h0 h r hr
    simp only [check, Bool.and_eq_true] at h
    have hlo := ih₁ lo _ h0 h.1 _ (inBox_update_low hr j)
    have h0' : ∀ i, 0 ≤ Function.update lo j (hi j) i := by
      intro i; by_cases hij : i = j
      · subst hij; rw [Function.update_self]; linarith [h0 i, (hr i).1, (hr i).2]
      · rw [Function.update_of_ne hij]; exact h0 i
    have hhi := ih₂ _ hi h0' h.2 _ (inBox_update_high hr j)
    rw [D_update] at hlo hhi
    rw [D_eq F0 F1 r j]
    exact affine_nonneg hlo hhi (hr j).1 (hr j).2
  | cut j m c₁ c₂ ih₁ ih₂ =>
    intro lo hi h0 h r hr
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hm1, hm2⟩, h1⟩, h2⟩ := h
    rcases le_total (r j) m with hrm | hrm
    · refine ih₁ lo _ h0 h1 r fun i => ?_
      by_cases hij : i = j
      · subst hij; rw [Function.update_self]; exact ⟨(hr i).1, hrm⟩
      · rw [Function.update_of_ne hij]; exact hr i
    · have h0' : ∀ i, 0 ≤ Function.update lo j m i := by
        intro i; by_cases hij : i = j
        · subst hij; rw [Function.update_self]; linarith [h0 i]
        · rw [Function.update_of_ne hij]; exact h0 i
      refine ih₂ _ hi h0' h2 r fun i => ?_
      by_cases hij : i = j
      · subst hij; rw [Function.update_self]; exact ⟨hrm, (hr i).2⟩
      · rw [Function.update_of_ne hij]; exact hr i

/-- The full tree: fix every coordinate of the list, in order. -/
def full : List ι → Cert ι
  | [] => .leaf
  | j :: l => .fix j (full l) (full l)

theorem check_full (F0 F1 : Finset (Finset ι)) (l : List ι) :
    ∀ lo hi : ι → ℚ, (∀ j, j ∉ l → lo j = hi j) → (∀ j, lo j ≤ hi j) → Robust F0 F1 lo hi →
      check F0 F1 (full l) lo hi = true := by
  induction l with
  | nil =>
    intro lo hi hfix _ hrob
    have hlh : lo = hi := funext fun j => hfix j List.not_mem_nil
    have := hrob lo fun j => ⟨le_rfl, hlh ▸ le_rfl⟩
    unfold D at this
    simp only [full, check, decide_eq_true_eq]
    rw [← hlh]; linarith
  | cons j l ih =>
    intro lo hi hfix hle hrob
    simp only [full, check, Bool.and_eq_true]
    constructor
    · refine ih _ _ (fun i hi => ?_) (fun i => ?_) (fun r hr => hrob r fun i => ?_)
      · by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij]
          exact hfix i fun h => (List.mem_cons.1 h).elim hij hi
      · by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij]; exact hle i
      · have := hr i
        by_cases hij : i = j
        · subst hij; rw [Function.update_self] at this; exact ⟨this.1, this.2.trans (hle i)⟩
        · rw [Function.update_of_ne hij] at this; exact this
    · refine ih _ _ (fun i hi => ?_) (fun i => ?_) (fun r hr => hrob r fun i => ?_)
      · by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij]
          exact hfix i fun h => (List.mem_cons.1 h).elim hij hi
      · by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij]; exact hle i
      · have := hr i
        by_cases hij : i = j
        · subst hij; rw [Function.update_self] at this; exact ⟨(hle i).trans this.1, this.2⟩
        · rw [Function.update_of_ne hij] at this; exact this

/-- **Soundness and completeness without margin.** On a box with positive lower ends, robustness holds
exactly when some certificate is accepted. -/
theorem robust_iff_cert [Fintype ι] (F0 F1 : Finset (Finset ι)) {lo hi : ι → ℚ}
    (h0 : ∀ j, 0 ≤ lo j) (hle : ∀ j, lo j ≤ hi j) :
    Robust F0 F1 lo hi ↔ ∃ c : Cert ι, check F0 F1 c lo hi = true := by
  constructor
  · intro h
    exact ⟨full univ.toList, check_full F0 F1 _ lo hi (fun j hj => absurd (mem_toList.2 (mem_univ j)) hj) hle h⟩
  · rintro ⟨c, hc⟩; exact check_sound F0 F1 c lo hi h0 hc

/-- If the decision fails somewhere in the box, no certificate is accepted. -/
theorem no_cert_of_counterexample (F0 F1 : Finset (Finset ι)) {lo hi r : ι → ℚ}
    (h0 : ∀ j, 0 ≤ lo j) (hr : InBox lo hi r) (hneg : D F0 F1 r < 0) (c : Cert ι) :
    check F0 F1 c lo hi = false := by
  by_contra h
  have := check_sound F0 F1 c lo hi h0 (by simpa using h) r hr
  linarith

/-! ## The root test -/

/-- Mechanisms that occur in some error of `F`. -/
def occ (F : Finset (Finset ι)) : Finset ι := F.biUnion id

theorem Zc_congr (F : Finset (Finset ι)) {r r' : ι → ℚ} (h : ∀ j ∈ occ F, r j = r' j) :
    Zc F r = Zc F r' :=
  sum_congr rfl fun e he => prod_congr rfl fun j hj => h j (mem_biUnion.2 ⟨e, he, hj⟩)

/-- **Exactness of the root test.** If every mechanism occurring in both classes has a degenerate
interval, the decision is robust exactly when `Zc F1 hi ≤ Zc F0 lo`. -/
theorem root_exact (F0 F1 : Finset (Finset ι)) {lo hi : ι → ℚ} (h0 : ∀ j, 0 ≤ lo j)
    (hle : ∀ j, lo j ≤ hi j) (hcom : ∀ j, j ∈ occ F0 → j ∈ occ F1 → lo j = hi j) :
    Robust F0 F1 lo hi ↔ Zc F1 hi ≤ Zc F0 lo := by
  refine ⟨fun h => ?_, leaf_sound F0 F1 h0⟩
  set p : ι → ℚ := fun j => if j ∈ occ F0 then lo j else hi j
  have hp : InBox lo hi p := by
    intro j; simp only [p]; split_ifs
    · exact ⟨le_rfl, hle j⟩
    · exact ⟨hle j, le_rfl⟩
  have e0 : Zc F0 p = Zc F0 lo := Zc_congr F0 fun j hj => by simp [p, hj]
  have e1 : Zc F1 p = Zc F1 hi := Zc_congr F1 fun j hj => by
    simp only [p]; split_ifs with h
    · exact hcom j h hj
    · rfl
  have := h p hp
  unfold D at this; linarith

/-! ## Separating examples -/

section Examples

/-- Example 4.4 of the report: `F0 = {{1}}`, `F1 = {{0,1}}`, `r0 = 1/2`, `r1 ∈ [1,3]`. -/
def ex44F0 : Finset (Finset (Fin 2)) := {{1}}
def ex44F1 : Finset (Finset (Fin 2)) := {{0, 1}}
def ex44lo : Fin 2 → ℚ := fun i => if i = 0 then 1/2 else 1
def ex44hi : Fin 2 → ℚ := fun i => if i = 0 then 1/2 else 3

/-- The root test is sufficient but not necessary: the decision is robust (`D = r1/2 ≥ 1/2`) while
`Zc F1 hi = 3/2 > 1 = Zc F0 lo`. -/
theorem root_test_not_necessary :
    Robust ex44F0 ex44F1 ex44lo ex44hi ∧ ¬ Zc ex44F1 ex44hi ≤ Zc ex44F0 ex44lo := by
  constructor
  · intro r hr
    have h0 := hr 0; have h1 := hr 1
    simp only [ex44lo, ex44hi] at h0 h1
    norm_num at h0 h1
    have : r 0 = 1/2 := le_antisymm h0.2 h0.1
    simp only [D, Zc, wt, ex44F0, ex44F1, sum_singleton, prod_singleton]
    rw [prod_pair (by decide), this]; linarith
  · simp [Zc, wt, ex44F0, ex44F1, ex44lo, ex44hi]; norm_num

/-- Example 3.17 of the report: no checks, `L = e1`, `r0 ∈ [1,2]`, `r1 = 1`. Then `D ≡ 0`. -/
def ex317F0 : Finset (Finset (Fin 2)) := {∅, {0}}
def ex317F1 : Finset (Finset (Fin 2)) := {{1}, {0, 1}}
def ex317lo : Fin 2 → ℚ := fun _ => 1
def ex317hi : Fin 2 → ℚ := fun i => if i = 0 then 2 else 1

theorem ex317_Z0 (r : Fin 2 → ℚ) : Zc ex317F0 r = 1 + r 0 := by
  simp [Zc, wt, ex317F0]

theorem ex317_Z1 (r : Fin 2 → ℚ) : Zc ex317F1 r = r 1 + r 0 * r 1 := by
  unfold Zc ex317F1
  rw [sum_pair (by decide)]
  simp [wt, prod_pair]

/-- Cuts alone never certify a box of this example whose first interval has positive width
(the decision is robust there, with margin zero). -/
theorem no_cut_certificate_aux (c : Cert (Fin 2)) (hc : c.cutOnly) :
    ∀ lo hi : Fin 2 → ℚ, lo 0 < hi 0 → lo 1 = 1 → hi 1 = 1 → check ex317F0 ex317F1 c lo hi = false := by
  induction c with
  | leaf =>
    intro lo hi h01 hl hh
    simp only [check, ex317_Z0, ex317_Z1, hl, hh, decide_eq_false_iff_not, not_le]; linarith
  | fix j c₁ c₂ _ _ => exact absurd hc id
  | cut j m c₁ c₂ ih₁ ih₂ =>
    intro lo hi h01 hl hh
    obtain ⟨hc₁, hc₂⟩ := hc
    simp only [check, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
    by_cases hm : lo j < m ∧ m < hi j
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · right; refine ih₂ hc₂ _ _ ?_ ?_ ?_
        · simpa using hm.2
        · simp [Function.update_apply, hl]
        · exact hh
      · exfalso; have h := hm.1.trans hm.2; rw [hl, hh] at h; exact lt_irrefl _ h
    · left; left; by_contra hn; push Not at hn; exact hm hn

theorem no_cut_certificate (c : Cert (Fin 2)) (hc : c.cutOnly) :
    check ex317F0 ex317F1 c ex317lo ex317hi = false :=
  no_cut_certificate_aux c hc _ _ (by simp [ex317lo, ex317hi]) (by simp [ex317lo]) (by simp [ex317hi])

theorem example_fix_certificate : check ex317F0 ex317F1 (.fix 0 .leaf .leaf) ex317lo ex317hi = true := by
  simp only [check, ex317_Z0, ex317_Z1, Bool.and_eq_true, decide_eq_true_eq]
  simp [ex317lo, ex317hi]

end Examples

/-! ## Strict margin: the leaf criterion and completeness of cuts -/

/-- Mechanisms occurring in both classes. -/
def common (F0 F1 : Finset (Finset ι)) : Finset ι := occ F0 ∩ occ F1

/-- **Leaf criterion.** If `Zc F1 ≤ q * Zc F0` on the box `[lo, hi]` (with `0 < lo ≤ hi`), then
`Zc F1 hi ≤ (∏_{j common} hi j / lo j) * q * Zc F0 lo`. Coordinates outside the common set may be as
wide as one likes. -/
theorem leaf_criterion (F0 F1 : Finset (Finset ι)) {lo hi : ι → ℚ} {q : ℚ} (hpos : ∀ j, 0 < lo j)
    (hle : ∀ j, lo j ≤ hi j) (hq : ∀ r, InBox lo hi r → Zc F1 r ≤ q * Zc F0 r) :
    Zc F1 hi ≤ (∏ j ∈ common F0 F1, hi j / lo j) * (q * Zc F0 lo) := by
  set p : ι → ℚ := fun j => if j ∈ occ F0 then lo j else hi j
  have hp : InBox lo hi p := by
    intro j; simp only [p]; split_ifs
    · exact ⟨le_rfl, hle j⟩
    · exact ⟨hle j, le_rfl⟩
  have e0 : Zc F0 p = Zc F0 lo := Zc_congr F0 fun j hj => by simp [p, hj]
  set g : ι → ℚ := fun j => if j ∈ occ F0 then hi j / lo j else 1
  have hg1 : ∀ j, 1 ≤ g j := by
    intro j; simp only [g]; split_ifs
    · rw [le_div_iff₀ (hpos j)]; linarith [hle j]
    · exact le_rfl
  have hhi : ∀ j, hi j = p j * g j := by
    intro j; simp only [p, g]; split_ifs
    · field_simp [(hpos j).ne']
    · ring
  set ρ := ∏ j ∈ common F0 F1, hi j / lo j
  have hterm : ∀ e ∈ F1, wt hi e ≤ ρ * wt p e := by
    intro e he
    have hsub : e ⊆ occ F1 := fun j hj => mem_biUnion.2 ⟨e, he, hj⟩
    have h1 : wt hi e = wt p e * ∏ j ∈ e, g j := by
      unfold wt; rw [← prod_mul_distrib]; exact prod_congr rfl fun j _ => hhi j
    have h2 : ∏ j ∈ e, g j = ∏ j ∈ e.filter (· ∈ occ F0), hi j / lo j := by
      rw [prod_filter]
    have h3 : ∏ j ∈ e.filter (· ∈ occ F0), hi j / lo j ≤ ρ := by
      apply prod_le_prod_of_subset_of_one_le₀
      · intro j hj
        obtain ⟨hje, hj0⟩ := mem_filter.1 hj
        exact mem_inter.2 ⟨hj0, hsub hje⟩
      · intro j _; exact div_nonneg ((hpos j).le.trans (hle j)) (hpos j).le
      · intro j _ _; rw [le_div_iff₀ (hpos j)]; linarith [hle j]
    have hwp : 0 ≤ wt p e := prod_nonneg fun j _ => (hpos j).le.trans (hp j).1
    rw [h1, h2, mul_comm (wt p e)]
    exact mul_le_mul_of_nonneg_right h3 hwp
  have hsum : Zc F1 hi ≤ ρ * Zc F1 p := by
    unfold Zc; rw [mul_sum]; exact sum_le_sum hterm
  have hρ : 0 ≤ ρ := prod_nonneg fun j _ => div_nonneg ((hpos j).le.trans (hle j)) (hpos j).le
  calc Zc F1 hi ≤ ρ * Zc F1 p := hsum
    _ ≤ ρ * (q * Zc F0 p) := mul_le_mul_of_nonneg_left (hq p hp) hρ
    _ = ρ * (q * Zc F0 lo) := by rw [e0]

/-- `(1 + x)^n * (1 - n x) ≤ 1` for `x ≥ 0`. -/
theorem one_add_pow_mul_le (x : ℚ) (hx : 0 ≤ x) : ∀ n : ℕ, (1 + x) ^ n * (1 - n * x) ≤ 1
  | 0 => by simp
  | n + 1 => by
    have ih := one_add_pow_mul_le x hx n
    have hp : 0 ≤ (1 + x) ^ n := pow_nonneg (by linarith) n
    have : (1 + x) * (1 - ((n : ℚ) + 1) * x) ≤ 1 - n * x := by
      nlinarith [mul_nonneg (by positivity : (0:ℚ) ≤ (n : ℚ) + 1) (sq_nonneg x)]
    calc (1 + x) ^ (n + 1) * (1 - ((n + 1 : ℕ) : ℚ) * x)
        = (1 + x) ^ n * ((1 + x) * (1 - ((n : ℚ) + 1) * x)) := by push_cast; ring
      _ ≤ (1 + x) ^ n * (1 - n * x) := mul_le_mul_of_nonneg_left this hp
      _ ≤ 1 := ih

/-- Sub-boxes of the box `[a, b]`. -/
def Sub (a b lo hi : ι → ℚ) : Prop := ∀ j, a j ≤ lo j ∧ lo j ≤ hi j ∧ hi j ≤ b j

/-- Halving one coordinate `n` times: if every sub-box whose `j`-th width is at most `w` (and whose
other coordinates satisfy `P`) has an accepted cut certificate, so has every sub-box whose `j`-th width
is at most `2^n w`. -/
theorem halve (F0 F1 : Finset (Finset ι)) (a b : ι → ℚ) (j : ι) (w : ℚ) (hw : 0 < w)
    (P : (ι → ℚ) → (ι → ℚ) → Prop)
    (hP : ∀ lo hi m, P lo hi → P lo (Function.update hi j m) ∧ P (Function.update lo j m) hi)
    (base : ∀ lo hi, Sub a b lo hi → P lo hi → hi j - lo j ≤ w →
      ∃ c : Cert ι, c.cutOnly ∧ check F0 F1 c lo hi = true) :
    ∀ n : ℕ, ∀ lo hi, Sub a b lo hi → P lo hi → hi j - lo j ≤ 2 ^ n * w →
      ∃ c : Cert ι, c.cutOnly ∧ check F0 F1 c lo hi = true := by
  intro n
  induction n with
  | zero => intro lo hi hs hp hwd; exact base lo hi hs hp (by simpa using hwd)
  | succ n ih =>
    intro lo hi hs hp hwd
    by_cases hsmall : hi j - lo j ≤ w
    · exact base lo hi hs hp hsmall
    push Not at hsmall
    set m := (lo j + hi j) / 2
    have hm1 : lo j < m := by simp only [m]; linarith
    have hm2 : m < hi j := by simp only [m]; linarith
    have hpow : (2 : ℚ) ^ (n + 1) = 2 * 2 ^ n := by ring
    obtain ⟨c₁, hc₁, h₁⟩ := ih lo (Function.update hi j m) (fun i => by
        have := hs i
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; exact ⟨this.1, hm1.le, hm2.le.trans this.2.2⟩
        · rw [Function.update_of_ne hij]; exact this) (hP lo hi m hp).1
      (by rw [Function.update_self]; simp only [m]; rw [hpow] at hwd; linarith)
    obtain ⟨c₂, hc₂, h₂⟩ := ih (Function.update lo j m) hi (fun i => by
        have := hs i
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; exact ⟨this.1.trans hm1.le, hm2.le, this.2.2⟩
        · rw [Function.update_of_ne hij]; exact this) (hP lo hi m hp).2
      (by rw [Function.update_self]; simp only [m]; rw [hpow] at hwd; linarith)
    refine ⟨.cut j m c₁ c₂, ⟨hc₁, hc₂⟩, ?_⟩
    simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hm1, hm2⟩, h₁⟩, h₂⟩

/-- **Completeness of cuts under a strict margin.** If `Zc F1 ≤ q * Zc F0` on the box `[a, b]` with
`q < 1` and `0 < a ≤ b`, then some certificate using cuts only is accepted. -/
theorem cut_complete_of_margin [Fintype ι] (F0 F1 : Finset (Finset ι)) {a b : ι → ℚ} {q : ℚ}
    (hpos : ∀ j, 0 < a j) (hab : ∀ j, a j ≤ b j) (hq1 : q < 1)
    (hq : ∀ r, InBox a b r → Zc F1 r ≤ q * Zc F0 r) :
    ∃ c : Cert ι, c.cutOnly ∧ check F0 F1 c a b = true := by
  classical
  -- a uniform lower bound for the lower ends
  obtain ⟨A, hA, hAle⟩ : ∃ A : ℚ, 0 < A ∧ ∀ j, A ≤ a j := by
    by_cases hne : (univ : Finset ι).Nonempty
    · exact ⟨univ.inf' hne a, (lt_inf'_iff hne).2 fun j _ => hpos j, fun j => inf'_le _ (mem_univ j)⟩
    · exact ⟨1, one_pos, fun j => absurd ⟨j, mem_univ j⟩ hne⟩
  set N := (common F0 F1).card
  have hq0 : 0 ≤ 1 - q := by linarith
  set x := (1 - q) / (N + 1)
  have hx : 0 ≤ x := div_nonneg hq0 (by positivity)
  set w := A * x
  -- the base case: every sub-box whose widths are all at most `w` passes the leaf test
  have leaf_ok : ∀ lo hi, Sub a b lo hi → (∀ j, hi j - lo j ≤ w) → check F0 F1 .leaf lo hi = true := by
    intro lo hi hs hwd
    have hlo : ∀ j, 0 < lo j := fun j => (hpos j).trans_le (hs j).1
    have hq' : ∀ r, InBox lo hi r → Zc F1 r ≤ q * Zc F0 r := fun r hr =>
      hq r fun j => ⟨(hs j).1.trans (hr j).1, (hr j).2.trans (hs j).2.2⟩
    have hcrit := leaf_criterion F0 F1 hlo (fun j => (hs j).2.1) hq'
    have hratio : ∀ j, hi j / lo j ≤ 1 + x := by
      intro j
      rw [div_le_iff₀ (hlo j)]
      have : hi j - lo j ≤ lo j * x := (hwd j).trans (mul_le_mul_of_nonneg_right ((hAle j).trans (hs j).1) hx)
      linarith
    have hprod : ∏ j ∈ common F0 F1, hi j / lo j ≤ (1 + x) ^ N := by
      rw [← prod_const]
      exact prod_le_prod₀ (fun j _ => div_nonneg ((hlo j).le.trans (hs j).2.1) (hlo j).le)
        (fun j _ => hratio j)
    have hbern := one_add_pow_mul_le x hx N
    have hNx : (N : ℚ) * x ≤ 1 - q := by
      simp only [x]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have hZ0 : 0 ≤ Zc F0 lo := Zc_nonneg F0 fun j => (hlo j).le
    have hpowpos : 0 ≤ (1 + x) ^ N := pow_nonneg (by linarith) N
    -- (1+x)^N * q ≤ 1
    have hkey : (1 + x) ^ N * q ≤ 1 := by
      rcases le_or_gt q 0 with hq0' | hq0'
      · nlinarith
      · have : q ≤ 1 - N * x := by
          have hstrict : (N : ℚ) * x ≤ (1 - q) * N / (N + 1) := by
            simp only [x]; rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]; nlinarith
          have : (1 - q) * N / (N + 1) ≤ 1 - q := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          linarith
        calc (1 + x) ^ N * q ≤ (1 + x) ^ N * (1 - N * x) := mul_le_mul_of_nonneg_left this hpowpos
          _ ≤ 1 := hbern
    simp only [check, decide_eq_true_eq]
    rcases lt_or_ge (q * Zc F0 lo) 0 with h | h
    · have hρ : 0 ≤ ∏ j ∈ common F0 F1, hi j / lo j :=
        prod_nonneg fun j _ => div_nonneg ((hlo j).le.trans (hs j).2.1) (hlo j).le
      have : (∏ j ∈ common F0 F1, hi j / lo j) * (q * Zc F0 lo) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hρ h.le
      linarith
    calc Zc F1 hi ≤ (∏ j ∈ common F0 F1, hi j / lo j) * (q * Zc F0 lo) := hcrit
      _ ≤ (1 + x) ^ N * (q * Zc F0 lo) := mul_le_mul_of_nonneg_right hprod h
      _ = ((1 + x) ^ N * q) * Zc F0 lo := by ring
      _ ≤ 1 * Zc F0 lo := mul_le_mul_of_nonneg_right hkey hZ0
      _ = Zc F0 lo := one_mul _
  -- the width bound `w` is positive when `q < 1`
  have hw : 0 < w := mul_pos hA (div_pos (by linarith) (by positivity))
  -- a number of halvings that reduces every width below `w`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ j, b j - a j ≤ 2 ^ n * w := by
    obtain ⟨M, hM⟩ : ∃ M : ℚ, ∀ j, b j - a j ≤ M := by
      by_cases hne : (univ : Finset ι).Nonempty
      · exact ⟨univ.sup' hne fun j => b j - a j, fun j => le_sup' (fun j => b j - a j) (mem_univ j)⟩
      · exact ⟨0, fun j => absurd ⟨j, mem_univ j⟩ hne⟩
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / w) (by norm_num : (1 : ℚ) < 2)
    refine ⟨n, fun j => (hM j).trans ?_⟩
    rw [div_lt_iff₀ hw] at hn; linarith
  -- halve the coordinates one after the other, by induction over the set of coordinates already small
  have main : ∀ S : Finset ι, ∀ lo hi, Sub a b lo hi → (∀ j ∉ S, hi j - lo j ≤ w) →
      ∃ c : Cert ι, c.cutOnly ∧ check F0 F1 c lo hi = true := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro lo hi hs hwd; exact ⟨.leaf, trivial, leaf_ok lo hi hs fun j => hwd j (notMem_empty j)⟩
    | @insert j S hj ih =>
      intro lo hi hs hwd
      refine halve F0 F1 a b j w hw (fun lo hi => ∀ i ∉ insert j S, hi i - lo i ≤ w) ?_ ?_ n lo hi hs hwd ?_
      · intro lo hi m hP
        constructor
        · intro i hi'
          have hij : i ≠ j := fun h => hi' (h ▸ mem_insert_self _ _)
          rw [Function.update_of_ne hij]; exact hP i hi'
        · intro i hi'
          have hij : i ≠ j := fun h => hi' (h ▸ mem_insert_self _ _)
          rw [Function.update_of_ne hij]; exact hP i hi'
      · intro lo hi hs hP hsmall
        refine ih lo hi hs fun i hi' => ?_
        by_cases hij : i = j
        · subst hij; exact hsmall
        · exact hP i fun h => (mem_insert.1 h).elim hij hi'
      · have := hs j
        linarith [hn j, this.1, this.2.2]
  exact main univ a b (fun j => ⟨le_rfl, hab j, le_rfl⟩) fun j hj => absurd (mem_univ j) hj

end QecCert.Degenerate
