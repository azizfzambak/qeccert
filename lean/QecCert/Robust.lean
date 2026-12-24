import QecCert.Plain
import QecCert.RobustExec
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Robust verdicts: one certificate for a whole box of models

`u` ranges over all weight functions with `δ * lo ≤ a * u ≤ δ * hi` for some positive factor `a`. The factor is free because
multiplying all weights by a positive number changes no comparison between faults. Rounding is part of the box: round `lo` down
and `hi` up. Faults are finite sets of mechanism numbers, as in `Plain`. The three theorems to read are `robust_correct`,
`robust_wrong` and `robust_refutable`.
-/

namespace QecCert.Plain
open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Total weight for weights `u`. -/
def ucost (u : ℕ → K) (F : Finset ℕ) : K := ∑ j ∈ F, u j

/-- `F` explains the syndrome, and no explanation is lighter for the weights `u`. -/
def LightestFor (D : SDem) (fired : List ℕ) (u : ℕ → K) (F : Finset ℕ) : Prop :=
  Explains D fired F ∧ ∀ G, Explains D fired G → ucost u F ≤ ucost u G

/-- `u` lies between the weights of `lo` and of `hi`, in units of `δ`. -/
def InBox (lo hi : SDem) (δ : K) (u : ℕ → K) : Prop :=
  ∀ j < lo.cols.size, δ * (lo.col j).w ≤ u j ∧ u j ≤ δ * (hi.col j).w

/-! ## The corner model -/

section corner
variable (lo hi : SDem)

theorem corner_size (W : List ℕ) : (corner lo hi W).cols.size = lo.cols.size := by
  unfold corner
  simp only
  generalize lo.cols = a
  induction W generalizing a with
  | nil => rfl
  | cons j W ih => simp only [List.foldl_cons]; rw [ih]; simp

theorem fold_get (W : List ℕ) (a : Array Col) (j : ℕ) (hj : j < a.size) :
    (W.foldl (fun a j => a.modify j fun c => { c with w := (hi.col j).w }) a).getD j ⟨[], 0⟩ =
      ⟨(a.getD j ⟨[], 0⟩).rows, if j ∈ W then (hi.col j).w else (a.getD j ⟨[], 0⟩).w⟩ := by
  induction W generalizing a with
  | nil => simp
  | cons i W ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by simpa using hj)]
    by_cases hij : i = j
    · subst hij
      simp [Array.getD, hj, Array.getElem_modify]
    · have : j ≠ i := fun h => hij h.symm
      simp [Array.getD, hj, Array.getElem_modify, hij, this]

theorem corner_col (W : List ℕ) {j : ℕ} (hj : j < lo.cols.size) :
    (corner lo hi W).col j = ⟨(lo.col j).rows, if j ∈ W then (hi.col j).w else (lo.col j).w⟩ :=
  fold_get hi W lo.cols j hj

theorem corner_rows (W : List ℕ) (j : ℕ) : ((corner lo hi W).col j).rows = (lo.col j).rows := by
  by_cases hj : j < lo.cols.size
  · rw [corner_col lo hi W hj]
  · have h1 : lo.col j = ⟨[], 0⟩ := by simp [SDem.col, hj]
    have h2 : (corner lo hi W).col j = ⟨[], 0⟩ := by
      have := corner_size lo hi W
      simp only [SDem.col, Array.getD]
      rw [dite_eq_right (by omega)]
    rw [h1, h2]

theorem corner_adj (W : List ℕ) : (corner lo hi W).adj = lo.adj := by
  have h : ∀ r, (corner lo hi W).row r = lo.row r := by
    intro r
    unfold SDem.row
    rw [corner_size]
    exact List.filter_congr fun j _ => by rw [corner_rows]
  unfold SDem.adj
  simp only [h]
  rfl

theorem corner_wf (W : List ℕ) (h : lo.wf = true) : (corner lo hi W).wf = true := by
  simp only [SDem.wf, Bool.and_eq_true, Array.all_eq_true] at h ⊢
  refine ⟨h.1, fun j hj => ?_⟩
  have hj' : j < lo.cols.size := by rwa [corner_size] at hj
  have h1 : (corner lo hi W).cols[j] = (corner lo hi W).col j := by simp [SDem.col, hj]
  have h2 : lo.cols[j] = lo.col j := by simp [SDem.col, hj']
  have := h.2 j hj'
  rw [h1, corner_rows, ← h2]
  exact this

theorem corner_touching (W : List ℕ) (F : Finset ℕ) (r : ℕ) :
    touching (corner lo hi W) F r = touching lo F r := by
  unfold touching; simp only [corner_rows]

theorem corner_explains (W : List ℕ) (fired : List ℕ) (F : Finset ℕ) :
    Explains (corner lo hi W) fired F ↔ Explains lo fired F := by
  unfold Explains; rw [corner_size]; simp only [corner_touching]; rfl

theorem corner_agrees (W : List ℕ) (pred : List ℕ) (F : Finset ℕ) :
    Agrees (corner lo hi W) pred F ↔ Agrees lo pred F := by
  unfold Agrees; simp only [corner_touching]; rfl

end corner

/-- **Corner lemma.** For every weight function in the box, `G` exceeds `W` by at least as much as in the corner of `W`. -/
theorem corner_gap {lo hi : SDem} {δ : K} {u : ℕ → K} (hu : InBox lo hi δ u) (W : List ℕ)
    {F G : Finset ℕ} (hF : ∀ j, j ∈ F ↔ j ∈ W) (hFn : ∀ j ∈ F, j < lo.cols.size) (hGn : ∀ j ∈ G, j < lo.cols.size) :
    δ * cost (corner lo hi W) G - δ * cost (corner lo hi W) F ≤ ucost u G - ucost u F := by
  classical
  set w : ℕ → K := fun j => δ * (((corner lo hi W).col j).w : K) with hw
  have cw : ∀ H : Finset ℕ, δ * (cost (corner lo hi W) H : K) = ∑ j ∈ H, w j := by
    intro H; simp only [cost, hw]; push_cast; rw [mul_sum]
  have hin : ∀ j ∈ F, u j - w j ≤ 0 := by
    intro j hj
    have := (hu j (hFn j hj)).2
    simp only [hw]; rw [corner_col lo hi W (hFn j hj)]
    rw [ite_eq_left ((hF j).mp hj)]; linarith
  have hout : ∀ j ∈ G, j ∉ F → 0 ≤ u j - w j := by
    intro j hj hjF
    have := (hu j (hGn j hj)).1
    simp only [hw]; rw [corner_col lo hi W (hGn j hj)]
    rw [ite_eq_right fun h => hjF ((hF j).mpr h)]; linarith
  have h1 : ∑ j ∈ F, (u j - w j) ≤ ∑ j ∈ G ∩ F, (u j - w j) := by
    rw [← sum_sdiff (inter_subset_right : G ∩ F ⊆ F)]
    have := sum_nonpos fun j (hj : j ∈ F \ (G ∩ F)) => hin j (mem_sdiff.mp hj).1
    linarith
  have h2 : ∑ j ∈ G ∩ F, (u j - w j) ≤ ∑ j ∈ G, (u j - w j) := by
    rw [← sum_sdiff (inter_subset_left : G ∩ F ⊆ G)]
    have := sum_nonneg fun j (hj : j ∈ G \ (G ∩ F)) =>
      hout j (mem_sdiff.mp hj).1 fun h => (mem_sdiff.mp hj).2 (mem_inter.mpr ⟨(mem_sdiff.mp hj).1, h⟩)
    linarith
  have h3 := h1.trans h2
  rw [sum_sub_distrib, sum_sub_distrib] at h3
  rw [cw, cw]; unfold ucost; linarith

/-! ## The explicit fault of a verdict is the one in the certificate -/

private theorem optCheck_src {α β : Type} {f : α → Option β} {a : Option α} {b : β}
    (h : optCheck f a = some (some b)) : ∃ x, a = some x ∧ f x = some b := by
  cases a with
  | none => simp [optCheck] at h
  | some x => exact ⟨x, rfl, by simpa [optCheck] using h⟩

private theorem fault_set {D : SDem} (hD : D.wf = true) {fired pred W : List ℕ} {x : Found}
    (hs : shotWf D fired pred = true) (h : checkFault D (rhsBits D fired pred) W = some x) :
    Explains D fired W.toFinset ∧ (x.same = true ↔ Agrees D pred W.toFinset) ∧ cost D W.toFinset = x.w ∧
      W.toFinset.card = x.size := by
  simp only [shotWf, Bool.and_eq_true] at hs
  have hf := sortedBelow_spec _ _ hs.1
  have hp := sortedBelow_spec _ _ hs.2
  have hW : sortedBelow D.cols.size W = true := by
    unfold checkFault at h
    simp only at h
    split at h
    · rename_i hc; simp only [Bool.and_eq_true] at hc; exact hc.1
    · cases h
  have hW' := sortedBelow_spec _ _ hW
  have hn : W.Nodup := hW'.2.imp fun h => Nat.ne_of_lt h
  have hsize : W.toFinset.card = x.size := by
    rw [List.toFinset_card_of_nodup hn]
    unfold checkFault at h
    simp only at h
    split at h
    · injection h with h; rw [← h]
    · cases h
  have hb : ∀ j ∈ W.toFinset, j < D.cols.size := fun j hj => hW'.1 j (List.mem_toFinset.mp hj)
  have hv : vec D.cols.size W = bits D.cols.size W.toFinset := by
    funext j; simp [vec, bits, cnt_nodup hn]
  obtain ⟨h1, h2, _, h4⟩ := checkFault_spec D fired pred W hf.1 x h
  rw [hv] at h1 h2 h4
  exact ⟨(consistent_iff hD (hf.2.imp fun h => Nat.ne_of_lt h) hb).mp h1,
    h4.trans (class_iff hD (hp.2.imp fun h => Nat.ne_of_lt h) hb), (weight_bits hb).symm.trans h2, hsize⟩

private theorem fallback_not_correct (g : ℕ) (ctr : Option Found) (same : Option ℕ) (a b n : ℕ) (o : Bool) :
    combine.fallback g ctr same ≠ .correct a b n o := by
  unfold combine.fallback; split
  · split <;> simp
  · simp

theorem correct_witness {D : SDem} (hD : D.wf = true) {fired pred : List ℕ} {c : Cert} {Γ w n : ℕ} {o : Bool}
    (h : verdict D fired pred c = .correct Γ w n o) {W : List ℕ} (hc : c.witness = some W) :
    Explains D fired W.toFinset ∧ Agrees D pred W.toFinset ∧ cost D W.toFinset = w ∧ W.toFinset.card = n := by
  unfold verdict verdictWith at h
  split at h
  · rename_i hs
    simp only at h
    split at h
    · rename_i g wt syn ctr same h1 h2 h3 h4 h5
      unfold combine at h
      split at h
      · obtain ⟨x, hx, hx'⟩ := optCheck_src h2
        split at h
        · injection h with _ hw' hn' _
          obtain rfl : W = x := by rw [hc] at hx; injection hx
          have := fault_set hD hs hx'
          exact ⟨this.1, this.2.1.mp rfl, this.2.2.1.trans hw', this.2.2.2.trans hn'⟩
        · exact absurd h (fallback_not_correct _ _ _ _ _ _ _)
      · exact absurd h (fallback_not_correct _ _ _ _ _ _ _)
      · exact absurd h (fallback_not_correct _ _ _ _ _ _ _)
    · cases h
  · cases h

private theorem fallback_wrong_src {g : ℕ} {ctr : Option Found} {same : Option ℕ} {a b n : ℕ}
    (h : combine.fallback g ctr same = .wrong a b n) : ctr = some ⟨a, n, false⟩ := by
  unfold combine.fallback at h
  split at h
  · split at h
    · injection h with h1 h2 h3; subst h1; subst h3; rfl
    · cases h
  · cases h

private theorem wrong_counter {D : SDem} (hD : D.wf = true) {fired pred : List ℕ} {c : Cert} {w Λ n : ℕ}
    (h : verdict D fired pred c = .wrong w Λ n) {W : List ℕ} (hc : c.counter = some W) :
    Explains D fired W.toFinset ∧ ¬ Agrees D pred W.toFinset ∧ cost D W.toFinset = w := by
  unfold verdict verdictWith at h
  split at h
  · rename_i hs
    simp only at h
    split at h
    · rename_i g wt syn ctr same h1 h2 h3 h4 h5
      have hfb : ∃ g', combine.fallback g' ctr same = .wrong w Λ n := by
        unfold combine at h
        split at h
        · split at h
          · cases h
          · exact ⟨_, h⟩
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
      obtain ⟨g', hg'⟩ := hfb
      have hctr := fallback_wrong_src hg'
      rw [hctr] at h4
      obtain ⟨x, hx, hx'⟩ := optCheck_src h4
      obtain rfl : W = x := by rw [hc] at hx; injection hx
      have := fault_set hD hs hx'
      exact ⟨this.1, fun ha => by simpa using this.2.1.mpr ha, this.2.2.1⟩
    · cases h
  · cases h

private theorem correctGap_eq {v : Verdict} {g : ℕ} (h : v.correctGap = some g) :
    ∃ Γ w n o, v = .correct Γ w n o ∧ Γ - w = g := by
  cases v <;> simp_all [Verdict.correctGap]

private theorem wrongGap_eq {v : Verdict} {g : ℕ} (h : v.wrongGap = some g) :
    ∃ w Λ n, v = .wrong w Λ n ∧ Λ - w = g := by
  cases v <;> simp_all [Verdict.wrongGap]

/-! ## The statements -/

variable {lo hi : SDem} {fired pred : List ℕ} {c : Cert} {gap : ℕ}

/-- **Robustly correct.** One set `F` explains the syndrome, agrees with the prediction, and for every weight function in the box
it is lighter by at least `δ * gap > 0` than every explanation that disagrees. -/
theorem robust_correct_gap (hD : lo.wf = true) (h : robustVerdict lo hi fired pred c = .correct gap) :
    0 < gap ∧ ∃ F, Explains lo fired F ∧ Agrees lo pred F ∧ ∀ (δ : K) (u : ℕ → K), 0 < δ → InBox lo hi δ u →
      ∀ G, Explains lo fired G → ¬ Agrees lo pred G → ucost u F + δ * gap ≤ ucost u G := by
  unfold robustVerdict robustVerdictWith at h
  split at h
  · simp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h
  · rename_i W _ hW
    simp only at h
    rw [← corner_adj lo hi W] at h
    split at h
    · rename_i g hv
      obtain ⟨Γ, w, n, o, hv, hg⟩ := correctGap_eq hv
      injection h with h
      have hC := corner_wf lo hi W hD
      obtain ⟨_, hlt, hall, _⟩ := correct hC hv
      obtain ⟨h1, h2, h3, _⟩ := correct_witness hC hv hW
      rw [corner_explains] at h1; rw [corner_agrees] at h2
      refine ⟨by omega, W.toFinset, h1, h2, fun δ u hδ hu G hG hne => ?_⟩
      have h4 := hall G ((corner_explains lo hi W fired G).mpr hG) (fun ha => hne ((corner_agrees lo hi W pred G).mp ha))
      have h5 := corner_gap hu W (fun j => List.mem_toFinset) h1.1 hG.1
      have h6 : w + gap ≤ cost (corner lo hi W) G := by omega
      have h7 : δ * ((w + gap : ℕ) : K) ≤ δ * cost (corner lo hi W) G :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h6) hδ.le
      rw [h3] at h5; push_cast at h7; linarith
    · split at h <;> cases h
  · cases h

/-- **Robustly wrong.** One set `F` explains the syndrome, disagrees with the prediction, and for every weight function in the box
it is lighter by at least `δ * gap > 0` than every explanation that agrees. -/
theorem robust_wrong_gap (hD : lo.wf = true) (h : robustVerdict lo hi fired pred c = .wrong gap) :
    0 < gap ∧ ∃ F, Explains lo fired F ∧ ¬ Agrees lo pred F ∧ ∀ (δ : K) (u : ℕ → K), 0 < δ → InBox lo hi δ u →
      ∀ G, Explains lo fired G → Agrees lo pred G → ucost u F + δ * gap ≤ ucost u G := by
  unfold robustVerdict robustVerdictWith at h
  split at h
  · rename_i W hW
    simp only at h
    rw [← corner_adj lo hi W] at h
    split at h
    · rename_i g hv
      obtain ⟨w, Λ, n, hv, hg⟩ := wrongGap_eq hv
      injection h with h
      have hC := corner_wf lo hi W hD
      obtain ⟨_, hlt, hall, _⟩ := wrong hC hv
      obtain ⟨h1, h2, h3⟩ := wrong_counter hC hv hW
      rw [corner_explains] at h1; rw [corner_agrees] at h2
      refine ⟨by omega, W.toFinset, h1, h2, fun δ u hδ hu G hG ha => ?_⟩
      have h4 := hall G ((corner_explains lo hi W fired G).mpr hG) ((corner_agrees lo hi W pred G).mpr ha)
      have h5 := corner_gap hu W (fun j => List.mem_toFinset) h1.1 hG.1
      have h6 : w + gap ≤ cost (corner lo hi W) G := by omega
      have h7 : δ * ((w + gap : ℕ) : K) ≤ δ * cost (corner lo hi W) G :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h6) hδ.le
      rw [h3] at h5; push_cast at h7; linarith
    · split at h
      · cases h
      · split at h <;> cases h
  · simp only at h
    split at h
    · cases h
    · split at h <;> cases h
  · cases h

/-- Scaling all weights by a positive number does not change which faults are lightest. -/
theorem lightest_scale {D : SDem} {u : ℕ → K} {a : K} (ha : 0 < a) {F : Finset ℕ} :
    LightestFor D fired (fun j => a * u j) F ↔ LightestFor D fired u F := by
  have h : ∀ G, ucost (fun j => a * u j) G = a * ucost u G := fun G => by simp only [ucost, mul_sum]
  unfold LightestFor
  simp only [h, mul_le_mul_iff_right₀ ha]

/-- If some positive multiple of `u` lies in the box, every lightest explanation for `u` agrees with the prediction. -/
theorem robust_correct (hD : lo.wf = true) (h : robustVerdict lo hi fired pred c = .correct gap)
    {δ a : K} {u : ℕ → K} (hδ : 0 < δ) (ha : 0 < a) (hu : InBox lo hi δ fun j => a * u j) {G : Finset ℕ}
    (hG : LightestFor lo fired u G) : Agrees lo pred G := by
  obtain ⟨hg, F, hF, _, hall⟩ := robust_correct_gap (K := K) hD h
  have hG' := (lightest_scale ha).mpr hG
  by_contra hne
  have h1 := hall δ _ hδ hu G hG.1 hne
  have h2 := hG'.2 F hF
  have h3 : 0 < δ * (gap : K) := mul_pos hδ (by exact_mod_cast hg)
  linarith

/-- If some positive multiple of `u` lies in the box, no lightest explanation for `u` agrees with the prediction. -/
theorem robust_wrong (hD : lo.wf = true) (h : robustVerdict lo hi fired pred c = .wrong gap)
    {δ a : K} {u : ℕ → K} (hδ : 0 < δ) (ha : 0 < a) (hu : InBox lo hi δ fun j => a * u j) {G : Finset ℕ}
    (hG : LightestFor lo fired u G) : ¬ Agrees lo pred G := by
  obtain ⟨hg, F, hF, _, hall⟩ := robust_wrong_gap (K := K) hD h
  have hG' := (lightest_scale ha).mpr hG
  intro hag
  have h1 := hall δ _ hδ hu G hG.1 hag
  have h2 := hG'.2 F hF
  have h3 : 0 < δ * (gap : K) := mul_pos hδ (by exact_mod_cast hg)
  linarith

/-- Compatible models have the same rows, so they agree on what explains a syndrome and on classes. -/
private theorem box_spec (h : isBox lo hi = true) : lo.m = hi.m ∧ lo.k = hi.k ∧ lo.cols.size = hi.cols.size ∧
    (∀ j, (lo.col j).rows = (hi.col j).rows) ∧ ∀ j < lo.cols.size, (lo.col j).w ≤ (hi.col j).w := by
  simp only [isBox, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun j => ?_, fun j hj => (h4 j hj).2⟩
  by_cases hj : j < lo.cols.size
  · exact (h4 j hj).1
  · have e1 : lo.col j = ⟨[], 0⟩ := by simp [SDem.col, hj]
    have e2 : hi.col j = ⟨[], 0⟩ := by simp [SDem.col, h3 ▸ hj]
    rw [e1, e2]

/-- **Refutable.** Some weight function `u` in the box makes one explanation `F` that disagrees with the prediction lighter, by at
least `δ * gap > 0`, than every explanation that agrees. -/
theorem robust_refutable_gap (hD : lo.wf = true) (hB : isBox lo hi = true)
    (h : robustVerdict lo hi fired pred c = .refutable gap) {δ : K} (hδ : 0 < δ) :
    0 < gap ∧ ∃ u : ℕ → K, InBox lo hi δ u ∧ ∃ F, Explains lo fired F ∧ ¬ Agrees lo pred F ∧
      ∀ G, Explains lo fired G → Agrees lo pred G → ucost u F + δ * gap ≤ ucost u G := by
  obtain ⟨hm, hk, hs, hr, hw⟩ := box_spec hB
  have ht : ∀ F r, touching hi F r = touching lo F r := fun F r => by unfold touching; simp only [hr]
  have hE : ∀ F, Explains hi fired F ↔ Explains lo fired F := fun F => by
    unfold Explains; simp only [ht, hm, hs]
  have hA : ∀ F, Agrees hi pred F ↔ Agrees lo pred F := fun F => by
    unfold Agrees; simp only [ht, hm, hk]
  have hwf : hi.wf = true := by
    simp only [SDem.wf, Bool.and_eq_true, Array.all_eq_true] at hD ⊢
    refine ⟨hk ▸ hD.1, fun j hj => ?_⟩
    have hj' : j < lo.cols.size := hs ▸ hj
    have h1 : hi.cols[j] = hi.col j := by simp [SDem.col, hj]
    have h2 : lo.cols[j] = lo.col j := by simp [SDem.col, hj']
    have := hD.2 j hj'
    rw [h1, ← hr, ← h2, ← hm, ← hk]
    exact this
  have hadj : hi.adj = lo.adj := by
    have h : ∀ r, hi.row r = lo.row r := fun r => by
      unfold SDem.row; rw [← hs]; exact List.filter_congr fun j _ => by rw [hr]
    unfold SDem.adj; simp only [h]
    exact Array.ext (by simp [hm, hk]) fun _ _ _ => by simp
  unfold robustVerdict robustVerdictWith at h
  split at h
  · rename_i W hW
    simp only at h
    split at h
    · cases h
    · rw [← hadj, ← corner_adj hi lo W] at h
      split at h
      · rename_i g hv
        obtain ⟨w, Λ, n, hv, hg⟩ := wrongGap_eq hv
        injection h with h
        have hC := corner_wf hi lo W hwf
        obtain ⟨_, hlt, hall, _⟩ := wrong hC hv
        obtain ⟨h1, h2, h3⟩ := wrong_counter hC hv hW
        rw [corner_explains, hE] at h1; rw [corner_agrees, hA] at h2
        have hc : ∀ G, ucost (fun j => δ * (((corner hi lo W).col j).w : K)) G = δ * cost (corner hi lo W) G := fun G => by
          simp only [ucost, cost]; push_cast; rw [mul_sum]
        refine ⟨by omega, fun j => δ * (((corner hi lo W).col j).w : K), fun j hj => ?_, W.toFinset, h1, h2, fun G hG ha => ?_⟩
        · have hcol := corner_col hi lo W (hs ▸ hj : j < hi.cols.size)
          have hle := hw j hj
          have : (lo.col j).w ≤ ((corner hi lo W).col j).w ∧ ((corner hi lo W).col j).w ≤ (hi.col j).w := by
            rw [hcol]; simp only; split <;> omega
          exact ⟨mul_le_mul_of_nonneg_left (by exact_mod_cast this.1) hδ.le,
            mul_le_mul_of_nonneg_left (by exact_mod_cast this.2) hδ.le⟩
        · have h4 := hall G ((corner_explains hi lo W fired G).mpr ((hE G).mpr hG))
            ((corner_agrees hi lo W pred G).mpr ((hA G).mpr ha))
          have h6 : w + gap ≤ cost (corner hi lo W) G := by omega
          have h7 : δ * ((w + gap : ℕ) : K) ≤ δ * cost (corner hi lo W) G :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast h6) hδ.le
          rw [hc, hc, h3]; push_cast at h7; linarith
      · split at h <;> cases h
  · simp only at h
    split at h
    · cases h
    · split at h <;> cases h
  · cases h

/-- **Refutable**, in terms of lightest explanations. -/
theorem robust_refutable (hD : lo.wf = true) (hB : isBox lo hi = true)
    (h : robustVerdict lo hi fired pred c = .refutable gap) {δ : K} (hδ : 0 < δ) :
    ∃ u : ℕ → K, InBox lo hi δ u ∧ ∀ G, LightestFor lo fired u G → ¬ Agrees lo pred G := by
  obtain ⟨hg, u, hu, F, hF, _, hall⟩ := robust_refutable_gap (K := K) hD hB h hδ
  refine ⟨u, hu, fun G hG ha => ?_⟩
  have h1 := hall G hG.1 ha
  have h2 := hG.2 F hF
  have h3 : 0 < δ * (gap : K) := mul_pos hδ (by exact_mod_cast hg)
  linarith

/-- The gap bound for `u` itself when `a * u` lies in the box: the bound in the box divided by `a`. -/
theorem robust_correct_gap_scaled (hD : lo.wf = true) (h : robustVerdict lo hi fired pred c = .correct gap)
    {δ a : K} {u : ℕ → K} (hδ : 0 < δ) (ha : 0 < a) (hu : InBox lo hi δ fun j => a * u j) :
    0 < δ * gap / a ∧ ∃ F, Explains lo fired F ∧ Agrees lo pred F ∧
      ∀ G, Explains lo fired G → ¬ Agrees lo pred G → ucost u F + δ * gap / a ≤ ucost u G := by
  obtain ⟨hg, F, hF, hA, hall⟩ := robust_correct_gap (K := K) hD h
  have h3 : 0 < δ * (gap : K) := mul_pos hδ (by exact_mod_cast hg)
  refine ⟨div_pos h3 ha, F, hF, hA, fun G hG hne => ?_⟩
  have h1 := hall δ _ hδ hu G hG hne
  have e : ∀ G, ucost (fun j => a * u j) G = a * ucost u G := fun G => by simp only [ucost, mul_sum]
  rw [e, e] at h1
  refine le_of_mul_le_mul_left ?_ ha
  rw [mul_add, mul_div_cancel₀ _ ha.ne']
  exact h1

/-- **Refutable, for the intervals before rounding.** The integer box may stick out of the intervals `a j ≤ u ≤ b j` that it was
rounded from, by at most `e` units at each end. If the margin exceeds `e` units per mechanism, some model within the intervals
themselves makes the prediction wrong. -/
theorem robust_refutable_within (hD : lo.wf = true) (hB : isBox lo hi = true)
    (h : robustVerdict lo hi fired pred c = .refutable gap) {δ : K} (hδ : 0 < δ) {e : ℕ} {a b : ℕ → K}
    (hab : ∀ j < lo.cols.size, a j ≤ b j) (ha : ∀ j < lo.cols.size, a j ≤ δ * (lo.col j).w + δ * e)
    (hb : ∀ j < lo.cols.size, δ * (hi.col j).w ≤ b j + δ * e) (hgap : e * lo.cols.size < gap) :
    ∃ v : ℕ → K, (∀ j < lo.cols.size, a j ≤ v j ∧ v j ≤ b j) ∧ ∀ G, LightestFor lo fired v G → ¬ Agrees lo pred G := by
  classical
  obtain ⟨_, u, hu, F, hF, _, hall⟩ := robust_refutable_gap (K := K) hD hB h hδ
  have he : 0 ≤ δ * (e : K) := mul_nonneg hδ.le (Nat.cast_nonneg _)
  let v : ℕ → K := fun j => max (a j) (min (u j) (b j))
  have hv : ∀ j < lo.cols.size, |v j - u j| ≤ δ * e := fun j hj => by
    have h1 := hu j hj; have h2 := ha j hj; have h3 := hb j hj
    rw [abs_le]
    constructor
    · have : u j - δ * e ≤ min (u j) (b j) := le_min (by linarith) (by linarith [h1.2])
      have := this.trans (le_max_right (a j) _)
      simp only [v]; linarith
    · have : max (a j) (min (u j) (b j)) ≤ u j + δ * e :=
        max_le (by linarith [h1.1]) ((min_le_left _ _).trans (by linarith))
      simp only [v]; linarith
  refine ⟨v, fun j hj => ⟨le_max_left _ _, max_le (hab j hj) (min_le_right _ _)⟩, fun G hG hA => ?_⟩
  have h1 := hall G hG.1 hA
  have h2 := hG.2 F hF
  have key : ∀ S : Finset ℕ, (∀ j ∈ S, j < lo.cols.size) →
      ucost v S - ucost u S = ∑ j ∈ range lo.cols.size, if j ∈ S then v j - u j else 0 := fun S hS => by
    rw [← sum_filter, ucost, ucost, ← sum_sub_distrib]
    refine sum_congr ?_ fun _ _ => rfl
    ext j; simp only [mem_filter, mem_range]; exact ⟨fun h => ⟨hS j h, h⟩, fun h => h.2⟩
  have h3 : (ucost v F - ucost u F) - (ucost v G - ucost u G) ≤ lo.cols.size * (δ * e) := by
    rw [key F hF.1, key G hG.1.1, ← sum_sub_distrib]
    refine (sum_le_card_nsmul _ _ (δ * (e : K)) fun j hj => ?_).trans (by simp)
    have := abs_le.mp (hv j (mem_range.mp hj))
    split <;> split <;> linarith [this.1, this.2]
  have h4 : δ * ((e * lo.cols.size : ℕ) : K) < δ * gap := mul_lt_mul_of_pos_left (by exact_mod_cast hgap) hδ
  push_cast at h4
  linarith [mul_comm (lo.cols.size : K) (δ * e), mul_assoc δ (e : K) (lo.cols.size : K)]

/-! ## Rounding and the single model are special cases -/

/-- `u` exceeds the stored weights of `D`, in units of `δ`, by at most `e` units. -/
def Rounded (D : SDem) (δ : K) (e : ℕ) (u : ℕ → K) : Prop :=
  ∀ j < D.cols.size, δ * (D.col j).w ≤ u j ∧ u j ≤ δ * (D.col j).w + δ * e

/-- Upper model for weights that were rounded down by at most `e` units. -/
def widen (D : SDem) (e : ℕ) : SDem := { D with cols := D.cols.map fun c => { c with w := c.w + e } }

/-- The unrounded weights of one model form a box, so the robust theorems contain the transfer to unrounded weights. -/
theorem rounded_iff_box {D : SDem} {δ : K} {e : ℕ} {u : ℕ → K} : Rounded D δ e u ↔ InBox D (widen D e) δ u := by
  refine forall₂_congr fun j hj => ?_
  have : ((widen D e).col j).w = (D.col j).w + e := by simp [widen, SDem.col, Array.getD, hj]
  rw [this]; push_cast; rw [mul_add]

theorem corner_self (D : SDem) (W : List ℕ) : corner D D W = D := by
  have h : ∀ j, (D.cols.modify j fun c => { c with w := (D.col j).w }) = D.cols := by
    intro j
    refine Array.ext (by simp) fun i h1 h2 => ?_
    rw [Array.getElem_modify]
    split
    · rename_i hij; subst hij; simp [SDem.col, Array.getD, h2]
    · rfl
  unfold corner
  have : W.foldl (fun a j => a.modify j fun c => { c with w := (D.col j).w }) D.cols = D.cols := by
    induction W with
    | nil => rfl
    | cons j W ih => rw [List.foldl_cons, h, ih]
  rw [this]

/-- With equal lower and upper weights, `correct` is the ordinary verdict, and its margin is the ordinary bound on the gap. -/
theorem robust_single_correct {D : SDem} {g : ℕ} {W : List ℕ} (hc : c.counter = none) (hW : c.witness = some W) :
    robustVerdict D D fired pred c = .correct g ↔ (verdict D fired pred c).correctGap = some g := by
  unfold robustVerdict robustVerdictWith verdict
  simp only [hc, hW, corner_self]
  split
  · rename_i h; simp [h]
  · rename_i h; rw [h]; split <;> simp

/-- With equal lower and upper weights, `wrong` is the ordinary verdict. -/
theorem robust_single_wrong {D : SDem} {g : ℕ} {W : List ℕ} (hW : c.counter = some W) :
    robustVerdict D D fired pred c = .wrong g ↔ (verdict D fired pred c).wrongGap = some g := by
  unfold robustVerdict robustVerdictWith verdict
  simp only [hW, corner_self]
  split
  · rename_i h; simp [h]
  · rename_i h; rw [h]; simp only; split <;> simp

end QecCert.Plain
