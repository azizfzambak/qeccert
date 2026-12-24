import QecCert.Branch
import QecCert.HybridExec
import QecCert.LowerBound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Trees with rerouting leaves: soundness

`hybrid_iff` is the statement to read: as `branch_iff`, for trees that may also have rerouting leaves. The heart is `reroute_sound`, which needs
no walks. It grows a part `P` of the outside fault `F` from the bad boundary, one mechanism at a time, until it meets a vertex `x` where
rerouting pays. With `Q` the known path from `x`, the fault `F ∆ P ∆ Q` is in the predicted class.
-/

namespace QecCert.Plain
open Finset

/-- Parity with which `X` touches the vertex `v`. -/
def par (D : SDem) (X : Finset ℕ) (v : ℕ) : ZMod 2 := ∑ j ∈ X, if v ∈ ends D j then 1 else 0

/-- Indicator in `ZMod 2`. -/
def ind (v x : ℕ) : ZMod 2 := if v = x then 1 else 0

theorem two_mul_zmod (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

theorem par_symmDiff (D : SDem) (X Y : Finset ℕ) (v : ℕ) : par D (symmDiff X Y) v = par D X v + par D Y v := by
  classical
  unfold par
  generalize (fun j => if v ∈ ends D j then (1 : ZMod 2) else 0) = f
  have h1 : ∑ j ∈ symmDiff X Y, f j = ∑ j ∈ X \ Y, f j + ∑ j ∈ Y \ X, f j := by
    rw [symmDiff_def]; rw [sum_union (disjoint_sdiff_sdiff)]
  have h2 : ∑ j ∈ X, f j = ∑ j ∈ X \ Y, f j + ∑ j ∈ X ∩ Y, f j := by rw [← sum_union (disjoint_sdiff_inter X Y), sdiff_union_inter]
  have h3 : ∑ j ∈ Y, f j = ∑ j ∈ Y \ X, f j + ∑ j ∈ X ∩ Y, f j := by
    rw [inter_comm, ← sum_union (disjoint_sdiff_inter Y X), sdiff_union_inter]
  rw [h1, h2, h3]
  linear_combination -two_mul_zmod (∑ j ∈ X ∩ Y, f j)

/-- What the shape test of the checker gives. -/
def Graph (D : SDem) : Prop := D.wf = true ∧ D.k = 1 ∧ ∀ j < D.cols.size, (D.col j).rows.length ≤ 2

theorem Graph.rows {D : SDem} (hG : Graph D) {j : ℕ} (hj : j < D.cols.size) : (D.col j).rows.Nodup ∧ ∀ r ∈ (D.col j).rows, r ≤ D.m := by
  have h := hG.1
  simp only [SDem.wf, Bool.and_eq_true, Array.all_eq_true] at h
  have h' := sortedBelow_spec _ _ (h.2 j hj)
  have e : D.cols[j] = D.col j := by simp [SDem.col, hj]
  rw [e] at h'
  refine ⟨h'.2.imp fun h => Nat.ne_of_lt h, fun r hr => ?_⟩
  have := h'.1 r hr
  have := hG.2.1
  omega

/-- A mechanism touches nothing or has two different ends. -/
theorem Graph.ends_cases {D : SDem} (hG : Graph D) {j : ℕ} (hj : j < D.cols.size) :
    ends D j = [] ∨ ∃ a b, ends D j = [a, b] ∧ a ≠ b ∧ a ≤ D.m + 1 ∧ b ≤ D.m + 1 := by
  obtain ⟨hn, hr⟩ := hG.rows hj
  unfold ends
  generalize (D.col j).rows = l at hn hr
  match l with
  | [] => exact .inl rfl
  | [a] => exact .inr ⟨a, D.m + 1, rfl, by have := hr a (by simp); omega, by have := hr a (by simp); omega, le_rfl⟩
  | [a, b] =>
    exact .inr ⟨a, b, rfl, by simpa using hn, by have := hr a (by simp); omega, by have := hr b (by simp); omega⟩
  | _ :: _ :: _ :: _ => exact .inl rfl

theorem Graph.mem_ends {D : SDem} (hG : Graph D) {j r : ℕ} (hj : j < D.cols.size) (hr : r ≤ D.m) : r ∈ ends D j ↔ r ∈ (D.col j).rows := by
  have h2 := hG.2.2 j hj
  unfold ends
  generalize (D.col j).rows = l at h2
  match l with
  | [] => simp
  | [a] => simp; omega
  | [a, b] => rfl
  | _ :: _ :: _ :: _ => simp at h2

theorem Graph.par_eq {D : SDem} (hG : Graph D) {F : Finset ℕ} (hF : ∀ j ∈ F, j < D.cols.size) {r : ℕ} (hr : r ≤ D.m) :
    par D F r = (touching D F r : ZMod 2) := by
  unfold par touching
  rw [card_filter]; push_cast
  exact sum_congr rfl fun j hj => by simp only [hG.mem_ends (hF j hj) hr]

theorem odd_iff_zmod (n : ℕ) : Odd n ↔ (n : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).symm

theorem zmod_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- The parity of one mechanism with ends `a` and `b`. -/
theorem par_single {D : SDem} {j a b : ℕ} (h : ends D j = [a, b]) (hab : a ≠ b) (v : ℕ) : par D {j} v = ind v a + ind v b := by
  simp only [par, sum_singleton, h, List.mem_cons, List.not_mem_nil, or_false, ind]
  by_cases h1 : v = a
  · subst h1; simp [hab]
  · by_cases h2 : v = b
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- The parities of all vertices add up to zero. -/
theorem Graph.handshake {D : SDem} (hG : Graph D) {F : Finset ℕ} (hF : ∀ j ∈ F, j < D.cols.size) : ∑ v ∈ range (D.m + 2), par D F v = 0 := by
  unfold par
  rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  rcases hG.ends_cases (hF j hj) with h | ⟨a, b, h, hab, ha, hb⟩
  · simp [h]
  · have := fun v => par_single h hab v
    simp only [par, sum_singleton] at this
    simp only [this, sum_add_distrib, ind, sum_ite_eq', mem_range]
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact two_mul_zmod 1

/-! ## The known paths -/

/-- `Q` leads from `x` to `good` at a price of at most `d`. -/
def Way (lo hi : SDem) (A : List ℕ) (good x d : ℕ) (Q : Finset ℕ) : Prop :=
  (∀ j ∈ Q, j < lo.cols.size) ∧ (∀ v, par lo Q v = ind v good + ind v x) ∧ ∑ j ∈ Q, pathCost lo hi A j ≤ d

theorem upper_way {lo hi : SDem} (hG : Graph lo) (A : List ℕ) (good : ℕ) (tree : List (ℕ × ℕ)) :
    ∀ x d, (upper lo hi A good tree).getD x none = some d → ∃ Q, Way lo hi A good x d Q := by
  classical
  have step : ∀ (tree : List (ℕ × ℕ)) (up : Array (Option ℕ)), (∀ x d, up.getD x none = some d → ∃ Q, Way lo hi A good x d Q) →
      ∀ x d, (tree.foldl (reach lo hi A) up).getD x none = some d → ∃ Q, Way lo hi A good x d Q := by
    intro tree
    induction tree with
    | nil => exact fun up h => h
    | cons e tree ih =>
      intro up h
      refine ih _ fun x d hx => ?_
      obtain ⟨v, j⟩ := e
      unfold reach at hx
      split at hx
      swap
      · exact h x d hx
      rename_i a b hab
      dsimp only at hx hab
      split at hx
      swap
      · exact h x d hx
      rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
      split at hx
      swap
      · exact h x d hx
      rename_i d' hd'
      by_cases hxv : x = v
      swap
      · exact h x d (by simpa [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, Ne.symm hxv] using hx)
      subst hxv
      have hd : d = d' + pathCost lo hi A j := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at hx
        simp only [ite_true] at hx
        split at hx <;> simp at hx
        exact hx.symm
      obtain ⟨Q, h1, h2, h3⟩ := h _ _ hd'
      rcases hG.ends_cases hc.2 with h0 | ⟨a', b', h0, hne, _, _⟩
      · rw [hab] at h0; cases h0
      rw [hab] at h0
      obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using h0
      refine ⟨symmDiff Q {j}, fun i hi => ?_, fun w => ?_, ?_⟩
      · rcases mem_symmDiff.mp hi with h | h
        · exact h1 i h.1
        · rw [mem_singleton.mp h.1]; exact hc.2
      · rw [par_symmDiff, h2, par_single hab hne]
        rcases hc.1 with e | e
        · subst e; simp only [ite_true]; linear_combination two_mul_zmod (ind w b)
        · subst e; rw [ite_eq_right hne]; linear_combination two_mul_zmod (ind w a)
      · calc ∑ i ∈ symmDiff Q {j}, pathCost lo hi A i ≤ ∑ i ∈ Q ∪ {j}, pathCost lo hi A i :=
              sum_le_sum_of_subset fun i hi => by
                rcases mem_symmDiff.mp hi with h | h
                · exact mem_union_left _ h.1
                · exact mem_union_right _ h.1
          _ ≤ ∑ i ∈ Q, pathCost lo hi A i + ∑ i ∈ {j}, pathCost lo hi A i := by
              rw [← sum_union_inter]; exact Nat.le_add_right _ _
          _ ≤ d := by rw [sum_singleton, hd]; omega
  refine step tree _ fun x d hx => ⟨∅, by simp, fun v => ?_, by simp⟩
  have : x = good := by
    by_contra hne
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at hx
    simp only [Ne.symm hne, ite_false, Array.getElem?_replicate] at hx
    split at hx <;> simp at hx
  subst this
  simp only [par, sum_empty]
  exact (two_mul_zmod _).symm

/-! ## Rerouting -/

/-- The price: what `F` spent on `P` is saved, `Q` is paid. -/
theorem reroute_value {lo hi : SDem} {A : List ℕ} {F P Q : Finset ℕ} (hle : ∀ j < lo.cols.size, (lo.col j).w ≤ (hi.col j).w)
    (hP : P ⊆ F) (hQ : ∀ j ∈ Q, j < lo.cols.size) (hA : ∀ j ∈ A, j ∈ F) :
    ((∑ j ∈ P, (lo.col j).w : ℕ) : ℤ) - (∑ j ∈ Q, pathCost lo hi A j : ℕ) ≤ cornerVal lo hi F (symmDiff F (symmDiff P Q)) := by
  classical
  have e1 : F.filter (· ∉ symmDiff F (symmDiff P Q)) = (P \ Q) ∪ ((Q ∩ F) \ P) := by
    ext j; simp only [mem_filter, mem_symmDiff, mem_union, mem_sdiff, mem_inter]
    have := @hP j; tauto
  have e2 : (symmDiff F (symmDiff P Q)).filter (· ∉ F) = Q \ F := by
    ext j; simp only [mem_filter, mem_symmDiff, mem_sdiff]
    have := @hP j; tauto
  have d1 : Disjoint (P \ Q) ((Q ∩ F) \ P) := disjoint_left.mpr fun j h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
  have e3 : ∑ j ∈ P, (lo.col j).w = ∑ j ∈ P \ Q, (lo.col j).w + ∑ j ∈ P ∩ Q, (lo.col j).w := by
    rw [← sum_union (disjoint_sdiff_inter P Q), sdiff_union_inter]
  have h1 : ∑ j ∈ P ∩ Q, (lo.col j).w + ∑ j ∈ Q \ F, (hi.col j).w ≤ ∑ j ∈ Q, pathCost lo hi A j := by
    calc _ ≤ ∑ j ∈ P ∩ Q, pathCost lo hi A j + ∑ j ∈ Q \ F, pathCost lo hi A j := by
          refine Nat.add_le_add (sum_le_sum fun j hj => ?_) (sum_le_sum fun j hj => ?_)
          · unfold pathCost; split
            · exact le_rfl
            · exact hle j (hQ j (mem_inter.mp hj).2)
          · have : A.contains j = false := by
              rw [← Bool.not_eq_true, List.contains_iff_mem]; exact fun h => (mem_sdiff.mp hj).2 (hA j h)
            simp only [pathCost, this, Bool.false_eq_true, ite_false, le_refl]
      _ = ∑ j ∈ (P ∩ Q) ∪ (Q \ F), pathCost lo hi A j := by
          rw [sum_union (disjoint_left.mpr fun j h1 h2 => (mem_sdiff.mp h2).2 (hP (mem_inter.mp h1).1))]
      _ ≤ _ := sum_le_sum_of_subset fun j hj => by
          rcases mem_union.mp hj with h | h
          · exact (mem_inter.mp h).2
          · exact (mem_sdiff.mp h).1
  unfold cornerVal
  rw [e1, e2, sum_union d1, e3]
  have h2 : (0 : ℤ) ≤ ∑ j ∈ (Q ∩ F) \ P, ((lo.col j).w : ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
  have h1' : (∑ j ∈ P ∩ Q, ((lo.col j).w : ℤ)) + ∑ j ∈ Q \ F, ((hi.col j).w : ℤ) ≤ ∑ j ∈ Q, (pathCost lo hi A j : ℤ) := by exact_mod_cast h1
  push_cast
  linarith

private theorem box_le' {lo hi : SDem} (hB : isBox lo hi = true) : ∀ j < lo.cols.size, (lo.col j).w ≤ (hi.col j).w := by
  simp only [isBox, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hB
  exact fun j hj => (hB.2 j hj).2

theorem crossed_spec {up : Array (Option ℕ)} {pot : Array ℕ} {gap x : ℕ} (h : crossed up pot gap x = true) :
    ∃ d, up.getD x none = some d ∧ d + gap ≤ pot.getD x 0 := by
  unfold crossed at h
  split at h
  · rename_i d hd; exact ⟨d, hd, of_decide_eq_true h⟩
  · cases h

/-- **Soundness of rerouting**, for any number of fired detectors. -/
theorem reroute_sound {lo hi : SDem} (hD : lo.wf = true) (hB : isBox lo hi = true) {fired pred : List ℕ} {gap : ℕ} {c : Reroute} {A R : List ℕ}
    (h : checkReroute lo hi fired pred gap c A R = true) : Settled lo hi fired pred gap A R := by
  classical
  intro F hF hne hAF hRF
  unfold checkReroute at h
  extract_lets flip bad good up pot at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hk, hlen⟩, hfs⟩, hodd⟩, hbad⟩, hgood⟩, hfired⟩, hedge⟩ := h
  have hG : Graph lo := ⟨hD, hk, fun j hj => by have := hlen j hj; simpa [SDem.col, hj] using this⟩
  have hfs' := sortedBelow_spec _ _ hfs
  -- the parities of `F`
  have detF : ∀ v < lo.m, par lo F v = if v ∈ fired then 1 else 0 := fun v hv => by
    rw [hG.par_eq hF.1 hv.le]
    have := hF.2 v hv
    rw [odd_iff_zmod] at this
    split
    · rename_i h; exact this.mp h
    · rename_i h; exact (zmod_cases _).resolve_right fun h' => h (this.mpr h')
  have obsF : par lo F lo.m = if flip then 0 else 1 := by
    rw [hG.par_eq hF.1 le_rfl]
    have h0 : ¬ (0 ∈ pred ↔ Odd (touching lo F lo.m)) := fun h => hne fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using h
    rw [odd_iff_zmod] at h0
    have hfl : flip = true ↔ 0 ∈ pred := List.contains_iff_mem
    by_cases h1 : flip = true
    · rw [ite_eq_left h1]
      exact (zmod_cases _).resolve_right fun h' => h0 ⟨fun _ => h', fun _ => hfl.mp h1⟩
    · rw [ite_eq_right h1]
      exact (zmod_cases _).resolve_left fun h' => h0 ⟨fun h2 => absurd (hfl.mpr h2) h1, fun h2 => by rw [h'] at h2; exact absurd h2 (by decide)⟩
  have badF : par lo F bad = 1 := by
    by_cases h1 : flip = true
    · have e : bad = lo.m + 1 := by simp [bad, h1]
      have hs := hG.handshake hF.1
      rw [sum_range_succ, sum_range_succ, obsF, ite_eq_left h1, sum_congr rfl fun v hv => detF v (mem_range.mp hv)] at hs
      have hc : ∑ v ∈ range lo.m, (if v ∈ fired then (1 : ZMod 2) else 0) = (fired.length : ZMod 2) := by
        rw [← List.toFinset_card_of_nodup (hfs'.2.imp fun h => Nat.ne_of_lt h), sum_boole]
        congr 2
        ext v; simp only [mem_filter, mem_range, List.mem_toFinset]
        exact ⟨fun h => h.2, fun h => ⟨hfs'.1 v h, h⟩⟩
      have hl : (fired.length : ZMod 2) = 1 := by
        rw [← odd_iff_zmod, Nat.odd_iff]; simpa [h1] using hodd
      rw [hc, hl] at hs
      rw [e]
      rcases zmod_cases (par lo F (lo.m + 1)) with h' | h'
      · rw [h'] at hs; exact absurd hs (by decide)
      · exact h'
    · have e : bad = lo.m := by simp [bad, h1]
      rw [e, obsF, ite_eq_right h1]
  have bg : (bad = lo.m ∧ good = lo.m + 1) ∨ (bad = lo.m + 1 ∧ good = lo.m) := by
    by_cases h1 : flip = true
    · right; simp [bad, good, h1]
    · left; simp [bad, good, h1]
  -- grow a part of `F` until rerouting pays
  have grow : ∀ n, ∀ (P : Finset ℕ) (x : ℕ), #(F \ P) = n → P ⊆ F → x ≤ lo.m + 1 → (∀ v, par lo P v = ind v bad + ind v x) →
      pot.getD x 0 ≤ ∑ j ∈ P, (lo.col j).w →
      ∃ P x, P ⊆ F ∧ (∀ v, par lo P v = ind v bad + ind v x) ∧ pot.getD x 0 ≤ ∑ j ∈ P, (lo.col j).w ∧ crossed up pot gap x = true := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P x hn hP hx hpar hpot
      by_cases hc : crossed up pot gap x = true
      · exact ⟨P, x, hP, hpar, hpot, hc⟩
      have hxg : x ≠ good := fun h => hc (h ▸ hgood)
      have hxf : x ∉ fired := fun h => hc (hfired x h)
      -- some mechanism of `F` at `x` is still unused
      have h1 : par lo (F \ P) x = 1 := by
        have e : F \ P = symmDiff F P := by
          ext j; simp only [mem_sdiff, mem_symmDiff]; have := @hP j; tauto
        rw [e, par_symmDiff, hpar]
        by_cases hb : x = bad
        · subst hb; rw [badF, two_mul_zmod]; simp
        · have hx' : x < lo.m := by omega
          rw [detF x hx', ite_eq_right hxf]; simp [ind, hb]
      obtain ⟨j, hj, hxj⟩ : ∃ j ∈ F \ P, x ∈ ends lo j := by
        by_contra hno
        push Not at hno
        have : par lo (F \ P) x = 0 := sum_eq_zero fun j hj => by simp [hno j hj]
        rw [this] at h1; exact absurd h1 (by decide)
      obtain ⟨hjF, hjP⟩ := mem_sdiff.mp hj
      have hjs := hF.1 j hjF
      rcases hG.ends_cases hjs with h0 | ⟨a, b, hab, hne', ha, hb⟩
      · rw [h0] at hxj; cases hxj
      have he := (Bool.or_eq_true _ _).mp (hedge j hjs)
      have he := he.resolve_left fun h => hRF j (List.contains_iff_mem.mp h) hjF
      rw [hab] at he hxj
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at he
      have key : ∀ y, y ≤ lo.m + 1 → (∀ v, par lo {j} v = ind v x + ind v y) → pot.getD y 0 ≤ pot.getD x 0 + (lo.col j).w →
          ∃ P x, P ⊆ F ∧ (∀ v, par lo P v = ind v bad + ind v x) ∧ pot.getD x 0 ≤ ∑ j ∈ P, (lo.col j).w ∧ crossed up pot gap x = true := by
        intro y hy hpy hle
        have hlt : #(F \ insert j P) < n := by
          rw [← hn]
          exact card_lt_card ⟨sdiff_subset_sdiff subset_rfl (subset_insert j P), fun h => (mem_sdiff.mp (h hj)).2 (mem_insert_self j P)⟩
        refine ih _ hlt (insert j P) y rfl (insert_subset hjF hP) hy (fun v => ?_) ?_
        · have : par lo (insert j P) v = par lo {j} v + par lo P v := by
            unfold par; rw [sum_insert hjP, sum_singleton]
          rw [this, hpy, hpar]; linear_combination two_mul_zmod (ind v x)
        · rw [sum_insert hjP]; omega
      rcases List.mem_cons.mp hxj with rfl | hxj
      · exact key b hb (fun v => par_single hab hne' v) (he.1.resolve_left hc)
      · obtain rfl := List.mem_singleton.mp hxj
        exact key a ha (fun v => by rw [par_single hab hne' v, add_comm]) (he.2.resolve_left hc)
  obtain ⟨P, x, hP, hpar, hpot, hc⟩ := grow _ ∅ bad rfl (empty_subset _) (by omega) (fun v => by simp [par, two_mul_zmod]) (by simp [hbad])
  obtain ⟨d, hd, hle⟩ := crossed_spec hc
  obtain ⟨Q, hQ, hQp, hQc⟩ := upper_way hG A good c.tree x d hd
  set W := symmDiff F (symmDiff P Q) with hWd
  have hWb : ∀ j ∈ W, j < lo.cols.size := fun j hj => by
    rcases mem_symmDiff.mp hj with h | h
    · exact hF.1 j h.1
    · rcases mem_symmDiff.mp h.1 with h | h
      · exact hF.1 j (hP h.1)
      · exact hQ j h.1
  have hWp : ∀ v, par lo W v = par lo F v + (ind v bad + ind v good) := fun v => by
    rw [hWd, par_symmDiff, par_symmDiff, hpar, hQp]; linear_combination two_mul_zmod (ind v x)
  refine ⟨W, ⟨hWb, fun v hv => ?_⟩, fun i hi => ?_, ?_⟩
  · rw [odd_iff_zmod, ← hG.par_eq hWb hv.le, hWp, detF v hv]
    have h1 : ind v bad = 0 := by simp only [ind]; rw [ite_eq_right]; omega
    have h2 : ind v good = 0 := by simp only [ind]; rw [ite_eq_right]; omega
    rw [h1, h2]; split <;> simp_all
  · obtain rfl : i = 0 := by omega
    rw [Nat.add_zero, odd_iff_zmod, ← hG.par_eq hWb le_rfl, hWp, obsF]
    have h1 : ind lo.m bad + ind lo.m good = 1 := by
      rcases bg with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [ind, e1, e2]
    rw [h1]
    have hfl : flip = true ↔ 0 ∈ pred := List.contains_iff_mem
    rw [← hfl]
    by_cases h2 : flip = true
    · simp [h2]
    · rw [ite_eq_right h2]; exact ⟨fun h => absurd h h2, fun h => absurd h (by decide)⟩
  · have := reroute_value (box_le' hB) hP hQ hAF
    rw [← hWd] at this
    omega

/-! ## Trees -/

theorem checkHybrid_sound {lo hi : SDem} (hD : lo.wf = true) (hB : isBox lo hi = true) {fired pred : List ℕ} {big gap : ℕ} (t : HTree) :
    ∀ A R : List ℕ, A.Nodup → checkHybrid lo hi lo.adj fired pred big gap t A R = true → Settled lo hi fired pred gap A R := by
  induction t with
  | tree t => exact fun A R hA h G hG hne hAG hRG =>
      let ⟨W, _, h1, h2, h3⟩ := checkBranch_sound hD t A R hA h G hG hne hAG hRG
      ⟨W.toFinset, h1, h2, h3⟩
  | reroute c => exact fun A R _ h => reroute_sound hD hB h
  | split j t t' ih ih' =>
    intro A R hA h G hG hne hAG hRG
    simp only [checkHybrid, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨_, hjA⟩, _⟩, h1⟩, h2⟩ := h
    by_cases hj : j ∈ G
    · exact ih _ _ (List.nodup_cons.mpr ⟨hjA, hA⟩) h1 G hG hne (by simpa using ⟨hj, hAG⟩) hRG
    · exact ih' _ _ hA h2 G hG hne hAG (by simpa using ⟨hj, hRG⟩)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Trees with rerouting leaves are sound and complete** for boxes, in the same sense as `branch_iff`. -/
theorem hybrid_iff {lo hi : SDem} (hD : lo.wf = true) (hB : isBox lo hi = true) {fired pred : List ℕ} {gap : ℕ} (hg : 0 < gap)
    {δ : K} (hδ : 0 < δ) :
    (∃ t, hybridVerdict lo hi fired pred gap t = true) ↔ ∀ u, InBox lo hi δ u → MarginAtLeast lo fired pred u (δ * gap) := by
  constructor
  · rintro ⟨t, h⟩
    rw [box_margin_exact hB hδ (gap : K)]
    intro F hF hne
    simp only [hybridVerdict, hybridVerdictWith, Bool.and_eq_true] at h
    obtain ⟨W, h1, h2, h3⟩ := checkHybrid_sound hD hB t [] [] List.nodup_nil h.2.2 F hF hne (by simp) (by simp)
    exact ⟨W, h1, h2, by exact_mod_cast (Int.cast_le (R := K)).mpr h3⟩
  · intro h
    obtain ⟨t, ht⟩ := (branch_iff hD hB hg hδ).mpr h
    refine ⟨.tree t, ?_⟩
    simpa [hybridVerdict, hybridVerdictWith, checkHybrid, branchVerdict, branchVerdictWith] using ht

/-- **Soundness**, in the form used in practice. -/
theorem hybrid_holdsOn {lo hi : SDem} {fired pred : List ℕ} {gap : ℕ} {t : HTree}
    (h : hybridVerdict lo hi fired pred gap t = true) {δ : K} (hδ : 0 < δ) : HoldsOn lo fired pred (boxSet lo hi δ) := by
  have h' := h
  simp only [hybridVerdict, hybridVerdictWith, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨hD, hB⟩, hg, _⟩ := h'
  exact fun u hu => ⟨δ * gap, mul_pos hδ (by exact_mod_cast hg), (hybrid_iff hD hB hg hδ).mp ⟨t, h⟩ u hu⟩

end QecCert.Plain
