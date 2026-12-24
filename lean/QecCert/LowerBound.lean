import QecCert.Branch

/-!
# Boxes that need exponentially many witnesses

A chain of `k` pairs of parallel mechanisms leads from the only fired detector to the two boundaries. Every weight of the chain lies
between 0 and 10. A lightest fault picks the cheaper mechanism of every pair, so for each of the `2 ^ k` choices some outside fault can
only be beaten by the inside fault with the same choice. Every branch certificate therefore has at least `2 ^ k` leaves
(`branch_exponential`), although the decision itself is easy.
-/

namespace QecCert.LowerBound
open QecCert.Plain Finset

/-- Detectors `0 … k`; mechanisms `2 i` and `2 i + 1` join the detectors `i` and `i + 1` for `i < k`. The last two, `2 k` and `2 k + 1`, lead
from detector `k` to the boundary; only the last one flips the observable, which is row `k + 1`. -/
def chain (k w : ℕ) : SDem :=
  { m := k + 1, k := 1, cols := (Array.range (2 * k + 2)).map fun j =>
      if j < 2 * k then ⟨[j / 2, j / 2 + 1], w⟩ else if j = 2 * k then ⟨[k], 1⟩ else ⟨[k, k + 1], 5⟩ }

theorem size (k w : ℕ) : (chain k w).cols.size = 2 * k + 2 := by simp [chain]

theorem col (k w : ℕ) {j : ℕ} (hj : j < 2 * k + 2) : (chain k w).col j =
    if j < 2 * k then ⟨[j / 2, j / 2 + 1], w⟩ else if j = 2 * k then ⟨[k], 1⟩ else ⟨[k, k + 1], 5⟩ := by
  simp [chain, SDem.col, Array.getD, hj]

theorem wf (k w : ℕ) : (chain k w).wf = true := by
  simp only [SDem.wf, Bool.and_eq_true, Array.all_eq_true]
  refine ⟨by simp [chain], fun j hj => ?_⟩
  have hj' : j < 2 * k + 2 := by rwa [size] at hj
  have h1 : (chain k w).cols[j] = (chain k w).col j := by simp [SDem.col, hj]
  have hm : (chain k w).m + (chain k w).k = k + 2 := rfl
  rw [h1, col k w hj', hm]
  split
  · simp [sortedBelow]; omega
  · split <;> simp [sortedBelow]

theorem box (k : ℕ) : isBox (chain k 0) (chain k 10) = true := by
  simp only [isBox, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, size]
  refine ⟨⟨⟨rfl, rfl⟩, trivial⟩, fun j hj => ?_⟩
  rw [col k 0 hj, col k 10 hj]
  split
  · simp
  · split <;> simp

/-- How many of the two mechanisms of pair `i` are in `F`. -/
def pair (F : Finset ℕ) (i : ℕ) : ℕ := (if 2 * i ∈ F then 1 else 0) + if 2 * i + 1 ∈ F then 1 else 0

theorem card_pair (F : Finset ℕ) (i : ℕ) : #{j ∈ F | j / 2 = i} = pair F i := by
  have : {j ∈ F | j / 2 = i} = {j ∈ ({2 * i, 2 * i + 1} : Finset ℕ) | j ∈ F} := by
    ext j; simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨by omega, h⟩
    · rintro ⟨h, h'⟩; exact ⟨h', by omega⟩
  rw [this, card_filter, sum_pair (by omega)]
  rfl

theorem touching_det {k w : ℕ} {F : Finset ℕ} (hF : ∀ j ∈ F, j < 2 * k + 2) {r : ℕ} (hr : r ≤ k) :
    touching (chain k w) F r = (if r = 0 then 0 else pair F (r - 1)) + pair F r := by
  unfold touching
  have h1 : {j ∈ F | r ∈ ((chain k w).col j).rows} = {j ∈ F | j / 2 + 1 = r} ∪ {j ∈ F | j / 2 = r} := by
    ext j; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨h, h'⟩
      rw [col k w (hF j h)] at h'
      split at h'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'; rcases h' with h' | h' <;> [right; left] <;> exact ⟨h, h'.symm⟩
      · split at h' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h' <;> exact .inr ⟨h, by have := hF j h; omega⟩
    · intro h
      have hj : j ∈ F := h.elim (·.1) (·.1)
      have hj' : j / 2 + 1 = r ∨ j / 2 = r := h.imp (·.2) (·.2)
      refine ⟨hj, ?_⟩
      have := hF j hj
      rw [col k w this]
      split
      · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      · split <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega
  rw [h1, card_union_of_disjoint (disjoint_filter.mpr fun j _ h h' => by omega), card_pair]
  congr 1
  split
  · rename_i h; subst h; simp
  · rw [← card_pair]; congr 1; exact filter_congr fun j _ => by omega

theorem touching_obs {k w : ℕ} {F : Finset ℕ} (hF : ∀ j ∈ F, j < 2 * k + 2) :
    touching (chain k w) F (k + 1) = if 2 * k + 1 ∈ F then 1 else 0 := by
  unfold touching
  have : {j ∈ F | k + 1 ∈ ((chain k w).col j).rows} = {j ∈ F | j = 2 * k + 1} := by
    refine filter_congr fun j hj => ?_
    have := hF j hj
    rw [col k w this]
    split
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · split
      · rename_i h; subst h; simp
      · have h : j = 2 * k + 1 := by omega
        simp [h]
  rw [this, filter_eq']
  split <;> simp

/-- An explanation uses exactly one mechanism of every pair, the last one included. -/
theorem explains_iff {k w : ℕ} {F : Finset ℕ} : Explains (chain k w) [0] F ↔ (∀ j ∈ F, j < 2 * k + 2) ∧ ∀ i ≤ k, pair F i = 1 := by
  have le2 : ∀ i, pair F i ≤ 2 := fun i => by unfold pair; split <;> split <;> omega
  unfold Explains
  rw [size]
  refine and_congr_right fun hF => ?_
  have hm : (chain k w).m = k + 1 := rfl
  rw [hm]
  constructor
  · intro h i
    induction i with
    | zero =>
      intro _
      have := (h 0 (by omega)).mp (by simp)
      rw [touching_det hF (by omega)] at this
      simp only [ite_true, zero_add, Nat.odd_iff] at this
      have := le2 0; omega
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := h (i + 1) (by omega)
      rw [touching_det hF hi] at h2
      simp only [List.mem_singleton, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, false_iff, Nat.odd_iff, h1] at h2
      have := le2 (i + 1); omega
  · intro h d hd
    rw [touching_det hF (by omega), h d (by omega), Nat.odd_iff]
    by_cases h0 : d = 0
    · simp [h0]
    · simp [h0, h (d - 1) (by omega)]

theorem agrees_iff {k w : ℕ} {F : Finset ℕ} (hF : ∀ j ∈ F, j < 2 * k + 2) : Agrees (chain k w) [] F ↔ 2 * k + 1 ∉ F := by
  have hk : (chain k w).k = 1 := rfl
  have hm : (chain k w).m = k + 1 := rfl
  unfold Agrees
  rw [hk, hm]
  constructor
  · intro h; have := h 0 (by omega)
    rw [Nat.add_zero, touching_obs hF] at this
    intro hmem; simp [hmem] at this
  · intro h i hi
    obtain rfl : i = 0 := by omega
    rw [Nat.add_zero, touching_obs hF]; simp [h]

/-- The outside fault that takes the second mechanism exactly in the pairs of `s`. -/
def rival (k : ℕ) (s : Finset ℕ) : Finset ℕ := (range k).image (fun i => 2 * i + if i ∈ s then 1 else 0) ∪ {2 * k + 1}

theorem mem_rival {k : ℕ} {s : Finset ℕ} {j : ℕ} : j ∈ rival k s ↔ (j / 2 < k ∧ (j % 2 = 1 ↔ j / 2 ∈ s)) ∨ j = 2 * k + 1 := by
  simp only [rival, mem_union, mem_image, mem_range, mem_singleton]
  refine or_congr_left ⟨?_, ?_⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i ∈ s
    · simp only [h, ite_true]; rw [show (2 * i + 1) / 2 = i by omega]; simp [hi, h]
    · simp only [h, ite_false]; rw [show (2 * i + 0) / 2 = i by omega]; simp [hi, h]
  · rintro ⟨hi, h⟩
    refine ⟨j / 2, hi, ?_⟩
    by_cases h' : j / 2 ∈ s
    · rw [ite_eq_left h']; have := h.mpr h'; omega
    · rw [ite_eq_right h']; have : ¬ j % 2 = 1 := fun h'' => h' (h.mp h''); omega

theorem rival_explains (k w : ℕ) (s : Finset ℕ) : Explains (chain k w) [0] (rival k s) := by
  refine explains_iff.mpr ⟨fun j hj => ?_, fun i hi => ?_⟩
  · rcases mem_rival.mp hj with h | h <;> omega
  · unfold pair
    simp only [mem_rival, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega, show 2 * i % 2 = 0 by omega,
      show (2 * i + 1) % 2 = 1 by omega]
    rcases Nat.eq_or_lt_of_le hi with rfl | h
    · simp
    · by_cases h' : i ∈ s
      · simp [h, h']; omega
      · simp [h, h']; omega

theorem rival_outside (k w : ℕ) (s : Finset ℕ) : ¬ Agrees (chain k w) [] (rival k s) := by
  rw [agrees_iff fun j hj => size k w ▸ (rival_explains k w s).1 j hj]; simp [mem_rival]

/-- Only the inside fault with the same choices beats a rival. -/
theorem same_choice {k : ℕ} {s : Finset ℕ} (hs : s ⊆ range k) {W : Finset ℕ} (hW : Explains (chain k 0) [0] W)
    (hv : 0 < cornerVal (chain k 0) (chain k 10) (rival k s) W) : s = {i ∈ range k | 2 * i + 1 ∈ W} := by
  obtain ⟨hb, hp⟩ := explains_iff.mp hW
  have hR : ∀ j ∈ rival k s, j < 2 * k + 2 := fun j hj => size k 0 ▸ (rival_explains k 0 s).1 j hj
  -- the mechanisms only in the rival weigh at most 5
  have h1 : ∑ j ∈ (rival k s).filter (· ∉ W), (((chain k 0).col j).w : ℤ) ≤ 5 := by
    have : ∀ j ∈ (rival k s).filter (· ∉ W), (((chain k 0).col j).w : ℤ) ≤ if j = 2 * k + 1 then 5 else 0 := fun j hj => by
      have hj' := (mem_filter.mp hj).1
      rw [col k 0 (hR j hj')]
      rcases mem_rival.mp hj' with h | h
      · rw [ite_eq_left (by omega : j < 2 * k)]; simp; omega
      · subst h; simp
    refine (sum_le_sum this).trans ?_
    rw [sum_ite_eq']; split <;> simp
  -- so `W` uses no mechanism of the chain that the rival does not use
  have h2 : ∀ j ∈ W, j < 2 * k → j ∈ rival k s := fun j hj hlt => by
    by_contra hno
    have h3 : (10 : ℤ) ≤ ∑ j ∈ W.filter (· ∉ rival k s), (((chain k 10).col j).w : ℤ) := by
      refine le_trans ?_ (single_le_sum (fun i _ => Int.natCast_nonneg _) (mem_filter.mpr ⟨hj, hno⟩))
      rw [col k 10 (by omega), ite_eq_left hlt]; simp
    unfold cornerVal at hv
    omega
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · intro hi
    have hik := mem_range.mp (hs hi)
    refine ⟨hik, ?_⟩
    by_contra hno
    have h3 := hp i hik.le
    have h4 : 2 * i ∈ W := by by_contra h; simp [pair, h, hno] at h3
    rcases mem_rival.mp (h2 _ h4 (by omega)) with h | h
    · have := h.2.mpr (by rwa [show 2 * i / 2 = i by omega]); omega
    · omega
  · rintro ⟨hik, hi⟩
    rcases mem_rival.mp (h2 _ hi (by omega)) with h | h
    · have := h.2.mp (by omega); rwa [show (2 * i + 1) / 2 = i by omega] at this
    · omega

/-- **Exponential certificates.** The box has `2 k + 2` mechanisms and one fired detector, and the decision holds in it with margin at
least 4. Every accepted branch certificate has at least `2 ^ k` leaves, whatever its gap. -/
theorem branch_exponential (k : ℕ) :
    (chain k 0).cols.size = 2 * k + 2 ∧ (∃ t, branchVerdict (chain k 0) (chain k 10) [0] [] 4 t = true) ∧
      ∀ gap t, branchVerdict (chain k 0) (chain k 10) [0] [] gap t = true → 2 ^ k ≤ t.witnesses.length := by
  refine ⟨size k 0, ?_, fun gap t h => ?_⟩
  · rw [branch_iff (K := ℚ) (wf k 0) (box k) (by omega) one_pos, box_margin_exact (box k) one_pos]
    intro F hF hne
    obtain ⟨hb, hp⟩ := explains_iff.mp hF
    rw [agrees_iff hb, not_not] at hne
    have hno : 2 * k ∉ F := fun h => by have := hp k le_rfl; simp [pair, h, hne] at this
    set W := insert (2 * k) (F.erase (2 * k + 1)) with hWd
    have hbW : ∀ j ∈ W, j < 2 * k + 2 := fun j hj => by
      rcases mem_insert.mp hj with h | h
      · omega
      · exact hb j (mem_of_mem_erase h)
    refine ⟨W, explains_iff.mpr ⟨hbW, fun i hi => ?_⟩, (agrees_iff hbW).mpr (by simp [hWd]), ?_⟩
    · rcases Nat.eq_or_lt_of_le hi with rfl | h
      · simp [pair, hWd]
      · rw [← hp i hi]
        have e1 : 2 * i ∈ W ↔ 2 * i ∈ F := by
          simp only [hWd, mem_insert, mem_erase]; constructor
          · rintro (h' | h')
            · omega
            · exact h'.2
          · exact fun h' => .inr ⟨by omega, h'⟩
        have e2 : 2 * i + 1 ∈ W ↔ 2 * i + 1 ∈ F := by
          simp only [hWd, mem_insert, mem_erase]; constructor
          · rintro (h' | h')
            · omega
            · exact h'.2
          · exact fun h' => .inr ⟨by omega, h'⟩
        simp only [pair, e1, e2]
    · have f1 : F.filter (· ∉ W) = {2 * k + 1} := by
        ext j; simp only [hWd, mem_filter, mem_insert, mem_erase, mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; by_contra h; exact h2 (.inr ⟨h, h1⟩)
        · rintro rfl; exact ⟨hne, by omega⟩
      have f2 : W.filter (· ∉ F) = {2 * k} := by
        ext j; simp only [hWd, mem_filter, mem_insert, mem_erase, mem_singleton]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact h1
          · exact absurd h1.2 h2
        · rintro rfl; exact ⟨.inl rfl, hno⟩
      rw [cornerVal, f1, f2, sum_singleton, sum_singleton, col k 0 (by omega), col k 10 (by omega)]
      simp
  · simp only [branchVerdict, branchVerdictWith, Bool.and_eq_true, decide_eq_true_eq] at h
    have key : ∀ s ∈ (range k).powerset, ∃ W ∈ t.witnesses.toFinset, s = {i ∈ range k | 2 * i + 1 ∈ W} := fun s hs => by
      obtain ⟨W, hW, h1, _, h3⟩ := checkBranch_sound (wf k 0) t [] [] List.nodup_nil h.2.2 _ (rival_explains k 0 s) (rival_outside k 0 s)
        (by simp) (by simp)
      refine ⟨W, List.mem_toFinset.mpr hW, ?_⟩
      have := same_choice (mem_powerset.mp hs) h1 (by have := h.2.1; omega)
      simpa using this
    calc 2 ^ k = #(range k).powerset := by rw [card_powerset, card_range]
      _ ≤ #(t.witnesses.toFinset.image fun W => {i ∈ range k | 2 * i + 1 ∈ W}) := card_le_card fun s hs => by
          obtain ⟨W, hW, h⟩ := key s hs; exact mem_image.mpr ⟨W, hW, h.symm⟩
      _ ≤ #t.witnesses.toFinset := card_image_le
      _ ≤ t.witnesses.length := List.toFinset_card_le _

end QecCert.LowerBound
