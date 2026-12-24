import QecCert.Hybrid
import QecCert.LowerBound

/-!
# The boxes that need exponentially large trees have rerouting certificates of linear size

`reroute_chain` gives for the box of `LowerBound.lean` a certificate with `2 (k + 1) + (k + 3)` numbers. With `branch_exponential` this separates the
two formats (`exponential_gap`).
-/

namespace QecCert.LowerBound
open QecCert.Plain Finset

/-- From detector `k` straight to the boundary, from the others along the chain. After detector `k` rerouting pays at once. -/
def short (k : ℕ) : Reroute :=
  { tree := (k, 2 * k) :: (List.range k).map fun i => (k - 1 - i, 2 * (k - 1 - i))
    pot := (List.range (k + 3)).map fun v => if v = k + 1 then 0 else 5 + 10 * (k - v) }

theorem ends_chain (k w : ℕ) {j : ℕ} (hj : j < 2 * k + 2) : ends (chain k w) j =
    if j < 2 * k then [j / 2, j / 2 + 1] else if j = 2 * k then [k, k + 2] else [k, k + 1] := by
  unfold ends
  rw [col k w hj]
  split_ifs <;> rfl

theorem pathCost_chain (k : ℕ) {j : ℕ} (hj : j < 2 * k + 1) : pathCost (chain k 0) (chain k 10) [] j = if j < 2 * k then 10 else 1 := by
  simp only [pathCost, List.contains_nil, Bool.false_eq_true, ite_false]
  rw [col k 10 (by omega)]
  split_ifs <;> first | rfl | omega

theorem upper_chain (k : ℕ) : ∀ v ≤ k, (upper (chain k 0) (chain k 10) [] (k + 2) (short k).tree).getD v none = some (1 + 10 * (k - v)) := by
  have hm : (chain k 0).m = k + 1 := rfl
  -- after `n` steps along the chain
  have key : ∀ n ≤ k, ∀ up, up = List.foldl (reach (chain k 0) (chain k 10) []) ((Array.replicate ((chain k 0).m + 2) none).setIfInBounds (k + 2) (some 0))
        ((k, 2 * k) :: (List.range n).map fun i => (k - 1 - i, 2 * (k - 1 - i))) →
      up.size = k + 3 ∧ ∀ v ≤ k, k - n ≤ v → up.getD v none = some (1 + 10 * (k - v)) := by
    intro n
    induction n with
    | zero =>
      rintro _ _ rfl
      simp only [List.range_zero, List.map_nil, List.foldl_cons, List.foldl_nil]
      have h1 : reach (chain k 0) (chain k 10) [] ((Array.replicate ((chain k 0).m + 2) none).setIfInBounds (k + 2) (some 0)) (k, 2 * k) =
          ((Array.replicate (k + 3) none).setIfInBounds (k + 2) (some 0)).setIfInBounds k (some 1) := by
        have hs : 2 * k < (chain k 0).cols.size := by rw [size]; omega
        unfold reach
        rw [ends_chain k 0 (by omega : 2 * k < 2 * k + 2), pathCost_chain k (by omega)]
        simp [hm, hs, Array.getD_eq_getD_getElem?]
      rw [h1]
      refine ⟨by simp, fun v hv hv' => ?_⟩
      obtain rfl : v = k := by omega
      simp [Array.getD_eq_getD_getElem?]
    | succ n ih =>
      rintro hn _ rfl
      obtain ⟨h1, h2⟩ := ih (by omega) _ rfl
      rw [List.range_succ, List.map_append, List.map_singleton, ← List.cons_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set up := List.foldl (reach (chain k 0) (chain k 10) []) ((Array.replicate ((chain k 0).m + 2) none).setIfInBounds (k + 2) (some 0))
        ((k, 2 * k) :: (List.range n).map fun i => (k - 1 - i, 2 * (k - 1 - i))) with hup
      set i := k - 1 - n with hi
      have h3 : reach (chain k 0) (chain k 10) [] up (i, 2 * i) = up.setIfInBounds i (some (1 + 10 * (k - i))) := by
        have hs : 2 * i < (chain k 0).cols.size := by rw [size]; omega
        have hd : 2 * i / 2 = i := by omega
        unfold reach
        rw [ends_chain k 0 (by omega : 2 * i < 2 * k + 2), ite_eq_left (by omega : 2 * i < 2 * k), pathCost_chain k (by omega), hd]
        have := h2 (i + 1) (by omega) (by omega)
        simp only [hs, decide_true, Bool.true_or, Bool.and_true, ite_true, this]
        rw [ite_eq_left (by omega : 2 * i < 2 * k)]
        congr 2; omega
      rw [h3]
      refine ⟨by simpa using h1, fun v hv hv' => ?_⟩
      by_cases h : v = i
      · subst h; simp [Array.getD_eq_getD_getElem?, h1]; omega
      · have := h2 v hv (by omega)
        rw [Array.getD_eq_getD_getElem?] at this ⊢
        rw [Array.getElem?_setIfInBounds, ite_eq_right (Ne.symm h)]; exact this
  exact fun v hv => (key k le_rfl _ rfl).2 v hv (by omega)

theorem pot_chain (k : ℕ) {v : ℕ} (hv : v < k + 3) : (short k).pot.toArray.getD v 0 = if v = k + 1 then 0 else 5 + 10 * (k - v) := by
  simp [short, Array.getD_eq_getD_getElem?, hv]

/-- **A certificate of linear size.** -/
theorem reroute_chain (k : ℕ) : hybridVerdict (chain k 0) (chain k 10) [0] [] 4 (.reroute (short k)) = true ∧
    (short k).tree.length = k + 1 ∧ (short k).pot.length = k + 3 := by
  refine ⟨?_, by simp [short], by simp [short]⟩
  have hm : (chain k 0).m = k + 1 := rfl
  have hup := upper_chain k
  have hcr : ∀ v ≤ k, crossed (upper (chain k 0) (chain k 10) [] (k + 2) (short k).tree) (short k).pot.toArray 4 v = true := fun v hv => by
    unfold crossed; rw [hup v hv, pot_chain k (by omega), ite_eq_right (by omega)]; simp; omega
  have hgood : crossed (upper (chain k 0) (chain k 10) [] (k + 2) (short k).tree) (short k).pot.toArray 4 (k + 2) = true := by
    have : ∀ (tree : List (ℕ × ℕ)) (up : Array (Option ℕ)), (∀ x ∈ tree, x.1 ≤ k) → up.getD (k + 2) none = some 0 →
        (tree.foldl (reach (chain k 0) (chain k 10) []) up).getD (k + 2) none = some 0 := by
      intro tree
      induction tree with
      | nil => exact fun _ _ h => h
      | cons x tree ih =>
        intro up hx h
        refine ih _ (fun y hy => hx y (List.mem_cons_of_mem _ hy)) ?_
        have hne : x.1 ≠ k + 2 := by have := hx x (List.mem_cons_self ..); omega
        unfold reach
        split
        · dsimp only
          split
          · split
            · rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ite_eq_right hne, ← Array.getD_eq_getD_getElem?]; exact h
            · exact h
          · exact h
        · exact h
    have h0 : (upper (chain k 0) (chain k 10) [] (k + 2) (short k).tree).getD (k + 2) none = some 0 := by
      refine this _ _ (fun x hx => ?_) (by simp [hm, Array.getD_eq_getD_getElem?])
      simp only [short, List.mem_cons, List.mem_map, List.mem_range] at hx
      rcases hx with rfl | ⟨i, _, rfl⟩
      · exact le_rfl
      · dsimp only; omega
    unfold crossed; rw [h0, pot_chain k (by omega), ite_eq_right (by omega)]; simp
  simp only [hybridVerdict, hybridVerdictWith, checkHybrid, wf k 0, box k, Bool.true_and, Nat.zero_lt_succ, decide_true]
  unfold checkReroute
  simp only [List.contains_nil, Bool.false_eq_true, ite_false, hm, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    Array.all_eq_true, List.all_eq_true, List.mem_range, Bool.false_or]
  refine ⟨⟨⟨⟨⟨⟨rfl, fun j hj => ?_⟩, by simp [sortedBelow]⟩, ?_⟩, hgood⟩, fun v hv => ?_⟩, fun j hj => ?_⟩
  · have hj' : j < 2 * k + 2 := by rwa [size] at hj
    have h1 : (chain k 0).cols[j] = (chain k 0).col j := by simp [SDem.col, hj]
    rw [h1, col k 0 hj']; split_ifs <;> simp
  · rw [pot_chain k (by omega)]; simp
  · obtain rfl : v = 0 := by simpa using hv
    exact hcr 0 (by omega)
  · have hj' : j < 2 * k + 2 := by rwa [size] at hj
    rw [ends_chain k 0 hj']
    by_cases h1 : j < 2 * k
    · rw [ite_eq_left h1]; simp only [hcr (j / 2) (by omega), hcr (j / 2 + 1) (by omega), Bool.true_or, Bool.and_self]
    · by_cases h2 : j = 2 * k
      · rw [ite_eq_right h1, ite_eq_left h2]; simp only [hcr k le_rfl, hgood, Bool.true_or, Bool.and_self]
      · rw [ite_eq_right h1, ite_eq_right h2]
        simp only [hcr k le_rfl, Bool.true_or, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
        right
        rw [pot_chain k (by omega), pot_chain k (by omega), col k 0 hj', ite_eq_right h1, ite_eq_right h2]; simp

/-- **The gap between the two formats.** For the same box, shot and prediction: every tree with packings only has at least `2 ^ k` leaves, and one
rerouting leaf with `3 k + 5` numbers is enough. -/
theorem exponential_gap (k : ℕ) :
    (∀ gap t, branchVerdict (chain k 0) (chain k 10) [0] [] gap t = true → 2 ^ k ≤ t.witnesses.length) ∧
      ∃ c : Reroute, hybridVerdict (chain k 0) (chain k 10) [0] [] 4 (.reroute c) = true ∧ 2 * c.tree.length + c.pot.length = 3 * k + 5 :=
  ⟨(branch_exponential k).2.2, short k, (reroute_chain k).1, by rw [(reroute_chain k).2.1, (reroute_chain k).2.2]; ring⟩

end QecCert.LowerBound
