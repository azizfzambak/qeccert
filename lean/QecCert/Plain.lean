import QecCert.Sound

/-!
# The main theorems without matrices

The same statements in elementary terms, so that they can be read, and compared with the text of the
paper, without linear algebra or the definitions in `Spec.lean`. A fault is a finite set of mechanism
numbers. Everything is said by counting how many of its mechanisms touch a row.
-/

namespace QecCert.Plain
open Matrix Finset

/-- How many mechanisms of `F` touch row `r`. -/
def touching (D : SDem) (F : Finset ℕ) (r : ℕ) : ℕ := #{j ∈ F | r ∈ (D.col j).rows}

/-- `F` explains the syndrome: exactly the fired detectors are touched an odd number of times. -/
def Explains (D : SDem) (fired : List ℕ) (F : Finset ℕ) : Prop :=
  (∀ j ∈ F, j < D.cols.size) ∧ ∀ d < D.m, d ∈ fired ↔ Odd (touching D F d)

/-- `F` flips exactly the observables that the decoder predicts to flip. -/
def Agrees (D : SDem) (pred : List ℕ) (F : Finset ℕ) : Prop :=
  ∀ i < D.k, i ∈ pred ↔ Odd (touching D F (D.m + i))

/-- Total weight. -/
def cost (D : SDem) (F : Finset ℕ) : ℕ := ∑ j ∈ F, (D.col j).w

/-- `F` explains the syndrome and nothing lighter does. -/
def Lightest (D : SDem) (fired : List ℕ) (F : Finset ℕ) : Prop :=
  Explains D fired F ∧ ∀ G, Explains D fired G → cost D F ≤ cost D G

/-! ## Translation to the matrix model -/

def bits (n : ℕ) (F : Finset ℕ) : Fin n → ZMod 2 := fun j => if (j : ℕ) ∈ F then 1 else 0

def ones {n : ℕ} (e : Fin n → ZMod 2) : Finset ℕ :=
  (univ.filter fun j => e j = 1).map Fin.valEmbedding

theorem mem_ones {n : ℕ} {e : Fin n → ZMod 2} {j : ℕ} :
    j ∈ ones e ↔ ∃ h : j < n, e ⟨j, h⟩ = 1 := by
  simp only [ones, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  exact ⟨fun ⟨a, h, hj⟩ => hj ▸ ⟨a.2, h⟩, fun ⟨h, he⟩ => ⟨⟨j, h⟩, he, rfl⟩⟩

theorem bits_ones {n : ℕ} (e : Fin n → ZMod 2) : bits n (ones e) = e := by
  funext j
  have key : ∀ a : ZMod 2, a ≠ 1 → 0 = a := by decide
  unfold bits
  split
  · rename_i h; obtain ⟨_, h⟩ := mem_ones.mp h; exact h.symm
  · rename_i h; exact key _ fun h' => h (mem_ones.mpr ⟨j.2, h'⟩)

theorem sum_bits {M : Type*} [AddCommMonoid M] {n : ℕ} {F : Finset ℕ} (hF : ∀ j ∈ F, j < n)
    (g : ℕ → M) : (∑ j : Fin n, if (j : ℕ) ∈ F then g j else 0) = ∑ j ∈ F, g j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j ∈ F then g j else 0), ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j; simp only [mem_filter, mem_range]; exact ⟨fun h => h.2, fun h => ⟨hF j h, h⟩⟩

theorem cnt_nodup {l : List ℕ} (h : l.Nodup) (r : ℕ) : cnt l r = if r ∈ l then 1 else 0 := by
  unfold cnt
  split
  · rename_i hr; rw [List.count_eq_one_of_mem h hr]; rfl
  · rename_i hr; rw [List.count_eq_zero_of_not_mem hr]; rfl

theorem rows_nodup {D : SDem} (hD : D.wf = true) (j : ℕ) : (D.col j).rows.Nodup := by
  simp only [SDem.wf, Bool.and_eq_true, Array.all_eq_true] at hD
  by_cases hj : j < D.cols.size
  · have := hD.2 j hj
    have h2 := (sortedBelow_spec _ _ this).2
    have h3 : D.col j = D.cols[j] := by simp [SDem.col, hj]
    rw [h3]; exact h2.imp (fun h => Nat.ne_of_lt h)
  · have h3 : D.col j = ⟨[], 0⟩ := by simp [SDem.col, hj]
    rw [h3]; exact List.nodup_nil

theorem row_sum {D : SDem} (hD : D.wf = true) {F : Finset ℕ} (hF : ∀ j ∈ F, j < D.cols.size)
    (r : ℕ) : (∑ j : Fin D.cols.size, cnt (D.col j).rows r * bits D.cols.size F j)
      = (touching D F r : ZMod 2) := by
  have h1 : (∑ j : Fin D.cols.size, cnt (D.col j).rows r * bits D.cols.size F j)
      = ∑ j : Fin D.cols.size, if (j : ℕ) ∈ F then (if r ∈ (D.col j).rows then (1 : ZMod 2) else 0)
        else 0 := by
    refine sum_congr rfl fun j _ => ?_
    rw [cnt_nodup (rows_nodup hD j)]
    unfold bits
    split <;> split <;> simp
  rw [h1, sum_bits hF fun j => if r ∈ (D.col j).rows then (1 : ZMod 2) else 0]
  simp [touching]

theorem parity_iff {l : List ℕ} (hl : l.Nodup) (r t : ℕ) :
    ((t : ZMod 2) = cnt l r) ↔ (r ∈ l ↔ Odd t) := by
  rw [cnt_nodup hl, ← ZMod.natCast_eq_one_iff_odd]
  have key : ∀ a : ZMod 2, a = 0 ↔ a ≠ 1 := by decide
  split <;> rename_i h <;> simp [h, key]

theorem consistent_iff {D : SDem} (hD : D.wf = true) {fired : List ℕ} (hf : fired.Nodup)
    {F : Finset ℕ} (hF : ∀ j ∈ F, j < D.cols.size) :
    Consistent D.toDEM (vec D.m fired) (bits _ F) ↔ Explains D fired F := by
  refine ⟨fun h => ⟨hF, fun d hd => ?_⟩, fun h => funext fun i => ?_⟩
  · exact (parity_iff hf d _).mp ((row_sum hD hF d).symm.trans (congrFun h ⟨d, hd⟩))
  · exact (row_sum hD hF i).trans ((parity_iff hf i _).mpr (h.2 i i.2))

theorem class_iff {D : SDem} (hD : D.wf = true) {pred : List ℕ} (hp : pred.Nodup)
    {F : Finset ℕ} (hF : ∀ j ∈ F, j < D.cols.size) :
    D.toDEM.L *ᵥ bits _ F = vec D.k pred ↔ Agrees D pred F := by
  refine ⟨fun h i hi => ?_, fun h => funext fun i => ?_⟩
  · exact (parity_iff hp i _).mp ((row_sum hD hF _).symm.trans (congrFun h ⟨i, hi⟩))
  · exact (row_sum hD hF _).trans ((parity_iff hp i _).mpr (h i i.2))

theorem weight_bits {D : SDem} {F : Finset ℕ} (hF : ∀ j ∈ F, j < D.cols.size) :
    weight D.toDEM.w (bits _ F) = cost D F := by
  rw [cost, ← sum_bits hF]
  exact sum_congr rfl fun j _ => by unfold bits; split <;> simp_all [SDem.toDEM]

theorem ones_lt {n : ℕ} (e : Fin n → ZMod 2) : ∀ j ∈ ones e, j < n :=
  fun _ h => (mem_ones.mp h).1

theorem card_ones {n : ℕ} (e : Fin n → ZMod 2) : (ones e).card = faults e := by
  simp [ones, faults]

theorem shot_nodup {D : SDem} {fired pred : List ℕ} {c : Cert}
    (h : verdict D fired pred c ≠ .rejected) : fired.Nodup ∧ pred.Nodup := by
  unfold verdict verdictWith at h
  split at h
  · rename_i hw
    simp only [shotWf, Bool.and_eq_true] at hw
    exact ⟨(sortedBelow_spec _ _ hw.1).2.imp (fun h => Nat.ne_of_lt h),
      (sortedBelow_spec _ _ hw.2).2.imp (fun h => Nat.ne_of_lt h)⟩
  · exact absurd rfl h

/-! ## The statements -/

variable {D : SDem} {fired pred : List ℕ} {c : Cert}

/-- **Correct.** There is a set `F` of `size` mechanisms with weight `wHat` that explains the syndrome
and agrees with the prediction. Every set that explains the syndrome and disagrees with the prediction
weighs at least `Γ`, and `Γ` is larger than `wHat`. So every lightest set agrees with the prediction. -/
theorem correct {Γ wHat size : ℕ} {opt : Bool} (hD : D.wf = true)
    (h : verdict D fired pred c = .correct Γ wHat size opt) :
    (∃ F, Explains D fired F ∧ Agrees D pred F ∧ cost D F = wHat ∧ F.card = size ∧
      (opt = true → Lightest D fired F)) ∧
    wHat < Γ ∧
    (∀ G, Explains D fired G → ¬ Agrees D pred G → Γ ≤ cost D G) ∧
    (∀ G, Lightest D fired G → Agrees D pred G) := by
  obtain ⟨hf, hp⟩ := shot_nodup (c := c) (by rw [h]; simp)
  obtain ⟨⟨e, he, hL, hw, hn⟩, hlt, hr, ho⟩ := correct_sound h
  rw [← bits_ones e] at he hL hw
  have hF := ones_lt e
  have he' := (consistent_iff hD hf hF).mp he
  have hw' := (weight_bits hF).symm.trans hw
  have out : ∀ G, Explains D fired G → ¬ Agrees D pred G → Γ ≤ cost D G := by
    intro G hG hne
    by_contra hc
    exact hne ((class_iff hD hp hG.1).mp (hr _ ((consistent_iff hD hf hG.1).mpr hG)
      (by rw [weight_bits hG.1]; omega)))
  refine ⟨⟨ones e, he', (class_iff hD hp hF).mp hL, hw', (card_ones e).trans hn, fun h1 => ⟨he', ?_⟩⟩,
    hlt, out, fun G hG => ?_⟩
  · intro G hG
    have := ho h1 _ ((consistent_iff hD hf hG.1).mpr hG)
    rw [weight_bits hG.1] at this
    omega
  · by_contra hne
    have h1 := out G hG.1 hne
    have h2 := hG.2 _ he'
    omega

/-- **Wrong.** There is a set `F` of `size` mechanisms with weight `wPrime` that explains the syndrome
and disagrees with the prediction, and every set that explains the syndrome and agrees with it weighs at
least `Λ`, which is more. So no lightest set agrees with the prediction. -/
theorem wrong {wPrime Λ size : ℕ} (hD : D.wf = true)
    (h : verdict D fired pred c = .wrong wPrime Λ size) :
    (∃ F, Explains D fired F ∧ ¬ Agrees D pred F ∧ cost D F = wPrime ∧ F.card = size) ∧
    wPrime < Λ ∧
    (∀ G, Explains D fired G → Agrees D pred G → Λ ≤ cost D G) ∧
    (∀ G, Lightest D fired G → ¬ Agrees D pred G) := by
  obtain ⟨hf, hp⟩ := shot_nodup (c := c) (by rw [h]; simp)
  obtain ⟨⟨e, he, hL, hw, hn⟩, hlt, hs⟩ := wrong_sound h
  rw [← bits_ones e] at he hL hw
  have hF := ones_lt e
  have he' := (consistent_iff hD hf hF).mp he
  have hw' := (weight_bits hF).symm.trans hw
  have ins : ∀ G, Explains D fired G → Agrees D pred G → Λ ≤ cost D G := by
    intro G hG ha
    have := hs _ ((consistent_iff hD hf hG.1).mpr hG) ((class_iff hD hp hG.1).mpr ha)
    rwa [weight_bits hG.1] at this
  refine ⟨⟨ones e, he', fun ha => hL ((class_iff hD hp hF).mpr ha), hw', (card_ones e).trans hn⟩,
    hlt, ins, fun G hG ha => ?_⟩
  have h1 := ins G hG.1 ha
  have h2 := hG.2 _ he'
  omega

/-- **Radius.** Every set that explains the syndrome and weighs less than `Γ` agrees with the prediction. -/
theorem radius {Γ : ℕ} (hD : D.wf = true) (h : verdict D fired pred c = .radiusOnly Γ) :
    ∀ G, Explains D fired G → cost D G < Γ → Agrees D pred G := by
  obtain ⟨hf, hp⟩ := shot_nodup (c := c) (by rw [h]; simp)
  intro G hG hc
  exact (class_iff hD hp hG.1).mp (radiusOnly_sound h _ ((consistent_iff hD hf hG.1).mpr hG)
    (by rwa [weight_bits hG.1]))

/-! ## Sanity: the statements are not empty -/

/-- If anything explains the syndrome, a lightest explanation exists. -/
theorem exists_lightest {F : Finset ℕ} (h : Explains D fired F) : ∃ G, Lightest D fired G := by
  classical
  have hex : ∃ n, ∃ G, Explains D fired G ∧ cost D G = n := ⟨_, F, h, rfl⟩
  obtain ⟨G, hG, hc⟩ := Nat.find_spec hex
  exact ⟨G, hG, fun G' hG' => hc ▸ Nat.find_min' hex ⟨G', hG', rfl⟩⟩

/-- No pair of certificates makes the same prediction for the same shot both correct and wrong. -/
theorem not_both {c' : Cert} {Γ w s w' Λ s' : ℕ} {o : Bool} (hD : D.wf = true)
    (h : verdict D fired pred c = .correct Γ w s o) (h' : verdict D fired pred c' = .wrong w' Λ s') :
    False := by
  obtain ⟨⟨F, hF, _⟩, _, _, h1⟩ := correct hD h
  obtain ⟨_, _, _, h2⟩ := wrong hD h'
  obtain ⟨G, hG⟩ := exists_lightest hF
  exact h2 G hG (h1 G hG)

end QecCert.Plain
