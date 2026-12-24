import QecCert.Branch
import Mathlib.Analysis.Convex.Combination

/-!
# Finite covers by rational cells, and the chain of margins

`cell_cover_iff`: a decision holds on a polytope with rational vertices exactly when the polytope is the union of finitely many polytopes
with rational vertices, each with one explanation in the predicted class that wins at all its vertices. The cells of the proof are explicit:
the cell of `W` consists of the weights at which no explanation in the class is lighter than `W`.

`margin_chain`: over any set of weights, the bound of the best single witness is at most the bound with one witness per competitor, and
that is at most the true margin.
-/

namespace QecCert.Plain
open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Rational weights, read in `K`. -/
def ofRat (v : ℕ → ℚ) : ℕ → K := fun j => (v j : K)

/-- The polytope with the given rational points, for weights in `K`. Not every listed point needs to be a vertex. -/
def polytope (V : Finset (ℕ → ℚ)) : Set (ℕ → K) := convexHull K (ofRat '' (V : Set (ℕ → ℚ)))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem ucost_ofRat [CharZero K] (v : ℕ → ℚ) (F : Finset ℕ) : ucost (ofRat v : ℕ → K) F = ((ucost v F : ℚ) : K) := by
  simp [ucost, ofRat]

/-! ## Combinations with total weight `s` -/

/-- `u` is a combination of the points with nonnegative coefficients of sum `s`. -/
def Combo (V : Finset (ℕ → ℚ)) (s : K) (u : ℕ → K) : Prop :=
  ∃ c : (ℕ → ℚ) → K, (∀ v ∈ V, 0 ≤ c v) ∧ ∑ v ∈ V, c v = s ∧ ∑ v ∈ V, c v • (ofRat v : ℕ → K) = u

theorem mem_polytope {V : Finset (ℕ → ℚ)} {u : ℕ → K} : u ∈ polytope V ↔ Combo V 1 u := by
  classical
  have inj : Set.InjOn (ofRat : (ℕ → ℚ) → ℕ → K) V := fun a _ b _ h => funext fun j => by
    have := congrFun h j; simpa [ofRat] using this
  unfold polytope
  rw [← coe_image, Finset.mem_convexHull']
  constructor
  · rintro ⟨w, h0, h1, h2⟩
    rw [sum_image inj] at h1 h2
    exact ⟨fun v => w (ofRat v), fun v hv => h0 _ (mem_image_of_mem _ hv), h1, h2⟩
  · rintro ⟨c, h0, h1, h2⟩
    have hinv : ∀ v ∈ V, Function.invFunOn (ofRat : (ℕ → ℚ) → ℕ → K) V (ofRat v) = v := fun v hv => inj.leftInvOn_invFunOn hv
    refine ⟨fun x => c (Function.invFunOn ofRat V x), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      simpa [hinv v hv] using h0 v hv
    · rw [sum_image inj, ← h1]; exact sum_congr rfl fun v hv => by simp only [hinv v hv]
    · rw [sum_image inj, ← h2]; exact sum_congr rfl fun v hv => by simp only [hinv v hv]

omit [IsStrictOrderedRing K] in
theorem Combo.zero (V : Finset (ℕ → ℚ)) : Combo V (0 : K) 0 := ⟨0, by simp, by simp, by simp⟩

theorem Combo.add {V : Finset (ℕ → ℚ)} {s t : K} {u v : ℕ → K} (h : Combo V s u) (h' : Combo V t v) : Combo V (s + t) (u + v) := by
  obtain ⟨c, h0, h1, h2⟩ := h
  obtain ⟨d, k0, k1, k2⟩ := h'
  exact ⟨c + d, fun v hv => add_nonneg (h0 v hv) (k0 v hv), by simp [sum_add_distrib, h1, k1], by simp [add_smul, sum_add_distrib, h2, k2]⟩

theorem Combo.smul {V : Finset (ℕ → ℚ)} {s a : K} {u : ℕ → K} (ha : 0 ≤ a) (h : Combo V s u) : Combo V (a * s) (a • u) := by
  obtain ⟨c, h0, h1, h2⟩ := h
  exact ⟨fun v => a * c v, fun v hv => mul_nonneg ha (h0 v hv), by rw [← mul_sum, h1], by rw [← h2, smul_sum]; simp [mul_smul]⟩

theorem Combo.point {V : Finset (ℕ → ℚ)} {v : ℕ → ℚ} (hv : v ∈ V) : Combo V (1 : K) (ofRat v) := by
  classical
  exact ⟨fun w => if w = v then 1 else 0, fun w _ => by dsimp only; split <;> simp, by simp [hv], by simp [ite_smul, hv]⟩

theorem Combo.sum {ι : Type*} {V : Finset (ℕ → ℚ)} (S : Finset ι) {s : ι → K} {u : ι → ℕ → K} (h : ∀ i ∈ S, Combo V (s i) (u i)) :
    Combo V (∑ i ∈ S, s i) (∑ i ∈ S, u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Combo.zero V
  | insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-! ## Cutting a polytope with a half-space -/

/-- How much heavier `W` is than `W'`. -/
def excess (W W' : Finset ℕ) (u : ℕ → K) : K := ucost u W - ucost u W'

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem excess_sum {ι : Type*} (W W' : Finset ℕ) (S : Finset ι) (c : ι → K) (u : ι → ℕ → K) :
    excess W W' (∑ i ∈ S, c i • u i) = ∑ i ∈ S, c i * excess W W' (u i) := by
  have : ∀ F : Finset ℕ, ucost (∑ i ∈ S, c i • u i) F = ∑ i ∈ S, c i * ucost (u i) F := fun F => by
    unfold ucost
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_comm
  unfold excess
  rw [this, this, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (mul_sub ..).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem excess_ofRat [CharZero K] (W W' : Finset ℕ) (v : ℕ → ℚ) : excess W W' (ofRat v : ℕ → K) = ((excess W W' v : ℚ) : K) := by
  simp [excess, ucost_ofRat]

/-- The point between `p` and `q` at which `W` and `W'` weigh the same. -/
def crossing (W W' : Finset ℕ) (p q : ℕ → ℚ) : ℕ → ℚ :=
  (excess W W' q - excess W W' p)⁻¹ • (excess W W' q • p + (-excess W W' p) • q)

/-- Points of the part of the polytope in which `W` is not heavier than `W'`. -/
noncomputable def cut (W W' : Finset ℕ) (V : Finset (ℕ → ℚ)) : Finset (ℕ → ℚ) := by
  classical
  exact V.filter (excess W W' · ≤ 0) ∪
    ((V.filter (excess W W' · ≤ 0)) ×ˢ (V.filter (0 < excess W W' ·))).image fun x => crossing W W' x.1 x.2

theorem ofRat_crossing {W W' : Finset ℕ} {p q : ℕ → ℚ} (hp : excess W W' p ≤ 0) (hq : 0 < excess W W' q) :
    (((excess W W' q : ℚ) : K) - excess W W' p) • (ofRat (crossing W W' p q) : ℕ → K) =
      ((excess W W' q : ℚ) : K) • ofRat p + (-((excess W W' p : ℚ) : K)) • ofRat q := by
  have hne : ((excess W W' q : ℚ) : K) - excess W W' p ≠ 0 := by
    have : excess W W' q - excess W W' p ≠ 0 := by linarith
    exact_mod_cast this
  funext j
  simp only [crossing, ofRat, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  push_cast
  field_simp

theorem mem_cut {W W' : Finset ℕ} {V : Finset (ℕ → ℚ)} {u : ℕ → K} :
    u ∈ polytope (cut W W' V) ↔ u ∈ polytope V ∧ excess W W' u ≤ 0 := by
  classical
  set N := V.filter (excess W W' · ≤ 0) with hN
  set P := V.filter (0 < excess W W' ·) with hP
  have split : ∀ {M : Type _} [AddCommMonoid M] (f : (ℕ → ℚ) → M), ∑ v ∈ V, f v = ∑ v ∈ N, f v + ∑ v ∈ P, f v := fun f => by
    rw [hN, hP, ← sum_filter_add_sum_filter_not V (excess W W' · ≤ 0) f]; simp only [not_le]
  have hcut : cut W W' V = N ∪ (N ×ˢ P).image fun x => crossing W W' x.1 x.2 := by unfold cut; congr
  rw [mem_polytope, mem_polytope]
  constructor
  · rintro ⟨c, h0, h1, h2⟩
    have key : ∀ v ∈ cut W W' V, Combo V (1 : K) (ofRat v) ∧ excess W W' (ofRat v : ℕ → K) ≤ 0 := by
      intro v hv
      rw [hcut, mem_union, mem_image] at hv
      rcases hv with hv | ⟨⟨p, q⟩, hpq, rfl⟩
      · obtain ⟨hv, hle⟩ := mem_filter.mp hv
        exact ⟨Combo.point hv, by rw [excess_ofRat]; exact_mod_cast hle⟩
      · obtain ⟨hp, hq⟩ := mem_product.mp hpq
        obtain ⟨hpV, hp⟩ := mem_filter.mp hp
        obtain ⟨hqV, hq⟩ := mem_filter.mp hq
        have hp' : ((excess W W' p : ℚ) : K) ≤ 0 := by exact_mod_cast hp
        have hq' : 0 < ((excess W W' q : ℚ) : K) := by exact_mod_cast hq
        have hs : 0 < ((excess W W' q : ℚ) : K) - excess W W' p := by linarith
        have e := ofRat_crossing (K := K) hp hq
        have e' : (ofRat (crossing W W' p q) : ℕ → K) = (((excess W W' q : ℚ) : K) - excess W W' p)⁻¹ •
            (((excess W W' q : ℚ) : K) • ofRat p + (-((excess W W' p : ℚ) : K)) • ofRat q) := by
          rw [← e, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
        constructor
        · have := (((Combo.point (K := K) hpV).smul hq'.le).add ((Combo.point (K := K) hqV).smul (neg_nonneg.mpr hp'))).smul (inv_nonneg.mpr hs.le)
          rw [← e'] at this
          convert this using 1
          field_simp
          ring
        · have h := congrArg (excess W W') e
          have l := fun (a b : K) (x y : ℕ → K) => by
            simpa using excess_sum W W' (univ : Finset (Fin 2)) ![a, b] ![x, y]
          have l1 := l (((excess W W' q : ℚ) : K) - excess W W' p) 0 (ofRat (crossing W W' p q)) 0
          rw [l, excess_ofRat, excess_ofRat] at h
          simp only [zero_smul, add_zero, zero_mul] at l1
          rw [l1] at h
          have : (((excess W W' q : ℚ) : K) - excess W W' p) * excess W W' (ofRat (crossing W W' p q) : ℕ → K) = 0 := by rw [h]; ring
          exact ((mul_eq_zero.mp this).resolve_left hs.ne').le
    subst h2
    constructor
    · have := Combo.sum (cut W W' V) fun v hv => (key v hv).1.smul (h0 v hv)
      simpa [h1] using this
    · rw [excess_sum]
      exact sum_nonpos fun v hv => mul_nonpos_of_nonneg_of_nonpos (h0 v hv) (key v hv).2
  · rintro ⟨⟨c, h0, h1, h2⟩, hle⟩
    let d : (ℕ → ℚ) → K := fun v => ((excess W W' v : ℚ) : K)
    have hdN : ∀ v ∈ N, d v ≤ 0 := fun v hv => by simp only [d]; exact_mod_cast (mem_filter.mp hv).2
    have hdP : ∀ v ∈ P, 0 < d v := fun v hv => by simp only [d]; exact_mod_cast (mem_filter.mp hv).2
    have hcN : ∀ v ∈ N, 0 ≤ c v := fun v hv => h0 v (mem_filter.mp hv).1
    have hcP : ∀ v ∈ P, 0 ≤ c v := fun v hv => h0 v (mem_filter.mp hv).1
    have inN : ∀ v ∈ N, Combo (cut W W' V) (1 : K) (ofRat v) := fun v hv => Combo.point (by rw [hcut]; exact mem_union_left _ hv)
    set A := ∑ v ∈ P, c v * d v with hA
    set B := ∑ v ∈ N, c v * (-d v) with hB
    have hAB : A ≤ B := by
      rw [← h2, excess_sum, split] at hle
      simp only [excess_ofRat] at hle
      have : ∑ v ∈ N, c v * ((excess W W' v : ℚ) : K) = -B := by rw [hB, ← sum_neg_distrib]; exact sum_congr rfl fun v _ => by simp only [d]; ring
      rw [this] at hle
      linarith
    have hA0 : 0 ≤ A := sum_nonneg fun v hv => mul_nonneg (hcP v hv) (hdP v hv).le
    rcases hA0.eq_or_lt with hz | hpos
    · have hcz : ∀ v ∈ P, c v = 0 := fun v hv => by
        have := (sum_eq_zero_iff_of_nonneg fun v hv => mul_nonneg (hcP v hv) (hdP v hv).le).mp hz.symm v hv
        exact (mul_eq_zero.mp this).resolve_right (hdP v hv).ne'
      rw [split, sum_eq_zero hcz, add_zero] at h1
      rw [split, sum_eq_zero (s := P) fun v hv => by rw [hcz v hv, zero_smul], add_zero] at h2
      have := Combo.sum N fun v hv => (inN v hv).smul (hcN v hv)
      simpa [h1, h2] using this
    · have hBpos : 0 < B := hpos.trans_le hAB
      have c1 := Combo.sum N fun v hv => (inN v hv).smul (mul_nonneg (hcN v hv) (sub_nonneg.mpr ((div_le_one hBpos).mpr hAB)))
      have c2 := Combo.sum (N ×ˢ P) (V := cut W W' V) (s := fun x => c x.1 * c x.2 / B * (d x.2 - d x.1) * 1)
        (u := fun x => (c x.1 * c x.2 / B * (d x.2 - d x.1)) • (ofRat (crossing W W' x.1 x.2) : ℕ → K)) fun x hx => by
          obtain ⟨hp, hq⟩ := mem_product.mp hx
          refine Combo.smul (mul_nonneg (div_nonneg (mul_nonneg (hcN _ hp) (hcP _ hq)) hBpos.le) ?_) (Combo.point ?_)
          · have := hdN _ hp; have := hdP _ hq; linarith
          · rw [hcut]; exact mem_union_right _ (mem_image_of_mem (fun x : (ℕ → ℚ) × (ℕ → ℚ) => crossing W W' x.1 x.2) hx)
      have hsum : ∀ {M : Type _} [AddCommGroup M] [Module K M] (f : (ℕ → ℚ) → M),
          ∑ x ∈ N ×ˢ P, (c x.1 * c x.2 / B) • (d x.2 • f x.1 + (-d x.1) • f x.2) =
            (A / B) • ∑ v ∈ N, c v • f v + ∑ v ∈ P, c v • f v := by
        intro M _ _ f
        simp only [smul_add, sum_add_distrib, smul_smul]
        congr 1
        · rw [sum_product, smul_sum]
          refine sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_smul (f := fun q => c p * c q / B * d q) (x := f p), smul_smul, hA, div_eq_mul_inv, sum_mul, sum_mul]
          congr 1
          exact sum_congr rfl fun q _ => by ring
        · rw [sum_product_right]
          refine sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_smul (f := fun p => c p * c q / B * -d p) (x := f q)]
          congr 1
          calc ∑ p ∈ N, c p * c q / B * -d p = c q / B * B := by
                rw [hB, mul_sum]; exact sum_congr rfl fun p _ => by ring
            _ = c q := by field_simp
      have := c1.add c2
      convert this using 1
      · have h := hsum (fun _ => (1 : K))
        simp only [smul_eq_mul, mul_one] at h ⊢
        have h' : ∑ x ∈ N ×ˢ P, c x.1 * c x.2 / B * (d x.2 - d x.1) = A / B * ∑ v ∈ N, c v + ∑ v ∈ P, c v := by
          rw [← h]; exact sum_congr rfl fun x _ => by ring
        rw [split] at h1
        have h'' : ∑ v ∈ N, c v * (1 - A / B) = (∑ v ∈ N, c v) * (1 - A / B) := (sum_mul ..).symm
        rw [h', h'']
        linear_combination -h1
      · have h := hsum (fun v => (ofRat v : ℕ → K))
        have h' : ∑ x ∈ N ×ˢ P, (c x.1 * c x.2 / B * (d x.2 - d x.1)) • (ofRat (crossing W W' x.1 x.2) : ℕ → K) =
            (A / B) • ∑ v ∈ N, c v • (ofRat v : ℕ → K) + ∑ v ∈ P, c v • (ofRat v : ℕ → K) := by
          rw [← h]
          refine sum_congr rfl fun x hx => ?_
          obtain ⟨hp, hq⟩ := mem_product.mp hx
          rw [mul_smul, ofRat_crossing (mem_filter.mp hp).2 (mem_filter.mp hq).2]
        rw [h', ← h2, split, smul_sum, ← add_assoc, ← sum_add_distrib]
        congr 1
        exact sum_congr rfl fun v _ => by rw [smul_smul, ← add_smul]; congr 1; ring

/-- Points of the cell of `W`: no fault of the list is lighter. -/
noncomputable def cell (W : Finset ℕ) (Ws : List (Finset ℕ)) (V : Finset (ℕ → ℚ)) : Finset (ℕ → ℚ) := Ws.foldr (cut W) V

theorem mem_cell {W : Finset ℕ} {V : Finset (ℕ → ℚ)} {u : ℕ → K} : ∀ {Ws : List (Finset ℕ)},
    u ∈ polytope (cell W Ws V) ↔ u ∈ polytope V ∧ ∀ W' ∈ Ws, ucost u W ≤ ucost u W'
  | [] => by simp [cell]
  | W' :: Ws => by
    have := mem_cell (W := W) (V := V) (u := u) (Ws := Ws)
    simp only [cell, List.foldr_cons] at this ⊢
    rw [mem_cut, this, excess, sub_nonpos]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-! ## The theorem -/

/-- `W` is in the predicted class and wins at every listed point, by at least `η`. -/
def WinsAt (D : SDem) (fired pred : List ℕ) (V : Finset (ℕ → ℚ)) (W : Finset ℕ) (η : ℚ) : Prop :=
  Explains D fired W ∧ Agrees D pred W ∧ ∀ v ∈ V, ∀ F, Explains D fired F → ¬ Agrees D pred F → η ≤ ucost v F - ucost v W

/-- A fault that wins at the points of a cell wins in the whole cell, by the same margin. -/
theorem WinsAt.everywhere {D : SDem} {fired pred : List ℕ} {V : Finset (ℕ → ℚ)} {W : Finset ℕ} {η : ℚ} (h : WinsAt D fired pred V W η)
    {u : ℕ → K} (hu : u ∈ polytope V) {F : Finset ℕ} (hF : Explains D fired F) (hne : ¬ Agrees D pred F) :
    (η : K) ≤ ucost u F - ucost u W := by
  obtain ⟨c, h0, h1, rfl⟩ := mem_polytope.mp hu
  change _ ≤ excess F W _
  rw [excess_sum, ← one_mul (η : K), ← h1, sum_mul]
  refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (h0 v hv)
  rw [excess_ofRat]
  exact_mod_cast h.2.2 v hv F hF hne

/-- **Finite cover by rational cells.** Let the predicted class explain the shot. The decision holds on a polytope with rational vertices
if and only if the polytope is the union of finitely many polytopes with rational vertices, each with one fault of the predicted class that
wins at all vertices, with a positive rational margin. The weights range over any ordered field, such as the reals. -/
theorem cell_cover_iff {D : SDem} {fired pred : List ℕ} {V : Finset (ℕ → ℚ)} (hin : ∃ W, Explains D fired W ∧ Agrees D pred W) :
    HoldsOn D fired pred (polytope V : Set (ℕ → K)) ↔
      ∃ cells : List (Finset (ℕ → ℚ) × Finset ℕ), (polytope V : Set (ℕ → K)) = ⋃ c ∈ cells, polytope c.1 ∧
        ∀ c ∈ cells, ∃ η : ℚ, 0 < η ∧ WinsAt D fired pred c.1 c.2 η := by
  classical
  constructor
  swap
  · rintro ⟨cells, hU, hw⟩ u hu
    rw [hU] at hu
    obtain ⟨c, hc, hu⟩ := Set.mem_iUnion₂.mp hu
    obtain ⟨η, hη, h⟩ := hw c hc
    exact ⟨η, by exact_mod_cast hη, fun F hF hne => ⟨c.2, h.1, h.2.1, h.everywhere hu hF hne⟩⟩
  intro hold
  let all := (range D.cols.size).powerset
  let I := all.filter fun W => Explains D fired W ∧ Agrees D pred W
  let O := all.filter fun F => Explains D fired F ∧ ¬ Agrees D pred F
  have hall : ∀ F, Explains D fired F → F ∈ all := fun F hF => mem_powerset.mpr fun j hj => mem_range.mpr (hF.1 j hj)
  have hI : ∀ W, W ∈ I.toList ↔ Explains D fired W ∧ Agrees D pred W := fun W => by
    rw [mem_toList]
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hall W h.1, h⟩⟩
  refine ⟨I.toList.map fun W => (cell W I.toList V, W), ?_, ?_⟩
  · ext u
    simp only [Set.mem_iUnion, List.mem_map, exists_prop]
    constructor
    · intro hu
      obtain ⟨W₀, hW₀⟩ := hin
      obtain ⟨W, hW, hmin⟩ := I.exists_min_image (ucost u) ⟨W₀, mem_toList.mp ((hI W₀).mpr hW₀)⟩
      exact ⟨_, ⟨W, mem_toList.mpr hW, rfl⟩, mem_cell.mpr ⟨hu, fun W' hW' => hmin W' (mem_toList.mp hW')⟩⟩
    · rintro ⟨_, ⟨W, _, rfl⟩, hu⟩
      exact (mem_cell.mp hu).1
  · rintro _ hc
    obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hc
    have hpos : ∀ x ∈ cell W I.toList V ×ˢ O, 0 < ucost x.1 x.2 - ucost x.1 W := by
      intro x hx
      obtain ⟨hv, hF⟩ := mem_product.mp hx
      obtain ⟨_, hF, hne⟩ := mem_filter.mp hF
      have hu : (ofRat x.1 : ℕ → K) ∈ polytope (cell W I.toList V) := mem_polytope.mpr (Combo.point hv)
      obtain ⟨hu, hmin⟩ := mem_cell.mp hu
      obtain ⟨m, hm, h⟩ := hold _ hu
      obtain ⟨W', h1, h2, h3⟩ := h x.2 hF hne
      have := hmin W' ((hI W').mpr ⟨h1, h2⟩)
      have : (0 : K) < ucost (ofRat x.1) x.2 - ucost (ofRat x.1) W := by linarith
      rw [ucost_ofRat, ucost_ofRat] at this
      exact_mod_cast this
    have hO : ∀ v ∈ cell W I.toList V, ∀ F, Explains D fired F → ¬ Agrees D pred F → (v, F) ∈ cell W I.toList V ×ˢ O :=
      fun v hv F hF hne => mem_product.mpr ⟨hv, mem_filter.mpr ⟨hall F hF, hF, hne⟩⟩
    obtain ⟨h1, h2⟩ := (hI W).mp hW
    by_cases hS : (cell W I.toList V ×ˢ O).Nonempty
    · obtain ⟨x, hx, hmin⟩ := exists_min_image _ (fun x => ucost x.1 x.2 - ucost x.1 W) hS
      exact ⟨_, hpos x hx, h1, h2, fun v hv F hF hne => hmin (v, F) (hO v hv F hF hne)⟩
    · exact ⟨1, one_pos, h1, h2, fun v hv F hF hne => absurd ⟨_, hO v hv F hF hne⟩ hS⟩

/-! ## Certificates at the vertices -/

/-- `D` with the weights `q * v`, for a common denominator `q`. -/
def scaled (D : SDem) (q : ℕ) (v : ℕ → ℚ) : SDem :=
  comb D { D with cols := (Array.range D.cols.size).map fun j => ⟨[], (q * v j).num.toNat⟩ } 0 1

/-- `q` clears the denominators of `v`. -/
def Clears (D : SDem) (q : ℕ) (v : ℕ → ℚ) : Prop := 0 < q ∧ ∀ j < D.cols.size, (((scaled D q v).col j).w : ℚ) = q * v j

theorem exists_clears {D : SDem} {v : ℕ → ℚ} (hv : ∀ j < D.cols.size, 0 ≤ v j) : ∃ q, Clears D q v := by
  refine ⟨∏ j ∈ range D.cols.size, (v j).den, prod_pos fun j _ => (v j).den_pos, fun j hj => ?_⟩
  set q := ∏ j ∈ range D.cols.size, (v j).den
  obtain ⟨r, hr⟩ : (v j).den ∣ q := dvd_prod_of_mem _ (mem_range.mpr hj)
  have e : (q : ℚ) * v j = ((r * (v j).num.toNat : ℕ) : ℚ) := by
    have h1 : ((v j).num.toNat : ℚ) = (v j).num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hv j hj))
    have h2 : (v j) * (v j).den = (v j).num := Rat.mul_den_eq_num _
    rw [hr]; push_cast; rw [h1, ← h2]; ring
  have hw : ((SDem.col { D with cols := (Array.range D.cols.size).map fun j => ⟨[], (q * v j).num.toNat⟩ } j).w) = (q * v j).num.toNat := by
    simp [SDem.col, Array.getD, hj]
  rw [scaled, comb_col _ _ _ _ hj]
  simp only [hw]
  rw [e, Rat.num_natCast, Int.toNat_natCast]
  simp

theorem cornerVal_scaled {D : SDem} {q : ℕ} {v : ℕ → ℚ} (hq : Clears D q v) {F W : Finset ℕ} (hF : ∀ j ∈ F, j < D.cols.size)
    (hW : ∀ j ∈ W, j < D.cols.size) : (cornerVal (scaled D q v) (scaled D q v) F W : ℚ) = q * (ucost v F - ucost v W) := by
  rw [ucost_sub, cornerVal, mul_sub, mul_sum, mul_sum]
  push_cast
  congr 1
  · exact sum_congr rfl fun j hj => hq.2 j (hF j (mem_filter.mp hj).1)
  · exact sum_congr rfl fun j hj => hq.2 j (hW j (mem_filter.mp hj).1)

/-- If one fault `W` beats everything outside, some tree with `W` at every leaf is accepted. -/
theorem checkBranch_single {lo hi : SDem} {fired pred : List ℕ} {gap : ℕ} (big : ℕ) (adj : Array (List ℕ)) {W : Finset ℕ}
    (hWe : Explains lo fired W) (hWa : Agrees lo pred W)
    (hset : ∀ G, Explains lo fired G → ¬ Agrees lo pred G → (gap : ℤ) ≤ cornerVal lo hi G W) :
    ∀ i ≤ lo.cols.size, ∀ A R : List ℕ, (∀ j < lo.cols.size, i ≤ j → j ∈ A ∨ j ∈ R) → (∀ j ∈ A, i ≤ j) → (∀ j ∈ R, i ≤ j) →
      ∃ t, checkBranch lo hi adj fired pred big gap t A R = true ∧ ∀ w ∈ t.witnesses, w = W.toList := by
  intro i
  induction i with
  | zero =>
    intro _ A R hall _ _
    refine ⟨.done W.toList, ?_, by simp [BTree.witnesses]⟩
    have hn : ((List.range lo.cols.size).filter A.contains).Nodup := List.nodup_range.filter _
    set F := (List.range lo.cols.size).filter A.contains with hF
    have hb : ∀ j ∈ F.toFinset, j < lo.cols.size := fun j hj => by
      simp only [hF, List.mem_toFinset, List.mem_filter, List.mem_range] at hj; exact hj.1
    have hWl : W.toList.toFinset = W := toList_toFinset W
    have hin : insideB lo fired pred W.toList = true := insideB_iff.mpr ⟨W.nodup_toList, by rwa [hWl], by rwa [hWl]⟩
    have hdec : ∀ j < lo.cols.size, j ∈ A ∨ j ∈ R := fun j hj => hall j hj (Nat.zero_le _)
    by_cases h1 : matchesOn lo F 0 lo.m fired = true
    · by_cases h2 : matchesOn lo F lo.m lo.k pred = true
      · simp only [checkBranch, ← hF, h2, Bool.or_true, Bool.true_or, Bool.and_true]
        simpa using hdec
      · have hv := hset F.toFinset ⟨hb, by simpa using (matchesOn_iff hn _ _ _).mp h1⟩ (fun h => h2 ((matchesOn_iff hn _ _ _).mpr h))
        rw [← hWl, cornerVal_eq hb fun j hj => hWe.1 j (mem_toList.mp hj)] at hv
        have hle : costL (corner lo hi W.toList) W.toList + gap ≤ costL (corner lo hi W.toList) F := by
          rw [costL_eq W.nodup_toList, costL_eq hn]; omega
        simp only [checkBranch, ← hF, hin, hle, decide_true, Bool.and_true, Bool.or_true]
        simpa using hdec
    · simp only [checkBranch, ← hF, h1, Bool.not_false, Bool.true_or, Bool.and_true]
      simpa using hdec
  | succ i ih =>
    intro hi' A R hall hA hR
    have hnA : i ∉ A := fun h => by have := hA i h; omega
    have hnR : i ∉ R := fun h => by have := hR i h; omega
    have key : ∀ j < lo.cols.size, i ≤ j → j = i ∨ j ∈ A ∨ j ∈ R := fun j hj hij => by
      rcases Nat.eq_or_lt_of_le hij with h | h
      · exact .inl h.symm
      · exact .inr (hall j hj h)
    obtain ⟨t, ht, hw⟩ := ih (by omega) (i :: A) R (fun j hj hij => by have := key j hj hij; simp only [List.mem_cons]; tauto)
      (by simpa using fun j hj => Nat.le_of_succ_le (hA j hj)) (fun j hj => Nat.le_of_succ_le (hR j hj))
    obtain ⟨t', ht', hw'⟩ := ih (by omega) A (i :: R) (fun j hj hij => by have := key j hj hij; simp only [List.mem_cons]; tauto)
      (fun j hj => Nat.le_of_succ_le (hA j hj)) (by simpa using fun j hj => Nat.le_of_succ_le (hR j hj))
    refine ⟨.split i t t', by simp [checkBranch, ht, ht', hnA, hnR, Nat.lt_of_succ_le hi'], fun w hm => ?_⟩
    exact (List.mem_append.mp hm).elim (hw w) (hw' w)

/-- The tree `t` proves at the vertex `v` that `W` wins there: it is accepted for the box that contains only `q * v`, with margin 1, and has
`W` at every leaf. -/
def VertexCert (D : SDem) (fired pred : List ℕ) (v : ℕ → ℚ) (W : Finset ℕ) (q : ℕ) (t : BTree) : Prop :=
  Clears D q v ∧ branchVerdict (scaled D q v) (scaled D q v) fired pred 1 t = true ∧ ∀ w ∈ t.witnesses, w.toFinset = W

theorem scaled_wf {D : SDem} (hD : D.wf = true) (q : ℕ) (v : ℕ → ℚ) : (scaled D q v).wf = true := comb_wf D _ 0 1 hD

theorem scaled_explains {D : SDem} {q : ℕ} {v : ℕ → ℚ} {fired : List ℕ} {F : Finset ℕ} : Explains (scaled D q v) fired F ↔ Explains D fired F := by
  rw [scaled, comb_explains]

theorem scaled_agrees {D : SDem} {q : ℕ} {v : ℕ → ℚ} {pred : List ℕ} {F : Finset ℕ} : Agrees (scaled D q v) pred F ↔ Agrees D pred F := by
  rw [scaled, comb_agrees]

theorem isBox_self (D : SDem) : isBox D D = true := by simp [isBox]

/-- A vertex decision with a winner has a certificate. -/
theorem WinsAt.vertexCert {D : SDem} (hD : D.wf = true) {fired pred : List ℕ} {V : Finset (ℕ → ℚ)} {W : Finset ℕ} {η : ℚ} (hη : 0 < η)
    (h : WinsAt D fired pred V W η) {v : ℕ → ℚ} (hv : v ∈ V) (h0 : ∀ j < D.cols.size, 0 ≤ v j) : ∃ q t, VertexCert D fired pred v W q t := by
  obtain ⟨q, hq⟩ := exists_clears h0
  obtain ⟨t, ht, hw⟩ := checkBranch_single (lo := scaled D q v) (hi := scaled D q v) (fired := fired) (pred := pred) (gap := 1)
    (bigWeight (scaled D q v)) (scaled D q v).adj (scaled_explains.mpr h.1) (scaled_agrees.mpr h.2.1)
    (fun G hG hne => by
      have hG' := scaled_explains.mp hG
      have h1 := h.2.2 v hv G hG' fun ha => hne (scaled_agrees.mpr ha)
      have h2 := cornerVal_scaled hq hG'.1 h.1.1
      have h3 : (0 : ℚ) < cornerVal (scaled D q v) (scaled D q v) G W := by
        rw [h2]; exact mul_pos (by exact_mod_cast hq.1) (by linarith)
      have : 0 < cornerVal (scaled D q v) (scaled D q v) G W := by exact_mod_cast h3
      push_cast; omega)
    (scaled D q v).cols.size le_rfl [] [] (fun j hj hij => absurd hj (by omega)) (by simp) (by simp)
  exact ⟨q, t, hq, by simp [branchVerdict, branchVerdictWith, scaled_wf hD, isBox_self, ht], fun w hm => by rw [hw w hm, toList_toFinset]⟩

/-- A certificate at a vertex proves that its witness wins there. -/
theorem VertexCert.wins {D : SDem} {fired pred : List ℕ} {v : ℕ → ℚ} {W : Finset ℕ} {q : ℕ} {t : BTree}
    (h : VertexCert D fired pred v W q t) {F : Finset ℕ} (hF : Explains D fired F) (hne : ¬ Agrees D pred F) :
    0 < ucost v F - ucost v W := by
  obtain ⟨hq, ht, hw⟩ := h
  simp only [branchVerdict, branchVerdictWith, Bool.and_eq_true] at ht
  obtain ⟨w, hm, h1, _, h3⟩ := checkBranch_sound ht.1.1 t [] [] List.nodup_nil ht.2.2 F (scaled_explains.mpr hF)
    (fun ha => hne (scaled_agrees.mp ha)) (by simp) (by simp)
  rw [hw w hm] at h1 h3
  have h4 := cornerVal_scaled hq hF.1 (scaled_explains.mp h1).1
  have h5 : (1 : ℚ) ≤ cornerVal (scaled D q v) (scaled D q v) F W := by exact_mod_cast h3
  rw [h4] at h5
  by_contra hle
  have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℚ) q) (not_lt.mp hle)
  linarith

/-- **Finite cover with certificates.** For a polytope with rational nonnegative vertices: the decision holds on it if and only if it is the
union of finitely many such polytopes, each with one fault `W` of the predicted class, such that at every vertex of every cell the program
accepts a tree that has `W` at all its leaves. -/
theorem cell_certificates_iff {D : SDem} (hD : D.wf = true) {fired pred : List ℕ} {V : Finset (ℕ → ℚ)}
    (hin : ∃ W, Explains D fired W ∧ Agrees D pred W) (hV : ∀ v ∈ V, ∀ j < D.cols.size, 0 ≤ v j) :
    HoldsOn D fired pred (polytope V : Set (ℕ → K)) ↔
      ∃ cells : List (Finset (ℕ → ℚ) × Finset ℕ), (polytope V : Set (ℕ → K)) = ⋃ c ∈ cells, polytope c.1 ∧
        ∀ c ∈ cells, Explains D fired c.2 ∧ Agrees D pred c.2 ∧ ∀ v ∈ c.1, ∃ q t, VertexCert D fired pred v c.2 q t := by
  classical
  rw [cell_cover_iff hin]
  refine exists_congr fun cells => and_congr_right fun hU => forall₂_congr fun c hc => ?_
  constructor
  · rintro ⟨η, hη, h⟩
    refine ⟨h.1, h.2.1, fun v hv => h.vertexCert hD hη hv fun j hj => ?_⟩
    have hv' : (ofRat v : ℕ → K) ∈ polytope V := by
      rw [hU]; exact Set.mem_iUnion₂.mpr ⟨c, hc, mem_polytope.mpr (Combo.point hv)⟩
    obtain ⟨a, h0, _, h2⟩ := mem_polytope.mp hv'
    have h3 := congrFun h2 j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofRat] at h3
    have : (0 : K) ≤ (v j : K) := by
      rw [← h3]; exact sum_nonneg fun x hx => mul_nonneg (h0 x hx) (by exact_mod_cast hV x hx j hj)
    exact_mod_cast this
  · rintro ⟨h1, h2, h⟩
    let O := (range D.cols.size).powerset.filter fun F => Explains D fired F ∧ ¬ Agrees D pred F
    have hO : ∀ v ∈ c.1, ∀ F, Explains D fired F → ¬ Agrees D pred F → (v, F) ∈ c.1 ×ˢ O := fun v hv F hF hne =>
      mem_product.mpr ⟨hv, mem_filter.mpr ⟨mem_powerset.mpr fun j hj => mem_range.mpr (hF.1 j hj), hF, hne⟩⟩
    by_cases hS : (c.1 ×ˢ O).Nonempty
    · obtain ⟨x, hx, hmin⟩ := exists_min_image _ (fun x => ucost x.1 x.2 - ucost x.1 c.2) hS
      obtain ⟨hx1, hx2⟩ := mem_product.mp hx
      obtain ⟨q, t, ht⟩ := h x.1 hx1
      obtain ⟨hF, hne⟩ := (mem_filter.mp hx2).2
      exact ⟨_, ht.wins hF hne, h1, h2, fun v hv F hF hne => hmin (v, F) (hO v hv F hF hne)⟩
    · exact ⟨1, one_pos, h1, h2, fun v hv F hF hne => absurd ⟨_, hO v hv F hF hne⟩ hS⟩

/-! ## The chain of margins -/

omit [IsStrictOrderedRing K] in
/-- **The chain of margins.** `I` and `O` are finite non-empty sets of faults and `b F W` is the greatest lower bound of `u(F) - u(W)`
over the set `U`. Then the bound of the best single witness is at most the bound with one witness for each `F`, and this is at most the
margin at every member of `U`. -/
theorem margin_chain {I O : Finset (Finset ℕ)} (hI : I.Nonempty) (hO : O.Nonempty) {U : Set (ℕ → K)} {b : Finset ℕ → Finset ℕ → K}
    (hb : ∀ F ∈ O, ∀ W ∈ I, IsGLB ((fun u => ucost u F - ucost u W) '' U) (b F W)) :
    I.sup' hI (fun W => O.inf' hO fun F => b F W) ≤ O.inf' hO (fun F => I.sup' hI fun W => b F W) ∧
      ∀ u ∈ U, O.inf' hO (fun F => I.sup' hI fun W => b F W) ≤ O.inf' hO (fun F => I.sup' hI fun W => ucost u F - ucost u W) := by
  constructor
  · exact sup'_le _ _ fun W hW => le_inf' _ _ fun F hF => (inf'_le _ hF).trans (le_sup' (b F) hW)
  · exact fun u hu => le_inf' _ _ fun F hF => (inf'_le _ hF).trans
      (sup'_le _ _ fun W hW => ((hb F hF W hW).1 ⟨u, hu, rfl⟩).trans (le_sup' (fun W => ucost u F - ucost u W) hW))

/-- The value in the middle of the chain at one `u` is the difference of the two class minima. -/
theorem margin_eq {I O : Finset (Finset ℕ)} (hI : I.Nonempty) (hO : O.Nonempty) (u : ℕ → K) :
    O.inf' hO (fun F => I.sup' hI fun W => ucost u F - ucost u W) = O.inf' hO (ucost u) - I.inf' hI (ucost u) := by
  obtain ⟨F, hF, eF⟩ := O.exists_mem_eq_inf' hO (ucost u)
  obtain ⟨W, hW, eW⟩ := I.exists_mem_eq_inf' hI (ucost u)
  apply le_antisymm
  · refine (inf'_le _ hF).trans (sup'_le _ _ fun W' hW' => ?_)
    rw [eF]
    exact sub_le_sub_left (inf'_le _ hW') _
  · refine le_inf' _ _ fun F' hF' => le_trans ?_ (le_sup' (fun W => ucost u F' - ucost u W) hW)
    rw [eW]
    exact sub_le_sub_right (inf'_le _ hF') _

end QecCert.Plain
