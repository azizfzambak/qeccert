import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# A theorem of the alternative

Farkas' lemma for linear forms over an ordered field, by the elimination argument of Bartl, and the form of it that is needed for
certificates over cones of models: with whole numbers as multipliers.
-/

namespace QecCert.Farkas
open Finset

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V] [Module K V]

/-- Either `b` is a nonnegative combination of the forms `A i`, or some `x` has `A i x ≤ 0` for all `i` and `0 < b x`. -/
theorem farkas : ∀ (m : ℕ) (A : Fin m → V →ₗ[K] K) (b : V →ₗ[K] K),
    (∃ c : Fin m → K, (∀ i, 0 ≤ c i) ∧ b = ∑ i, c i • A i) ∨ ∃ x, (∀ i, A i x ≤ 0) ∧ 0 < b x := by
  intro m
  induction m with
  | zero =>
    intro A b
    by_cases h : ∃ x, 0 < b x
    · obtain ⟨x, hx⟩ := h; exact .inr ⟨x, fun i => i.elim0, hx⟩
    · refine .inl ⟨fun _ => 0, fun _ => le_rfl, LinearMap.ext fun x => ?_⟩
      push Not at h
      have h1 := h x; have h2 := h (-x)
      rw [map_neg] at h2
      simp; linarith
  | succ m ih =>
    intro A b
    rcases ih (fun i => A i.castSucc) b with ⟨c, hc, h⟩ | ⟨x, hx, hbx⟩
    · refine .inl ⟨Fin.snoc c 0, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hc]
      · rw [Fin.sum_univ_castSucc]; simp [h]
    by_cases hl : A (Fin.last m) x ≤ 0
    · exact .inr ⟨x, fun i => Fin.lastCases hl hx i, hbx⟩
    push Not at hl
    set p := A (Fin.last m) with hp
    -- scale `x` so that the last form is 1 there
    set z := (p x)⁻¹ • x with hz
    have hpz : p z = 1 := by rw [hz, map_smul, smul_eq_mul, inv_mul_cancel₀ hl.ne']
    have hAz : ∀ i : Fin m, A i.castSucc z ≤ 0 := fun i => by
      rw [hz, map_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hl.le) (hx i)
    have hbz : 0 < b z := by rw [hz, map_smul, smul_eq_mul]; exact mul_pos (inv_pos.mpr hl) hbx
    rcases ih (fun i => A i.castSucc - A i.castSucc z • p) (b - b z • p) with ⟨c, hc, h⟩ | ⟨y, hy, hby⟩
    · refine .inl ⟨Fin.snoc c (b z - ∑ i, c i * A i.castSucc z), fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Fin.snoc_last]
          have : ∑ i, c i * A i.castSucc z ≤ 0 := sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hc i) (hAz i)
          linarith
        · simp [hc]
      · rw [Fin.sum_univ_castSucc]
        refine LinearMap.ext fun v => ?_
        have := congrArg (fun f : V →ₗ[K] K => f v) h
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, mul_sub, sum_sub_distrib] at this
        simp only [Fin.snoc_castSucc, Fin.snoc_last, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, sub_mul,
          sum_mul, ← hp]
        have e : ∑ i, c i * (A i.castSucc z * p v) = ∑ i, c i * A i.castSucc z * p v := sum_congr rfl fun i _ => by ring
        rw [e] at this
        linarith
    · refine .inr ⟨y - p y • z, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [← hp, map_sub, map_smul, hpz]; simp
        · have := hy i
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
          rw [map_sub, map_smul, smul_eq_mul]; linarith
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hby
        rw [map_sub, map_smul, smul_eq_mul]; linarith

/-- The same for forms indexed by any finite type. -/
theorem farkas' {T : Type*} [Fintype T] (A : T → V →ₗ[K] K) (b : V →ₗ[K] K) :
    (∃ c : T → K, (∀ i, 0 ≤ c i) ∧ b = ∑ i, c i • A i) ∨ ∃ x, (∀ i, A i x ≤ 0) ∧ 0 < b x := by
  classical
  let e := Fintype.equivFin T
  rcases farkas _ (fun i => A (e.symm i)) b with ⟨c, hc, h⟩ | ⟨x, hx, hb⟩
  · refine .inl ⟨fun t => c (e t), fun t => hc _, ?_⟩
    rw [h]
    exact (Equiv.sum_comp e fun i => c i • A (e.symm i)).symm.trans (sum_congr rfl fun t _ => by simp)
  · exact .inr ⟨x, fun t => by simpa using hx (e t), hb⟩

/-- Nonnegative rationals become whole numbers after multiplication by one positive number. -/
theorem clear_denominators {T : Type*} [Fintype T] (c : T → ℚ) (hc : ∀ t, 0 ≤ c t) :
    ∃ (N : ℕ) (n : T → ℕ), 0 < N ∧ ∀ t, (n t : ℚ) = N * c t := by
  classical
  refine ⟨∏ t, (c t).den, fun t => (c t).num.toNat * ∏ s ∈ univ.erase t, (c s).den, prod_pos fun t _ => (c t).den_pos, fun t => ?_⟩
  rw [← mul_prod_erase univ _ (mem_univ t)]
  push_cast
  have h1 : (((c t).num.toNat : ℕ) : ℚ) = (c t).num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hc t))
  have h2 : ((c t).num : ℚ) = (c t).den * c t := by
    rw [mul_comm]; exact (Rat.mul_den_eq_num (c t)).symm
  rw [h1, h2]; ring

/-- **Alternative.** `a t i` is a table of whole numbers, and some rows `t` are strict. Either multipliers of the columns, whole numbers,
make every strict row positive and every other row nonnegative; or multipliers of the rows, whole numbers and not all zero on the
strict ones, make every column nonpositive. -/
theorem alternative {T I : Type*} [Fintype T] [Fintype I] (strict : T → Prop) [DecidablePred strict] (a : T → I → ℤ) :
    (∃ n : I → ℕ, ∀ t, (strict t → 0 < ∑ i, (n i : ℤ) * a t i) ∧ 0 ≤ ∑ i, (n i : ℤ) * a t i) ∨
      ∃ c : T → ℕ, (∃ t, strict t ∧ 0 < c t) ∧ ∀ i, ∑ t, (c t : ℤ) * a t i ≤ 0 := by
  classical
  -- unknowns: a multiplier for every column, and the common lower bound of the strict rows
  let col (i : I) : (I → ℚ) × ℚ →ₗ[ℚ] ℚ := (LinearMap.proj i).comp (LinearMap.fst ℚ (I → ℚ) ℚ)
  let s : (I → ℚ) × ℚ →ₗ[ℚ] ℚ := LinearMap.snd ℚ (I → ℚ) ℚ
  let row (t : T) : (I → ℚ) × ℚ →ₗ[ℚ] ℚ := ∑ i, (a t i : ℚ) • col i
  have hcol : ∀ i x, col i x = x.1 i := fun _ _ => rfl
  have hs : ∀ x, s x = x.2 := fun _ => rfl
  have hrow : ∀ t x, row t x = ∑ i, (a t i : ℚ) * x.1 i := fun t x => by
    simp only [row, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hcol]
  let A : I ⊕ T → (I → ℚ) × ℚ →ₗ[ℚ] ℚ := Sum.elim (fun i => -col i) fun t => (if strict t then s else 0) - row t
  rcases farkas' A s with ⟨c, hc, h⟩ | ⟨x, hx, hb⟩
  · right
    have at' : ∀ x : (I → ℚ) × ℚ, x.2 = -(∑ i, c (.inl i) * x.1 i) + ∑ t, c (.inr t) * ((if strict t then x.2 else 0) - ∑ i, (a t i : ℚ) * x.1 i) :=
      fun x => by
        have h' : s x = (∑ i, c i • A i) x := by rw [← h]
        rw [hs, LinearMap.sum_apply, Fintype.sum_sum_type] at h'
        refine h'.trans ?_
        rw [← sum_neg_distrib]
        congr 1
        · exact sum_congr rfl fun i _ => by
            simp only [A, Sum.elim_inl, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul, hcol, mul_neg]
        · refine sum_congr rfl fun t _ => ?_
          simp only [A, Sum.elim_inr, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hrow]
          split <;> simp only [hs, LinearMap.zero_apply]
    obtain ⟨N, n, hN, hn⟩ := clear_denominators (fun t => c (.inr t)) fun t => hc _
    refine ⟨n, ?_, fun i => ?_⟩
    · by_contra hno
      push Not at hno
      have h0 : ∀ t, strict t → c (.inr t) = 0 := fun t ht => by
        have h1 := hn t
        rw [Nat.le_zero.mp (hno t ht)] at h1
        have : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
        simpa [this] using h1.symm
      have := at' (0, 1)
      simp only [Pi.zero_apply, mul_zero, sum_const_zero, neg_zero, zero_add, sub_zero] at this
      rw [sum_eq_zero fun t _ => by
        by_cases ht : strict t
        · rw [h0 t ht, zero_mul]
        · rw [ite_eq_right ht, mul_zero]] at this
      exact one_ne_zero this
    · have := at' (Pi.single i 1, 0)
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, ite_self, zero_sub, mul_neg,
        sum_neg_distrib] at this
      have h1 := hc (.inl i)
      have h2 : ∑ t, (n t : ℚ) * a t i = N * ∑ t, c (.inr t) * a t i := by
        rw [mul_sum]; exact sum_congr rfl fun t _ => by rw [hn]; ring
      have h3 : ∑ t, (n t : ℚ) * a t i ≤ 0 := by
        rw [h2]; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) (by linarith)
      exact_mod_cast h3
  · left
    have hx1 : ∀ i, 0 ≤ x.1 i := fun i => by
      have := hx (.inl i); simp only [A, Sum.elim_inl, LinearMap.neg_apply, hcol] at this; linarith
    have hx2 : ∀ t, (if strict t then x.2 else 0) ≤ ∑ i, (a t i : ℚ) * x.1 i := fun t => by
      have := hx (.inr t)
      simp only [A, Sum.elim_inr, LinearMap.sub_apply, hrow] at this
      by_cases ht : strict t <;> simp only [ht, ite_true, ite_false, hs, LinearMap.zero_apply] at this ⊢ <;> linarith
    rw [hs] at hb
    obtain ⟨N, n, hN, hn⟩ := clear_denominators x.1 hx1
    have e : ∀ t, ((∑ i, (n i : ℤ) * a t i : ℤ) : ℚ) = N * ∑ i, (a t i : ℚ) * x.1 i := fun t => by
      push_cast; rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [hn]; ring
    have hN' : (0 : ℚ) < N := by exact_mod_cast hN
    refine ⟨n, fun t => ⟨fun ht => ?_, ?_⟩⟩
    · have h1 := hx2 t; rw [ite_eq_left ht] at h1
      have : (0 : ℚ) < ((∑ i, (n i : ℤ) * a t i : ℤ) : ℚ) := by rw [e]; exact mul_pos hN' (by linarith)
      exact_mod_cast this
    · have h1 : 0 ≤ ∑ i, (a t i : ℚ) * x.1 i := le_trans (by split <;> linarith) (hx2 t)
      have : (0 : ℚ) ≤ ((∑ i, (n i : ℤ) * a t i : ℤ) : ℚ) := by rw [e]; exact mul_nonneg hN'.le h1
      exact_mod_cast this

end QecCert.Farkas
