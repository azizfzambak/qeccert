import QecCert.Spec
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-!
# From integer weights to real weights

`K` is any linearly ordered field, for instance `ℝ`. `u j` is the true weight and `w j` the integer
weight, worth `δ` per unit, with `δ * w j ≤ u j ≤ δ * w j + ε`. The checker stores doubled weights
`w j = 2 * ⌊u j / step⌋`, so there `δ = step / 2` and `ε = step`.
The rounding hypothesis is produced by a pre-processing step that is trusted.
-/

namespace QecCert
open Matrix

variable {m n k : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Weight of a fault set for weights in `K`. -/
def rweight (u : Fin n → K) (e : Fin n → ZMod 2) : K := ∑ j, if e j = 1 then u j else 0

/-- `w` rounds `u` down: `w j` units of size `δ`, with error at most `ε`. -/
structure RoundsDown (w : Fin n → ℕ) (u : Fin n → K) (δ ε : K) : Prop where
  pos : 0 < δ
  lo : ∀ j, δ * w j ≤ u j
  hi : ∀ j, u j ≤ δ * w j + ε

variable {w : Fin n → ℕ} {u : Fin n → K} {δ ε : K}

theorem RoundsDown.lower (h : RoundsDown w u δ ε) (e : Fin n → ZMod 2) :
    δ * weight w e ≤ rweight u e := by
  unfold weight rweight
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases he : e j = 1 <;> simp [he, h.lo j]

theorem RoundsDown.upper (h : RoundsDown w u δ ε) (e : Fin n → ZMod 2) :
    rweight u e ≤ δ * weight w e + faults e * ε := by
  unfold weight rweight faults
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases he : e j = 1 <;> simp [he, h.hi j]

variable {D : DEM m n k} {s : Fin m → ZMod 2} {lhat : Fin k → ZMod 2} {Γ : ℕ}

/-- Radius: carries over unchanged. -/
theorem radius_transfer (h : RoundsDown D.w u δ ε) (hr : IsRadius D s lhat Γ)
    {f : Fin n → ZMod 2} (hf : Consistent D s f) (hw : rweight u f < δ * Γ) :
    D.L *ᵥ f = lhat := by
  refine hr f hf ?_
  have h1 := (h.lower f).trans_lt hw
  exact_mod_cast lt_of_mul_lt_mul_left h1 h.pos.le

/-- Correct: with the proviso, every fault outside the class is heavier than the witness by at
least the reduced gap. -/
theorem correct_transfer (h : RoundsDown D.w u δ ε) (hr : IsRadius D s lhat Γ)
    {e f : Fin n → ZMod 2} (hf : Consistent D s f) (hne : D.L *ᵥ f ≠ lhat) :
    rweight u e + (δ * Γ - δ * weight D.w e - faults e * ε) ≤ rweight u f := by
  have h1 : δ * Γ ≤ rweight u f := by
    by_contra hc
    exact hne (radius_transfer h hr hf (not_le.mp hc))
  have h2 := h.upper e
  linarith

/-- Witness-optimal: near-optimal only. -/
theorem optimal_transfer (h : RoundsDown D.w u δ ε) {e f : Fin n → ZMod 2}
    (hopt : weight D.w e ≤ weight D.w f) : rweight u e - rweight u f ≤ faults e * ε := by
  have h1 := h.upper e
  have h2 := h.lower f
  have h3 : δ * (weight D.w e : K) ≤ δ * weight D.w f :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hopt) h.pos.le
  linarith

/-- Wrong: with the proviso, the counter-witness beats every fault of the reported class. -/
theorem wrong_transfer (h : RoundsDown D.w u δ ε) {Λ : ℕ} {e' f : Fin n → ZMod 2}
    (hprov : δ * weight D.w e' + faults e' * ε < δ * Λ) (hΛ : Λ ≤ weight D.w f) :
    rweight u e' < rweight u f := by
  have h1 := h.upper e'
  have h2 := h.lower f
  have h3 : δ * (Λ : K) ≤ δ * weight D.w f :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hΛ) h.pos.le
  linarith

end QecCert
