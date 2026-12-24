import QecCert.Sound
import QecCert.Quantize

/-!
# From a verdict to statements about the unrounded weights

`correct_sound` and `wrong_sound` composed with Lemma Q. The verdict carries the number of mechanisms
of its explicit fault, so whether it carries over is decided by the verdict's own numbers. The only
assumption left is `RoundsDown`: that the integer weights are the true ones rounded down.
-/

namespace QecCert
open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {D : SDem} {fired pred : List ℕ} {c : Cert} {u : Fin D.cols.size → K} {δ ε : K}

/-- `e` is a lightest consistent fault for the true weights `u`. -/
def IsRealLightest (D : SDem) (fired : List ℕ) (u : Fin D.cols.size → K)
    (e : Fin D.cols.size → ZMod 2) : Prop :=
  Consistent D.toDEM (vec D.m fired) e ∧
    ∀ f, Consistent D.toDEM (vec D.m fired) f → rweight u e ≤ rweight u f

/-- `correct`: some fault `e` of the reported class is lighter than every fault outside the class by at
least the reduced gap; with the flag it is within `size * ε` of the lightest fault. -/
theorem correct_real {Γ wHat size : ℕ} {opt : Bool}
    (h : verdict D fired pred c = .correct Γ wHat size opt) (hr : RoundsDown D.toDEM.w u δ ε) :
    ∃ e, Consistent D.toDEM (vec D.m fired) e ∧ D.toDEM.L *ᵥ e = vec D.k pred ∧
      (∀ f, Consistent D.toDEM (vec D.m fired) f → D.toDEM.L *ᵥ f ≠ vec D.k pred →
        rweight u e + (δ * Γ - δ * wHat - size * ε) ≤ rweight u f) ∧
      (opt = true → ∀ f, Consistent D.toDEM (vec D.m fired) f →
        rweight u e - rweight u f ≤ size * ε) := by
  obtain ⟨⟨e, he, hL, hw, hn⟩, _, hrad, hopt⟩ := correct_sound h
  refine ⟨e, he, hL, fun f hf hne => ?_, fun ho f hf => ?_⟩
  · have := correct_transfer hr hrad (e := e) hf hne
    rwa [hw, hn] at this
  · have := optimal_transfer hr (e := e) (f := f) (hw.le.trans (hopt ho f hf))
    rwa [hn] at this

/-- If the reduced gap is positive, every truly lightest fault lies in the reported class. -/
theorem correct_real_lightest {Γ wHat size : ℕ} {opt : Bool}
    (h : verdict D fired pred c = .correct Γ wHat size opt) (hr : RoundsDown D.toDEM.w u δ ε)
    (hpos : δ * wHat + size * ε < δ * Γ) {f : Fin D.cols.size → ZMod 2}
    (hf : IsRealLightest D fired u f) : D.toDEM.L *ᵥ f = vec D.k pred := by
  obtain ⟨e, he, _, hgap, _⟩ := correct_real h hr
  by_contra hne
  have h1 := hgap f hf.1 hne
  have h2 := hf.2 e he
  linarith

/-- `wrong`: some fault outside the reported class is lighter than every fault inside it by at least
the reduced margin. -/
theorem wrong_real {wPrime Λ size : ℕ}
    (h : verdict D fired pred c = .wrong wPrime Λ size) (hr : RoundsDown D.toDEM.w u δ ε) :
    ∃ e, Consistent D.toDEM (vec D.m fired) e ∧ D.toDEM.L *ᵥ e ≠ vec D.k pred ∧
      ∀ f, Consistent D.toDEM (vec D.m fired) f → D.toDEM.L *ᵥ f = vec D.k pred →
        rweight u e + (δ * Λ - δ * wPrime - size * ε) ≤ rweight u f := by
  obtain ⟨⟨e, he, hL, hw, hn⟩, _, hsame⟩ := wrong_sound h
  refine ⟨e, he, hL, fun f hf hLf => ?_⟩
  have h1 := hr.upper e
  have h2 := hr.lower f
  have h3 : δ * (Λ : K) ≤ δ * weight D.toDEM.w f :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hsame f hf hLf) hr.pos.le
  rw [hw, hn] at h1
  linarith

/-- If the reduced margin is positive, no truly lightest fault lies in the reported class. -/
theorem wrong_real_lightest {wPrime Λ size : ℕ}
    (h : verdict D fired pred c = .wrong wPrime Λ size) (hr : RoundsDown D.toDEM.w u δ ε)
    (hpos : δ * wPrime + size * ε < δ * Λ) {f : Fin D.cols.size → ZMod 2}
    (hf : IsRealLightest D fired u f) : D.toDEM.L *ᵥ f ≠ vec D.k pred := by
  obtain ⟨e, he, _, hgap⟩ := wrong_real h hr
  intro hL
  have h1 := hgap f hf.1 hL
  have h2 := hf.2 e he
  linarith

/-- The file format stores `2 * ⌊u / step⌋`, so `δ = step / 2` and `ε = 2 * δ`. Then a verdict carries
over as soon as `wHat + 2 * size < Γ`, a comparison of three printed integers. -/
theorem correct_real_doubled {Γ wHat size : ℕ} {opt : Bool}
    (h : verdict D fired pred c = .correct Γ wHat size opt) (hr : RoundsDown D.toDEM.w u δ (2 * δ))
    (hpos : wHat + 2 * size < Γ) {f : Fin D.cols.size → ZMod 2}
    (hf : IsRealLightest D fired u f) : D.toDEM.L *ᵥ f = vec D.k pred := by
  refine correct_real_lightest h hr ?_ hf
  have : ((wHat + 2 * size : ℕ) : K) < Γ := by exact_mod_cast hpos
  have := mul_lt_mul_of_pos_left this hr.pos
  push_cast at this
  linarith

theorem wrong_real_doubled {wPrime Λ size : ℕ}
    (h : verdict D fired pred c = .wrong wPrime Λ size) (hr : RoundsDown D.toDEM.w u δ (2 * δ))
    (hpos : wPrime + 2 * size < Λ) {f : Fin D.cols.size → ZMod 2}
    (hf : IsRealLightest D fired u f) : D.toDEM.L *ᵥ f ≠ vec D.k pred := by
  refine wrong_real_lightest h hr ?_ hf
  have : ((wPrime + 2 * size : ℕ) : K) < Λ := by exact_mod_cast hpos
  have := mul_lt_mul_of_pos_left this hr.pos
  push_cast at this
  linarith

end QecCert
