import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Specification

This is the file a human has to read: detector error models, weights, consistency, radius,
parity packings, and Theorems A, B, C of the proposal. Nothing here refers to the executable checker.
-/

namespace QecCert
open Matrix

/-- A detector error model with `m` detectors, `n` mechanisms and `k` observables.
Weights are stored in doubled units. -/
structure DEM (m n k : ℕ) where
  H : Matrix (Fin m) (Fin n) (ZMod 2)
  L : Matrix (Fin k) (Fin n) (ZMod 2)
  w : Fin n → ℕ

variable {m n k : ℕ} {ι : Type*} [Fintype ι]

/-- Total weight of a fault set. -/
def weight (w : Fin n → ℕ) (e : Fin n → ZMod 2) : ℕ :=
  ∑ j, if e j = 1 then w j else 0

/-- Number of mechanisms in a fault set. -/
def faults (e : Fin n → ZMod 2) : ℕ := ∑ j, if e j = 1 then 1 else 0

/-- The fault set `e` produces the syndrome `s`. -/
def Consistent (D : DEM m n k) (s : Fin m → ZMod 2) (e : Fin n → ZMod 2) : Prop :=
  D.H *ᵥ e = s

/-- `Γ` is a radius for the prediction: every consistent fault lighter than `Γ` is in class `lhat`. -/
def IsRadius (D : DEM m n k) (s : Fin m → ZMod 2) (lhat : Fin k → ZMod 2) (Γ : ℕ) : Prop :=
  ∀ f, Consistent D s f → weight D.w f < Γ → D.L *ᵥ f = lhat

/-- `e` is a lightest fault with syndrome `s`. -/
def IsLightest (D : DEM m n k) (s : Fin m → ZMod 2) (e : Fin n → ZMod 2) : Prop :=
  Consistent D s e ∧ ∀ f, Consistent D s f → weight D.w e ≤ weight D.w f

/-- A list of (row combination, multiplicity) pairs, over any finite row index type. -/
abbrev Packing (ι : Type*) := List ((ι → ZMod 2) × ℕ)

def Packing.value (P : Packing ι) : ℕ := (P.map (·.2)).sum

/-- Total multiplicity of the items whose support contains mechanism `j`. -/
def Packing.load (H : Matrix ι (Fin n) (ZMod 2)) (P : Packing ι) (j : Fin n) : ℕ :=
  (P.map fun p => if (p.1 ᵥ* H) j = 1 then p.2 else 0).sum

/-- Odd parity for every item, and capacity for every mechanism. -/
def Packing.Feasible (H : Matrix ι (Fin n) (ZMod 2)) (w : Fin n → ℕ) (s : ι → ZMod 2)
    (P : Packing ι) : Prop :=
  (∀ p ∈ P, p.1 ⬝ᵥ s = 1) ∧ ∀ j, P.load H j ≤ w j

/-- The load is the filtered sum used in the proposal's Appendix A. -/
theorem Packing.load_eq_filter (H : Matrix ι (Fin n) (ZMod 2)) (P : Packing ι) (j : Fin n) :
    P.load H j = ((P.filter fun p => (p.1 ᵥ* H) j = 1).map (·.2)).sum := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    simp only [Packing.load, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h : (p.1 ᵥ* H) j = 1 <;> simp [h, ih]

/-- An odd parity `v · e = 1` forces `e` to hit the support of `v`. -/
private theorem exists_of_dot_eq_one {v e : Fin n → ZMod 2} (h : v ⬝ᵥ e = 1) :
    ∃ j, v j = 1 ∧ e j = 1 := by
  by_contra hc
  push Not at hc
  have key : ∀ a b : ZMod 2, (a = 1 → b ≠ 1) → a * b = 0 := by decide
  have : v ⬝ᵥ e = 0 := Finset.sum_eq_zero fun j _ => key _ _ (hc j)
  rw [this] at h
  exact absurd h (by decide)

/-- **Theorem A (weak duality).** Nothing is assumed about `H`: hyperedges are allowed. -/
theorem weak_duality {H : Matrix ι (Fin n) (ZMod 2)} {w : Fin n → ℕ} {s : ι → ZMod 2}
    {P : Packing ι} (hP : P.Feasible H w s) {e : Fin n → ZMod 2} (he : H *ᵥ e = s) :
    P.value ≤ weight w e := by
  obtain ⟨hodd, hcap⟩ := hP
  have h1 : P.value ≤ ∑ j, if e j = 1 then P.load H j else 0 := by
    clear hcap
    induction P with
    | nil => simp [Packing.value]
    | cons p P ih =>
      have ih' := ih fun q hq => hodd q (List.mem_cons_of_mem _ hq)
      have hp : (p.1 ᵥ* H) ⬝ᵥ e = 1 := by
        rw [← dotProduct_mulVec, he]; exact hodd p List.mem_cons_self
      obtain ⟨j, hj, hej⟩ := exists_of_dot_eq_one hp
      have h2 : p.2 ≤ ∑ j, if e j = 1 then (if (p.1 ᵥ* H) j = 1 then p.2 else 0) else 0 := by
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
        simp [hj, hej]
      have h3 : (∑ j, if e j = 1 then Packing.load H (p :: P) j else 0)
          = (∑ j, if e j = 1 then (if (p.1 ᵥ* H) j = 1 then p.2 else 0) else 0)
            + ∑ j, if e j = 1 then Packing.load H P j else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : e j = 1 <;> simp [h, Packing.load]
      have h4 : Packing.value (p :: P) = p.2 + Packing.value P := by simp [Packing.value]
      rw [h3, h4]
      exact Nat.add_le_add h2 ih'
  refine h1.trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases h : e j = 1 <;> simp [h, hcap j]

/-- The opposite-bit system `[H ; L_i]`. -/
def oppMatrix (D : DEM m n k) (i : Fin k) : Matrix (Fin m ⊕ Unit) (Fin n) (ZMod 2) :=
  fun r j => Sum.elim (fun d => D.H d j) (fun _ => D.L i j) r

/-- Its right-hand side `[s ; lhat_i + 1]`. -/
def oppRhs (s : Fin m → ZMod 2) (lhat : Fin k → ZMod 2) (i : Fin k) : Fin m ⊕ Unit → ZMod 2 :=
  Sum.elim s fun _ => lhat i + 1

/-- The same-class system `[H ; L]`. -/
def sameMatrix (D : DEM m n k) : Matrix (Fin m ⊕ Fin k) (Fin n) (ZMod 2) :=
  fun r j => Sum.elim (fun d => D.H d j) (fun i => D.L i j) r

/-- Its right-hand side `[s ; lhat]`. -/
def sameRhs (s : Fin m → ZMod 2) (lhat : Fin k → ZMod 2) : Fin m ⊕ Fin k → ZMod 2 :=
  Sum.elim s lhat

/-- **Theorem B (shot radius).** -/
theorem shot_radius {D : DEM m n k} {s : Fin m → ZMod 2} {lhat : Fin k → ZMod 2} {Γ : ℕ}
    (h : ∀ i, ∃ P : Packing (Fin m ⊕ Unit),
      P.Feasible (oppMatrix D i) D.w (oppRhs s lhat i) ∧ Γ ≤ P.value) :
    IsRadius D s lhat Γ := by
  intro f hf hw
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨P, hP, hΓ⟩ := h i
  have flip : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide
  have hsys : oppMatrix D i *ᵥ f = oppRhs s lhat i := by
    funext r
    rcases r with d | u
    · exact congrFun hf d
    · exact flip _ _ hi
  exact absurd (hΓ.trans (weak_duality hP hsys)) (Nat.not_le.mpr hw)

/-- Lower bound on the reported class from a packing on the same-class system. -/
theorem same_class_bound {D : DEM m n k} {s : Fin m → ZMod 2} {lhat : Fin k → ZMod 2}
    {P : Packing (Fin m ⊕ Fin k)} (hP : P.Feasible (sameMatrix D) D.w (sameRhs s lhat))
    {f : Fin n → ZMod 2} (hf : Consistent D s f) (hL : D.L *ᵥ f = lhat) :
    P.value ≤ weight D.w f := by
  refine weak_duality hP ?_
  funext r
  rcases r with d | i
  · exact congrFun hf d
  · exact congrFun hL i

/-- **Theorem C (wrong verdict).** -/
theorem wrong_decision {D : DEM m n k} {s : Fin m → ZMod 2} {lhat : Fin k → ZMod 2}
    {P : Packing (Fin m ⊕ Fin k)} (hP : P.Feasible (sameMatrix D) D.w (sameRhs s lhat))
    {e' : Fin n → ZMod 2} (he' : Consistent D s e') (hlt : weight D.w e' < P.value)
    {e : Fin n → ZMod 2} (he : IsLightest D s e) : D.L *ᵥ e ≠ lhat := fun hL =>
  absurd ((same_class_bound hP he.1 hL).trans (he.2 e' he')) (Nat.not_le.mpr hlt)

/-- `Γ` bounds the DEM-relative distance: every undetected logical fault weighs at least `Γ`. -/
theorem distance_of_radius {D : DEM m n k} {Γ : ℕ} (h : IsRadius D 0 0 Γ)
    {f : Fin n → ZMod 2} (hf : D.H *ᵥ f = 0) (hL : D.L *ᵥ f ≠ 0) : Γ ≤ weight D.w f := by
  by_contra hlt
  exact hL (h f hf (Nat.not_le.mp hlt))

end QecCert
