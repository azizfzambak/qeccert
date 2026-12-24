import QecCert.Refine

/-!
# Soundness of the executable checker

Each theorem speaks about the function that the binary runs, `verdict`, and says what
follows about the matrix-level model `D.toDEM`. No well-formedness hypothesis is needed.
-/

namespace QecCert
open Matrix

theorem optCheck_some {α β : Type} {f : α → Option β} {a : Option α} {b : β}
    (h : optCheck f a = some (some b)) : ∃ x, f x = some b := by
  cases a with
  | none => simp [optCheck] at h
  | some x =>
    refine ⟨x, ?_⟩
    simpa [optCheck] using h

/-- What the validated parts mean. -/
private structure Parts (D : SDem) (fired pred : List ℕ) (Γ : Option ℕ) (wit : Option Found)
    (syn : Option ℕ) (ctr : Option Found) (same : Option ℕ) : Prop where
  rad : ∀ g, Γ = some g → IsRadius D.toDEM (vec D.m fired) (vec D.k pred) g
  wit : ∀ x, wit = some x → ∃ e, Consistent D.toDEM (vec D.m fired) e ∧
    weight D.toDEM.w e = x.w ∧ faults e = x.size ∧ (x.same = true ↔ D.toDEM.L *ᵥ e = vec D.k pred)
  syn : ∀ v, syn = some v → ∀ e, Consistent D.toDEM (vec D.m fired) e → v ≤ weight D.toDEM.w e
  ctr : ∀ x, ctr = some x → ∃ e, Consistent D.toDEM (vec D.m fired) e ∧
    weight D.toDEM.w e = x.w ∧ faults e = x.size ∧ (x.same = true ↔ D.toDEM.L *ᵥ e = vec D.k pred)
  same : ∀ v, same = some v → ∀ e, Consistent D.toDEM (vec D.m fired) e →
    D.toDEM.L *ᵥ e = vec D.k pred → v ≤ weight D.toDEM.w e

private theorem verdict_parts {D : SDem} {fired pred : List ℕ} {c : Cert} {v : Verdict}
    (h : verdict D fired pred c = v) (hv : v ≠ .rejected) :
    ∃ Γ wit syn ctr same, Parts D fired pred Γ wit syn ctr same ∧
      combine Γ wit syn ctr same = v := by
  unfold verdict verdictWith at h
  split at h
  · rename_i hwf
    have hf : ∀ a ∈ fired, a < D.m := by
      simp only [shotWf, Bool.and_eq_true] at hwf
      exact (sortedBelow_spec _ _ hwf.1).1
    simp only at h
    split at h
    · rename_i g wt syn ctr same h1 h2 h3 h4 h5
      refine ⟨g, wt, syn, ctr, same, ⟨?_, ?_, ?_, ?_, ?_⟩, h⟩
      · rintro x rfl
        obtain ⟨P, hP⟩ := optCheck_some h1
        exact shot_radius fun i => checkRadius_spec D fired pred hf P 0 x hP i (Nat.zero_le _)
      · rintro w rfl
        obtain ⟨e, he⟩ := optCheck_some h2
        exact ⟨_, checkFault_spec D fired pred e hf w he⟩
      · rintro x rfl e he
        obtain ⟨P, hP⟩ := optCheck_some h3
        obtain ⟨Q, hv, hQ⟩ := checkSynd_spec D fired pred P x hP
        exact hv ▸ weak_duality hQ he
      · rintro w rfl
        obtain ⟨e, he⟩ := optCheck_some h4
        exact ⟨_, checkFault_spec D fired pred e hf w he⟩
      · rintro x rfl e he hL
        obtain ⟨P, hP⟩ := optCheck_some h5
        obtain ⟨Q, hv, hQ⟩ := checkSame_spec D fired pred hf P x hP
        exact hv ▸ same_class_bound hQ he hL
    · exact absurd h.symm hv
  · exact absurd h.symm hv

private theorem fallback_ne_correct (g : ℕ) (ctr : Option Found) (same : Option ℕ)
    (a b n : ℕ) (o : Bool) : combine.fallback g ctr same ≠ .correct a b n o := by
  unfold combine.fallback
  split
  · split <;> simp
  · simp

private theorem fallback_wrong {g : ℕ} {ctr : Option Found} {same : Option ℕ} {a b n : ℕ}
    (h : combine.fallback g ctr same = .wrong a b n) :
    ctr = some ⟨a, n, false⟩ ∧ same = some b ∧ a < b := by
  unfold combine.fallback at h
  split at h
  · split at h
    · rename_i hlt
      injection h with h1 h2 h3
      subst h1; subst h2; subst h3
      exact ⟨rfl, rfl, hlt⟩
    · cases h
  · cases h

private theorem fallback_radius {g : ℕ} {ctr : Option Found} {same : Option ℕ} {a : ℕ}
    (h : combine.fallback g ctr same = .radiusOnly a) : a = g := by
  unfold combine.fallback at h
  split at h
  · split at h
    · cases h
    · injection h with h; exact h.symm
  · injection h with h; exact h.symm

private theorem isRadius_zero {m n k : ℕ} (D : DEM m n k) (s : Fin m → ZMod 2)
    (l : Fin k → ZMod 2) : IsRadius D s l 0 := fun _ _ h => absurd h (Nat.not_lt_zero _)

/-- `correct`: the syndrome is consistent, a fault in the reported class is lighter than the
radius, and (if flagged) that fault is a lightest one. -/
theorem correct_sound {D : SDem} {fired pred : List ℕ} {c : Cert} {Γ wHat size : ℕ} {opt : Bool}
    (h : verdict D fired pred c = .correct Γ wHat size opt) :
    (∃ e, Consistent D.toDEM (vec D.m fired) e ∧ D.toDEM.L *ᵥ e = vec D.k pred ∧
      weight D.toDEM.w e = wHat ∧ faults e = size) ∧
    wHat < Γ ∧
    IsRadius D.toDEM (vec D.m fired) (vec D.k pred) Γ ∧
    (opt = true → ∀ e, Consistent D.toDEM (vec D.m fired) e → wHat ≤ weight D.toDEM.w e) := by
  obtain ⟨g, wit, syn, ctr, same, hp, hc⟩ := verdict_parts h (by simp)
  unfold combine at hc
  split at hc
  · split at hc
    · rename_i hlt
      injection hc with h1 h2 h3 h4
      subst h1; subst h2; subst h3; subst h4
      obtain ⟨e, he, hw, hn, hL⟩ := hp.wit _ rfl
      exact ⟨⟨e, he, hL.mp rfl, hw, hn⟩, hlt, hp.rad _ rfl,
        fun ho => hp.syn _ (of_decide_eq_true ho)⟩
    · exact absurd hc (fallback_ne_correct _ _ _ _ _ _ _)
  · exact absurd hc (fallback_ne_correct _ _ _ _ _ _ _)
  · exact absurd hc (fallback_ne_correct _ _ _ _ _ _ _)

/-- `wrong`: a consistent fault outside the reported class is lighter than everything inside it. -/
theorem wrong_sound {D : SDem} {fired pred : List ℕ} {c : Cert} {wPrime Λ size : ℕ}
    (h : verdict D fired pred c = .wrong wPrime Λ size) :
    (∃ e, Consistent D.toDEM (vec D.m fired) e ∧ D.toDEM.L *ᵥ e ≠ vec D.k pred ∧
      weight D.toDEM.w e = wPrime ∧ faults e = size) ∧
    wPrime < Λ ∧
    (∀ f, Consistent D.toDEM (vec D.m fired) f → D.toDEM.L *ᵥ f = vec D.k pred →
      Λ ≤ weight D.toDEM.w f) := by
  obtain ⟨g, wit, syn, ctr, same, hp, hc⟩ := verdict_parts h (by simp)
  have hfb : ∃ g', combine.fallback g' ctr same = .wrong wPrime Λ size := by
    unfold combine at hc
    split at hc
    · split at hc
      · cases hc
      · exact ⟨_, hc⟩
    · exact ⟨_, hc⟩
    · exact ⟨_, hc⟩
  obtain ⟨g', hg'⟩ := hfb
  obtain ⟨h1, h2, h3⟩ := fallback_wrong hg'
  obtain ⟨e, he, hw, hn, hL⟩ := hp.ctr _ h1
  exact ⟨⟨e, he, fun hh => by simpa using hL.mpr hh, hw, hn⟩, h3, hp.same _ h2⟩

/-- `radiusOnly`: the radius holds; for `Γ = 0` it says nothing. -/
theorem radiusOnly_sound {D : SDem} {fired pred : List ℕ} {c : Cert} {Γ : ℕ}
    (h : verdict D fired pred c = .radiusOnly Γ) :
    IsRadius D.toDEM (vec D.m fired) (vec D.k pred) Γ := by
  obtain ⟨g, wit, syn, ctr, same, hp, hc⟩ := verdict_parts h (by simp)
  unfold combine at hc
  split at hc
  · split at hc
    · cases hc
    · rw [fallback_radius hc]; exact hp.rad _ rfl
  · rw [fallback_radius hc]; exact hp.rad _ rfl
  · rw [fallback_radius hc]; exact isRadius_zero _ _ _

/-! ## Corollaries -/

/-- Under `correct`, every lightest consistent fault lies in the reported class. -/
theorem correct_lightest {D : SDem} {fired pred : List ℕ} {c : Cert} {Γ wHat size : ℕ} {opt : Bool}
    (h : verdict D fired pred c = .correct Γ wHat size opt) {f : Fin D.cols.size → ZMod 2}
    (hf : IsLightest D.toDEM (vec D.m fired) f) : D.toDEM.L *ᵥ f = vec D.k pred := by
  obtain ⟨⟨e, he, _, hw, _⟩, hlt, hr, _⟩ := correct_sound h
  exact hr f hf.1 (((hf.2 e he).trans hw.le).trans_lt hlt)

/-- Under `correct`, the complementary gap is at least `Γ - wHat`: some fault in the reported class
is lighter by at least that amount than every fault outside it. -/
theorem correct_gap {D : SDem} {fired pred : List ℕ} {c : Cert} {Γ wHat size : ℕ} {opt : Bool}
    (h : verdict D fired pred c = .correct Γ wHat size opt) :
    0 < Γ - wHat ∧ ∃ e, Consistent D.toDEM (vec D.m fired) e ∧ D.toDEM.L *ᵥ e = vec D.k pred ∧
      ∀ f, Consistent D.toDEM (vec D.m fired) f → D.toDEM.L *ᵥ f ≠ vec D.k pred →
        weight D.toDEM.w e + (Γ - wHat) ≤ weight D.toDEM.w f := by
  obtain ⟨⟨e, he, hL, hw, _⟩, hlt, hr, _⟩ := correct_sound h
  refine ⟨by omega, e, he, hL, fun f hf hne => ?_⟩
  have : ¬ weight D.toDEM.w f < Γ := fun hlt' => hne (hr f hf hlt')
  omega

/-- Under `wrong`, no lightest consistent fault lies in the reported class. -/
theorem wrong_lightest {D : SDem} {fired pred : List ℕ} {c : Cert} {wPrime Λ size : ℕ}
    (h : verdict D fired pred c = .wrong wPrime Λ size) {f : Fin D.cols.size → ZMod 2}
    (hf : IsLightest D.toDEM (vec D.m fired) f) : D.toDEM.L *ᵥ f ≠ vec D.k pred := by
  obtain ⟨⟨e, he, _, hw, _⟩, hlt, hs⟩ := wrong_sound h
  intro hL
  have h1 := hs f hf.1 hL
  have h2 := hf.2 e he
  omega

/-- The empty shot: a radius for the zero syndrome and prediction bounds the DEM distance. -/
theorem distance_sound {D : SDem} {c : Cert} {Γ : ℕ}
    (h : verdict D [] [] c = .radiusOnly Γ) {f : Fin D.cols.size → ZMod 2}
    (hf : D.toDEM.H *ᵥ f = 0) (hL : D.toDEM.L *ᵥ f ≠ 0) : Γ ≤ weight D.toDEM.w f := by
  have h0 : ∀ n, vec n [] = 0 := fun n => by funext i; simp [vec]
  have := radiusOnly_sound h
  rw [h0, h0] at this
  exact distance_of_radius this hf hL

end QecCert
