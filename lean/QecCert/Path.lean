import QecCert.PathExec
import QecCert.Robust

/-!
# Verdicts along a path of models: what they mean

Elementary terms of `Plain.lean`; `ucost`, `LightestFor` and `Rounded` as in `Robust.lean`.
-/

namespace QecCert.Plain

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The weights `a * u + b * v`. -/
def mix (a b : K) (u v : ℕ → K) : ℕ → K := fun j => a * u j + b * v j

theorem ucost_mix (a b : K) (u v : ℕ → K) (F : Finset ℕ) : ucost (mix a b u v) F = a * ucost u F + b * ucost v F := by
  simp only [ucost, mix, sum_add_distrib, mul_sum]

section comb
variable (A B : SDem) (p q : ℕ)

theorem comb_size : (comb A B p q).cols.size = A.cols.size := by simp [comb]

theorem comb_col {j : ℕ} (hj : j < A.cols.size) :
    (comb A B p q).col j = ⟨(A.col j).rows, p * (A.col j).w + q * (B.col j).w⟩ := by
  simp [comb, SDem.col, Array.getD, hj]

theorem comb_rows (j : ℕ) : ((comb A B p q).col j).rows = (A.col j).rows := by
  by_cases hj : j < A.cols.size
  · rw [comb_col A B p q hj]
  · have h1 : A.col j = ⟨[], 0⟩ := by simp [SDem.col, hj]
    have h2 : (comb A B p q).col j = ⟨[], 0⟩ := by
      have := comb_size A B p q
      simp only [SDem.col, Array.getD]
      rw [dite_eq_right (by omega)]
    rw [h1, h2]

theorem comb_adj : (comb A B p q).adj = A.adj := by
  have h : ∀ r, (comb A B p q).row r = A.row r := by
    intro r
    unfold SDem.row
    rw [comb_size]
    exact List.filter_congr fun j _ => by rw [comb_rows]
  unfold SDem.adj
  simp only [h]
  rfl

theorem comb_wf (h : A.wf = true) : (comb A B p q).wf = true := by
  simp only [SDem.wf, Bool.and_eq_true, Array.all_eq_true] at h ⊢
  refine ⟨h.1, fun j hj => ?_⟩
  have hj' : j < A.cols.size := by rwa [comb_size] at hj
  have h1 : (comb A B p q).cols[j] = (comb A B p q).col j := by simp [SDem.col, hj]
  have h2 : A.cols[j] = A.col j := by simp [SDem.col, hj']
  have := h.2 j hj'
  rw [h1, comb_rows, ← h2]
  exact this

theorem comb_touching (F : Finset ℕ) (r : ℕ) : touching (comb A B p q) F r = touching A F r := by
  unfold touching; simp only [comb_rows]

theorem comb_explains (fired : List ℕ) (F : Finset ℕ) : Explains (comb A B p q) fired F ↔ Explains A fired F := by
  unfold Explains; rw [comb_size]; simp only [comb_touching]; rfl

theorem comb_agrees (pred : List ℕ) (F : Finset ℕ) : Agrees (comb A B p q) pred F ↔ Agrees A pred F := by
  unfold Agrees; simp only [comb_touching]; rfl

end comb

variable {A B : SDem} {e : ℕ} {fired pred : List ℕ} {δ : K} {u v : ℕ → K}

/-- The true weights at a point of the path lie between the stored ones and the stored ones plus `(p + q) * e` units per mechanism. -/
theorem comb_bounds (hs : B.cols.size = A.cols.size) (hu : Rounded A δ e u) (hv : Rounded B δ e v) (p q : ℕ)
    {F : Finset ℕ} (hF : ∀ j ∈ F, j < A.cols.size) :
    δ * cost (comb A B p q) F ≤ ucost (mix (p : K) q u v) F ∧
      ucost (mix (p : K) q u v) F ≤ δ * cost (comb A B p q) F + δ * (F.card * ((p + q) * e : ℕ) : ℕ) := by
  have hp : (0 : K) ≤ p := Nat.cast_nonneg p
  have hq : (0 : K) ≤ q := Nat.cast_nonneg q
  have h : ∀ j ∈ F, δ * (((comb A B p q).col j).w : K) ≤ mix (p : K) q u v j ∧
      mix (p : K) q u v j ≤ δ * (((comb A B p q).col j).w : K) + δ * (((p + q) * e : ℕ) : K) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hu j (hF j hj)
    obtain ⟨h3, h4⟩ := hv j (hs ▸ hF j hj)
    have k1 := mul_le_mul_of_nonneg_left h1 hp
    have k2 := mul_le_mul_of_nonneg_left h2 hp
    have k3 := mul_le_mul_of_nonneg_left h3 hq
    have k4 := mul_le_mul_of_nonneg_left h4 hq
    rw [comb_col A B p q (hF j hj)]
    simp only [mix]; push_cast
    constructor
    · linarith
    · linarith
  have c : δ * (cost (comb A B p q) F : K) = ∑ j ∈ F, δ * (((comb A B p q).col j).w : K) := by
    simp only [cost]; push_cast; rw [mul_sum]
  constructor
  · rw [c]; exact sum_le_sum fun j hj => (h j hj).1
  · refine (sum_le_sum fun j hj => (h j hj).2).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← c, sum_const, nsmul_eq_mul]; push_cast; ring

/-- `F` explains the syndrome, agrees with the prediction, and is lighter than every explanation that disagrees. -/
def Beats (A : SDem) (fired pred : List ℕ) (u : ℕ → K) (F : Finset ℕ) : Prop :=
  Explains A fired F ∧ Agrees A pred F ∧ ∀ G, Explains A fired G → ¬ Agrees A pred G → ucost u F < ucost u G

theorem Beats.lightest {F G : Finset ℕ} (h : Beats A fired pred u F) (hG : LightestFor A fired u G) : Agrees A pred G := by
  by_contra hne
  exact absurd (hG.2 F h.1) (not_le.mpr (h.2.2 G hG.1 hne))

/-- **Linearity.** A fault that wins at two models wins at every combination of them. -/
theorem Beats.mix {F : Finset ℕ} (h : Beats A fired pred u F) (h' : Beats A fired pred v F) {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) : Beats A fired pred (mix a b u v) F := by
  refine ⟨h.1, h.2.1, fun G hG hne => ?_⟩
  have h1 := h.2.2 G hG hne
  have h2 := h'.2.2 G hG hne
  rw [ucost_mix, ucost_mix]
  rcases ha.eq_or_lt with rfl | ha
  · have hb' : 0 < b := by simpa using hab
    have := mul_lt_mul_of_pos_left h2 hb'
    linarith
  · have k1 := mul_lt_mul_of_pos_left h1 ha
    have k2 := mul_le_mul_of_nonneg_left h2.le hb
    linarith

theorem end_beats (hA : A.wf = true) (hs : B.cols.size = A.cols.size) (hδ : 0 < δ) (hu : Rounded A δ e u) (hv : Rounded B δ e v)
    {p q : ℕ} {W : List ℕ} {P : List SPacking}
    (h : (verdictWith (comb A B p q) A.adj fired pred { witness := some W, opp := some P }).correctBy ((p + q) * e) = true) :
    Beats A fired pred (mix (p : K) q u v) W.toFinset := by
  have hC := comb_wf A B p q hA
  rw [← comb_adj A B p q] at h
  generalize hV : verdictWith (comb A B p q) (comb A B p q).adj fired pred { witness := some W, opp := some P } = V at h
  cases V with
  | correct g w s o =>
    simp only [Verdict.correctBy, decide_eq_true_eq] at h
    obtain ⟨_, _, hall, _⟩ := correct hC hV
    obtain ⟨h1, h2, h3, h4⟩ := correct_witness hC hV rfl
    rw [comb_explains] at h1; rw [comb_agrees] at h2
    refine ⟨h1, h2, fun G hG hne => ?_⟩
    have h5 := hall G ((comb_explains A B p q fired G).mpr hG) fun ha => hne ((comb_agrees A B p q pred G).mp ha)
    have h6 := (comb_bounds hs hu hv p q h1.1).2
    have h7 := (comb_bounds hs hu hv p q hG.1).1
    rw [h3, h4] at h6
    have h8 : w + s * ((p + q) * e) < cost (comb A B p q) G := lt_of_lt_of_le h h5
    have h9 : δ * ((w + s * ((p + q) * e) : ℕ) : K) < δ * cost (comb A B p q) G :=
      mul_lt_mul_of_pos_left (by exact_mod_cast h8) hδ
    push_cast at h6 h9
    linarith
  | wrong _ _ _ => simp [Verdict.correctBy] at h
  | radiusOnly _ => simp [Verdict.correctBy] at h
  | rejected => simp [Verdict.correctBy] at h

/-- What an accepted proof for a segment gives: at every point of the segment some fault of the predicted class wins. -/
theorem check_beats (hA : A.wf = true) (hs : B.cols.size = A.cols.size) (hδ : 0 < δ) (hu : Rounded A δ e u) (hv : Rounded B δ e v)
    (path : Path) {p q p' q' : ℕ} (h : path.check A B A.adj e fired pred p q p' q' = true) {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) : ∃ F, Beats A fired pred (mix a b (mix (p : K) q u v) (mix (p' : K) q' u v)) F := by
  induction path generalizing p q p' q' a b with
  | leaf W l r =>
    simp only [Path.check, Bool.and_eq_true] at h
    exact ⟨W.toFinset, (end_beats hA hs hδ hu hv h.1).mix (end_beats hA hs hδ hu hv h.2) ha hb hab⟩
  | split l r ihl ihr =>
    simp only [Path.check, Bool.and_eq_true] at h
    rcases le_total b a with hba | hba
    · obtain ⟨F, hF⟩ := ihl h.1 (a := a - b) (b := b) (by linarith) hb (by
        rcases ha.eq_or_lt with h0 | h0
        · exfalso; linarith
        · linarith)
      refine ⟨F, ?_⟩
      convert hF using 1
      funext j; simp only [mix]; push_cast; ring
    · obtain ⟨F, hF⟩ := ihr h.2 (a := a) (b := b - a) ha (by linarith) (by
        rcases hb.eq_or_lt with h0 | h0
        · exfalso; linarith
        · linarith)
      refine ⟨F, ?_⟩
      convert hF using 1
      funext j; simp only [mix]; push_cast; ring

/-- **Constant along the path.** `u` and `v` are the true weights of the two models. For every combination `a * u + b * v` with
`a, b ≥ 0`, not both zero, all lightest explanations agree with the prediction. -/
theorem path_constant (hA : A.wf = true) (hAB : sameShape A B = true) {c : PathCert}
    (h : pathVerdict A B e fired pred c = .constant) (hδ : 0 < δ) (hu : Rounded A δ e u) (hv : Rounded B δ e v)
    {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) {G : Finset ℕ} (hG : LightestFor A fired (mix a b u v) G) :
    Agrees A pred G := by
  simp only [sameShape, Bool.and_eq_true, decide_eq_true_eq] at hAB
  have hs : B.cols.size = A.cols.size := hAB.1.2.symm
  unfold pathVerdict pathVerdictWith at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨F, hF⟩ := check_beats hA hs hδ hu hv _ hc ha hb hab
      have he : mix a b (mix ((1 : ℕ) : K) (0 : ℕ) u v) (mix ((0 : ℕ) : K) (1 : ℕ) u v) = mix a b u v := by
        funext j; simp [mix]
      rw [he] at hF
      exact hF.lightest hG
    · cases h
  · split at h <;> cases h
  · cases h

/-- **Refutable.** At the combination `p * u + q * v` no lightest explanation agrees with the prediction. -/
theorem path_refutable (hA : A.wf = true) (hAB : sameShape A B = true) {c : PathCert} {p q : ℕ}
    (h : pathVerdict A B e fired pred c = .refutable p q) (hδ : 0 < δ) (hu : Rounded A δ e u) (hv : Rounded B δ e v) :
    0 < p + q ∧ ∀ G, LightestFor A fired (mix (p : K) q u v) G → ¬ Agrees A pred G := by
  simp only [sameShape, Bool.and_eq_true, decide_eq_true_eq] at hAB
  have hs : B.cols.size = A.cols.size := hAB.1.2.symm
  unfold pathVerdict pathVerdictWith at h
  split at h
  · split at h <;> cases h
  · rename_i p' q' c'
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      injection h with hp hq
      subst hp; subst hq
      refine ⟨hc.1, ?_⟩
      have hC := comb_wf A B p' q' hA
      have hw := hc.2
      rw [← comb_adj A B p' q'] at hw
      generalize hV : verdictWith (comb A B p' q') (comb A B p' q').adj fired pred c' = V at hw
      cases V with
      | wrong w l s =>
        simp only [Verdict.wrongBy, decide_eq_true_eq] at hw
        obtain ⟨⟨F, h1, h2, h3, h4⟩, _, hall, _⟩ := wrong hC hV
        rw [comb_explains] at h1
        intro G hG ha
        have h5 := hall G ((comb_explains A B p' q' fired G).mpr hG.1) ((comb_agrees A B p' q' pred G).mpr ha)
        have h6 := (comb_bounds hs hu hv p' q' h1.1).2
        have h7 := (comb_bounds hs hu hv p' q' hG.1.1).1
        rw [h3, h4] at h6
        have h8 : w + s * ((p' + q') * e) < cost (comb A B p' q') G := lt_of_lt_of_le hw h5
        have h9 : δ * ((w + s * ((p' + q') * e) : ℕ) : K) < δ * cost (comb A B p' q') G :=
          mul_lt_mul_of_pos_left (by exact_mod_cast h8) hδ
        have h10 := hG.2 F h1
        push_cast at h6 h9
        linarith
      | correct _ _ _ _ => simp [Verdict.wrongBy] at hw
      | radiusOnly _ => simp [Verdict.wrongBy] at hw
      | rejected => simp [Verdict.wrongBy] at hw
    · cases h
  · cases h

end QecCert.Plain
