import QecCert.Branch
import Mathlib.Tactic.FinCases

/-!
# One fixed model in which the decision holds and no certificate with a single leaf is accepted

The detectors 0, 1 and 2 fired. Seven mechanisms of weight `2k` have the lines of the Fano plane as their odd row sets, and mechanism `7` with
weight `5k` explains the shot alone. The outside faults weigh at least `6k`, so "no flip" is right. A packing against them is worth at most
`14k/3`, whatever `k` is, so a leaf that knows nothing about the outside fault is refused. Two leaves are enough. The model needs mechanisms
that touch more than two vertices.
-/

namespace QecCert.FanoExample
open Matrix Finset Plain

/-- Rows of the seven light mechanisms. Row 4 is the observable. -/
def lines : List (List ℕ) := [[0, 1, 3, 4], [0, 2, 3, 4], [0, 4], [1, 2, 3], [1], [2], [3]]

def model (k : ℕ) : SDem :=
  { m := 4, k := 1, cols := #[⟨[0, 1, 3, 4], 2 * k⟩, ⟨[0, 2, 3, 4], 2 * k⟩, ⟨[0, 4], 2 * k⟩, ⟨[1, 2, 3], 2 * k⟩, ⟨[1], 2 * k⟩, ⟨[2], 2 * k⟩,
      ⟨[3], 2 * k⟩, ⟨[0, 1, 2], 5 * k⟩] }

/-- Does the outside fault use mechanism `0`? -/
def tree : BTree :=
  .split 0 (.leaf [7] [{ items := [⟨0, 2, [3]⟩, ⟨0, 2, [0, 1, 2]⟩] }])
    (.leaf [7] [{ items := [⟨0, 2, [1]⟩, ⟨0, 2, [4]⟩, ⟨0, 2, [2, 3]⟩] }])

theorem two_leaves : branchVerdict (model 1) (model 1) [0, 1, 2] [] 1 tree = true := by decide +kernel

/-- If every item of a packing loads at least three of the mechanisms `f 0, …, f 6`, three times its value is at most their weight. -/
theorem three_value {n : ℕ} {ι : Type*} [Fintype ι] {H : Matrix ι (Fin n) (ZMod 2)} (f : Fin 7 → Fin n) (Q : Packing ι)
    (h : ∀ p ∈ Q, 3 ≤ (univ.filter fun j => (p.1 ᵥ* H) (f j) = 1).card) : 3 * Q.value ≤ ∑ j, Packing.load H Q (f j) := by
  induction Q with
  | nil => simp [Packing.value]
  | cons p Q ih =>
    have h1 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have h2 := h p List.mem_cons_self
    have h3 : ∑ j, Packing.load H (p :: Q) (f j) = (univ.filter fun j => (p.1 ᵥ* H) (f j) = 1).card * p.2 + ∑ j, Packing.load H Q (f j) := by
      simp only [Packing.load, List.map_cons, List.sum_cons, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
    have h4 : Packing.value (p :: Q) = p.2 + Packing.value Q := by simp [Packing.value]
    rw [h3, h4]
    have := Nat.mul_le_mul_right p.2 h2
    omega

/-- The light part of the system against the outside faults. -/
def light : Matrix (Fin 4 ⊕ Unit) (Fin 7) (ZMod 2) := fun r j => cnt (lines.getD j []) (Sum.elim (fun d : Fin 4 => (d : ℕ)) (fun _ => 4) r)

theorem lines_meet : ∀ v : Fin 4 ⊕ Unit → ZMod 2, v ⬝ᵥ (Sum.elim (vec 4 [0, 1, 2]) fun _ => 1) = 1 →
    3 ≤ (univ.filter fun j => (v ᵥ* light) j = 1).card := by decide +kernel

theorem vecMul_col {ι : Type*} [Fintype ι] {a b : ℕ} (v : ι → ZMod 2) {M : Matrix ι (Fin a) (ZMod 2)} {N : Matrix ι (Fin b) (ZMod 2)}
    {i : Fin a} {j : Fin b} (h : ∀ r, M r i = N r j) : (v ᵥ* M) i = (v ᵥ* N) j := by
  simp only [vecMul, dotProduct, h]

theorem opp_light {cols : Array Col} {j : Fin 7} (h : ((⟨4, 1, cols⟩ : SDem).col j).rows = lines.getD j []) {hj : (j : ℕ) < cols.size}
    (r : Fin 4 ⊕ Unit) : oppMatrix (SDem.toDEM ⟨4, 1, cols⟩) 0 r ⟨j, hj⟩ = light r j := by
  rcases r with d | u
  · simp only [oppMatrix, SDem.toDEM, light, Sum.elim_inl, h]
  · simp only [oppMatrix, SDem.toDEM, light, Sum.elim_inr, h]; rfl

theorem feasible_le {cols : Array Col} (hs : 7 ≤ cols.size) {w : ℕ}
    (hr : ∀ j < 7, ((⟨4, 1, cols⟩ : SDem).col j).rows = lines.getD j [] ∧ ((⟨4, 1, cols⟩ : SDem).col j).w ≤ w) {Q : Packing (Fin 4 ⊕ Unit)}
    (hQ : Q.Feasible (n := cols.size) (oppMatrix (SDem.toDEM ⟨4, 1, cols⟩) 0) (SDem.toDEM ⟨4, 1, cols⟩).w
      (oppRhs (vec 4 [0, 1, 2]) (vec 1 []) 0)) : 3 * Q.value ≤ 7 * w := by
  have hrhs : oppRhs (vec 4 [0, 1, 2]) (vec 1 []) 0 = Sum.elim (vec 4 [0, 1, 2]) (fun _ => 1) := by
    funext r; rcases r with d | u <;> rfl
  have hc : ∀ (v : Fin 4 ⊕ Unit → ZMod 2) (j : Fin 7),
      Matrix.vecMul (n := Fin cols.size) v (oppMatrix (SDem.toDEM ⟨4, 1, cols⟩) 0) ⟨j, by omega⟩ = (v ᵥ* light) j :=
    fun v j => vecMul_col v (opp_light (hr j j.2).1)
  have h3 := three_value (n := cols.size) (fun j => ⟨j, by omega⟩) Q fun p hp => by
    have he := lines_meet p.1 (hrhs ▸ hQ.1 p hp)
    exact he.trans (le_of_eq (congrArg card (filter_congr fun j _ => Eq.to_iff (congrArg (· = 1) (hc p.1 j).symm))))
  refine h3.trans ((sum_le_sum (g := fun _ => w) fun (j : Fin 7) _ => (hQ.2 ⟨j, by omega⟩).trans (hr j j.2).2).trans ?_)
  simp

/-- What a list of packings proves in any model with these rows. -/
theorem radius_le {D : SDem} (hm : D.m = 4) (hk : D.k = 1) (hs : 7 ≤ D.cols.size) {w : ℕ}
    (hr : ∀ j < 7, (D.col j).rows = lines.getD j [] ∧ (D.col j).w ≤ w) {Ps : List SPacking} {Γ : ℕ}
    (h : verdict D [0, 1, 2] [] { opp := some Ps } = .radiusOnly Γ) : 3 * Γ ≤ 7 * w := by
  rcases D with ⟨m, k, cols⟩
  simp only at hm hk hs
  subst hm hk
  unfold verdict verdictWith at h
  split at h
  · simp only [optCheck] at h
    cases hc : checkRadius ⟨4, 1, cols⟩ (SDem.adj ⟨4, 1, cols⟩) (rhsBits ⟨4, 1, cols⟩ [0, 1, 2] []) 0 Ps with
    | none => simp [hc] at h
    | some g =>
      simp only [hc, Option.map_some, combine, combine.fallback, Verdict.radiusOnly.injEq] at h
      subst h
      obtain ⟨Q, hQ, hg⟩ := checkRadius_spec _ [0, 1, 2] [] (by simp) Ps 0 g hc 0 (Nat.zero_le _)
      have := feasible_le hs hr hQ
      omega
  · cases h

instance (D : SDem) (fired : List ℕ) (F : Finset ℕ) : Decidable (Explains D fired F) := by unfold Explains; infer_instance
instance (D : SDem) (pred : List ℕ) (F : Finset ℕ) : Decidable (Agrees D pred F) := by unfold Agrees; infer_instance

/-- A witness must contain the heavy mechanism. -/
theorem inside_heavy (W : Finset ℕ) (hW : Explains (model 1) [0, 1, 2] W) (hA : Agrees (model 1) [] W) : 7 ∈ W := by
  have hsub : W ∈ (range 8).powerset := mem_powerset.mpr fun j hj => mem_range.mpr (hW.1 j hj)
  have key : ∀ V ∈ (range 8).powerset, Explains (model 1) [0, 1, 2] V → Agrees (model 1) [] V → 7 ∈ V := by decide +kernel
  exact key W hsub hW hA

theorem model_rows (k j : ℕ) : ((model k).col j).rows = ((model 1).col j).rows := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp [SDem.col, model]

theorem light_cols (k : ℕ) (j : Fin 7) : ((model k).col j).rows = lines.getD j [] ∧ ((model k).col j).w ≤ 2 * k := by
  fin_cases j <;> exact ⟨rfl, le_rfl⟩

/-- **One leaf is never enough**, by whatever factor `k` the weights are multiplied, and whatever witness and packings it has. -/
theorem no_single_leaf (k gap : ℕ) (W : List ℕ) (opp : List SPacking) :
    branchVerdict (model k) (model k) [0, 1, 2] [] gap (.leaf W opp) = false := by
  rw [← Bool.not_eq_true]
  intro h
  simp only [branchVerdict, branchVerdictWith, checkBranch, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, hg, hW, h⟩ := h
  obtain ⟨hn, hE, hA⟩ := insideB_iff.mp hW
  have h7 : 7 ∈ W.toFinset := inside_heavy _
    ⟨hE.1, fun d hd => (hE.2 d hd).trans (by simp only [touching, model_rows k])⟩
    (fun i hi => (hA i hi).trans (by simp only [touching, model_rows k]; rfl))
  have hc : 5 * k ≤ costL (corner (model k) (model k) W) W := by
    rw [corner_self, costL_eq hn]
    exact single_le_sum (f := fun j => ((model k).col j).w) (fun _ _ => Nat.zero_le _) h7
  generalize hv : verdictWith _ _ _ _ _ = v at h
  cases v with
  | radiusOnly Γ =>
    have hle := of_decide_eq_true h
    have hrel : relax (corner (model k) (model k) W) (bigWeight (model k)) ([] ++ []) = model k := by
      rw [corner_self]; rfl
    have hr1 : residual (model k) [] 0 (model k).m [0, 1, 2] = [0, 1, 2] := by rfl
    have hr2 : residual (model k) [] (model k).m (model k).k [] = [] := by rfl
    rw [hrel, hr1, hr2] at hv
    have := radius_le (D := model k) rfl rfl (w := 2 * k) (by simp [model]) (fun j hj => light_cols k ⟨j, hj⟩) hv
    simp only [costL, List.map_nil, List.sum_nil] at hle hc
    omega
  | _ => cases h

end QecCert.FanoExample
