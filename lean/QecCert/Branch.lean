import QecCert.Regions
import QecCert.BranchExec

/-!
# Branch certificates: soundness and completeness

`branch_iff` is the statement to read. A tree with margin `gap` is accepted exactly when the margin of the prediction is at least
`gap` everywhere in the box (theorem T4 of the plan). Soundness is what users rely on. Completeness says that the certificate language
misses nothing; it says nothing about the size of the tree.
-/

namespace QecCert.Plain
open Finset

theorem touchL_eq {D : SDem} {F : List ℕ} (hn : F.Nodup) (r : ℕ) : touchL D F r = touching D F.toFinset r := by
  unfold touchL touching
  rw [← List.toFinset_card_of_nodup (hn.filter _)]
  congr 1
  ext j; simp

theorem costL_eq {D : SDem} {F : List ℕ} (hn : F.Nodup) : costL D F = cost D F.toFinset := by
  unfold costL cost; rw [List.sum_toFinset _ hn]

theorem matchesOn_iff {D : SDem} {F : List ℕ} (hn : F.Nodup) (off n : ℕ) (s : List ℕ) :
    matchesOn D F off n s = true ↔ ∀ i < n, i ∈ s ↔ Odd (touching D F.toFinset (off + i)) := by
  unfold matchesOn
  simp only [List.all_eq_true, List.mem_range, touchL_eq hn, Nat.odd_iff]
  refine forall₂_congr fun i _ => ?_
  rw [beq_iff_eq, Bool.eq_iff_iff]
  simp

theorem faultWf_iff {D : SDem} {F : List ℕ} : faultWf D F = true ↔ F.Nodup ∧ ∀ j ∈ F, j < D.cols.size := by
  simp [faultWf]

theorem insideB_iff {D : SDem} {fired pred W : List ℕ} :
    insideB D fired pred W = true ↔ W.Nodup ∧ Explains D fired W.toFinset ∧ Agrees D pred W.toFinset := by
  unfold insideB
  rw [Bool.and_eq_true, Bool.and_eq_true, faultWf_iff]
  constructor
  · rintro ⟨⟨⟨hn, hb⟩, h1⟩, h2⟩
    refine ⟨hn, ⟨fun j hj => hb j (List.mem_toFinset.mp hj), ?_⟩, (matchesOn_iff hn _ _ _).mp h2⟩
    simpa using (matchesOn_iff hn _ _ _).mp h1
  · rintro ⟨hn, h1, h2⟩
    refine ⟨⟨⟨hn, fun j hj => h1.1 j (List.mem_toFinset.mpr hj)⟩, (matchesOn_iff hn _ _ _).mpr ?_⟩,
      (matchesOn_iff hn _ _ _).mpr h2⟩
    simpa using h1.2

theorem touching_split (D : SDem) {A G : Finset ℕ} (h : A ⊆ G) (r : ℕ) :
    touching D G r = touching D (G \ A) r + touching D A r := by
  unfold touching
  rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), ← filter_union, sdiff_union_of_subset h]

theorem residual_iff {D : SDem} {A : List ℕ} (hn : A.Nodup) {G : Finset ℕ} (h : A.toFinset ⊆ G) {off n : ℕ} {s : List ℕ} :
    (∀ i < n, i ∈ residual D A off n s ↔ Odd (touching D (G \ A.toFinset) (off + i))) ↔
      ∀ i < n, i ∈ s ↔ Odd (touching D G (off + i)) := by
  refine forall₂_congr fun i hi => ?_
  rw [touching_split D h]
  simp only [residual, List.mem_filter, List.mem_range, hi, true_and, beq_iff_eq, touchL_eq hn, Nat.odd_iff,
    List.contains_iff_mem]
  by_cases hs : i ∈ s <;> simp only [hs, ite_true, ite_false, true_iff, false_iff] <;> omega

/-- The value of a corner is the difference of two costs in the corner model of the witness. -/
theorem cornerVal_eq {lo hi : SDem} {W : List ℕ} {F : Finset ℕ} (hF : ∀ j ∈ F, j < lo.cols.size)
    (hW : ∀ j ∈ W, j < lo.cols.size) :
    cornerVal lo hi F W.toFinset = (cost (corner lo hi W) F : ℤ) - cost (corner lo hi W) W.toFinset := by
  have h := ucost_sub (K := ℚ) (fun j => (((corner lo hi W).col j).w : ℚ)) F W.toFinset
  have e1 : ∑ j ∈ F.filter (· ∉ W.toFinset), (((corner lo hi W).col j).w : ℚ) =
      ∑ j ∈ F.filter (· ∉ W.toFinset), ((lo.col j).w : ℚ) := sum_congr rfl fun j hj => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hj
    rw [corner_col lo hi W (hF j h1)]; simp [show j ∉ W from fun h => h2 (List.mem_toFinset.mpr h)]
  have e2 : ∑ j ∈ W.toFinset.filter (· ∉ F), (((corner lo hi W).col j).w : ℚ) =
      ∑ j ∈ W.toFinset.filter (· ∉ F), ((hi.col j).w : ℚ) := sum_congr rfl fun j hj => by
    have h1 := List.mem_toFinset.mp (mem_filter.mp hj).1
    rw [corner_col lo hi W (hW j h1)]; simp [h1]
  rw [e1, e2] at h
  unfold ucost at h
  have h' : ((cornerVal lo hi F W.toFinset : ℤ) : ℚ) =
      (((cost (corner lo hi W) F : ℤ) - cost (corner lo hi W) W.toFinset : ℤ) : ℚ) := by
    unfold cornerVal cost; push_cast; linarith
  exact_mod_cast h'

/-- Every outside fault that uses all of `A` and none of `R` is beaten by an inside one, with value at least `gap`. -/
def Settled (lo hi : SDem) (fired pred : List ℕ) (gap : ℕ) (A R : List ℕ) : Prop :=
  ∀ G, Explains lo fired G → ¬ Agrees lo pred G → (∀ j ∈ A, j ∈ G) → (∀ j ∈ R, j ∉ G) →
    ∃ W, Explains lo fired W ∧ Agrees lo pred W ∧ (gap : ℤ) ≤ cornerVal lo hi G W

/-- The same, with a witness from the list `Ws`. -/
def SettledBy (lo hi : SDem) (fired pred : List ℕ) (gap : ℕ) (A R : List ℕ) (Ws : List (List ℕ)) : Prop :=
  ∀ G, Explains lo fired G → ¬ Agrees lo pred G → (∀ j ∈ A, j ∈ G) → (∀ j ∈ R, j ∉ G) →
    ∃ W ∈ Ws, Explains lo fired W.toFinset ∧ Agrees lo pred W.toFinset ∧ (gap : ℤ) ≤ cornerVal lo hi G W.toFinset

theorem leaf_sound {lo hi : SDem} (hD : lo.wf = true) {fired pred : List ℕ} {big gap : ℕ} {W : List ℕ} {opp : List SPacking}
    {A R : List ℕ} (hA : A.Nodup)
    (h : checkBranch lo hi lo.adj fired pred big gap (.leaf W opp) A R = true) : SettledBy lo hi fired pred gap A R [W] := by
  intro G hG hne hAG hRG
  simp only [checkBranch, Bool.and_eq_true] at h
  obtain ⟨hW, h⟩ := h
  obtain ⟨hWn, hWe, hWa⟩ := insideB_iff.mp hW
  refine ⟨W, List.mem_singleton_self _, hWe, hWa, ?_⟩
  rw [cornerVal_eq hG.1 fun j hj => hWe.1 j (List.mem_toFinset.mpr hj)]
  generalize hv : verdictWith _ _ _ _ _ = v at h
  cases v with
  | radiusOnly Γ =>
    have hle := of_decide_eq_true h
    rw [costL_eq hWn, costL_eq hA] at hle
    set c := corner lo hi W with hc
    set B : SDem := { c with cols := Array.replicate c.cols.size ⟨[], big⟩ }
    have hadj : (relax c big (A ++ R)).adj = lo.adj := by
      rw [relax, corner_adj, hc, corner_adj]
    rw [← hadj] at hv
    have hsub : A.toFinset ⊆ G := fun j hj => hAG j (List.mem_toFinset.mp hj)
    have hrad := radius (corner_wf c B (A ++ R) (corner_wf lo hi W hD)) hv (G \ A.toFinset)
    have hex : Explains (relax c big (A ++ R)) (residual lo A 0 lo.m fired) (G \ A.toFinset) := by
      rw [relax, corner_explains, hc, corner_explains]
      refine ⟨fun j hj => hG.1 j (mem_sdiff.mp hj).1, ?_⟩
      have := (residual_iff (D := lo) hA hsub (off := 0) (n := lo.m) (s := fired)).mpr (by simpa using hG.2)
      simpa using this
    have hag : ¬ Agrees (relax c big (A ++ R)) (residual lo A lo.m lo.k pred) (G \ A.toFinset) := by
      rw [relax, corner_agrees, hc, corner_agrees]
      exact fun h' => hne ((residual_iff hA hsub).mp h')
    have hcost : cost (relax c big (A ++ R)) (G \ A.toFinset) = cost c (G \ A.toFinset) := by
      unfold cost
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hj
      have hj' : j < c.cols.size := by rw [hc, corner_size]; exact hG.1 j h1
      have h3 : j ∉ A ++ R := fun hm => (List.mem_append.mp hm).elim (fun h => h2 (List.mem_toFinset.mpr h))
        fun h => hRG j h h1
      rw [relax, corner_col _ _ _ hj']; simp [h3]
    have hge : Γ ≤ cost c (G \ A.toFinset) := by
      by_contra hlt
      exact hag (hrad hex (lt_of_eq_of_lt hcost (by omega)))
    have hsum : cost c G = cost c (G \ A.toFinset) + cost c A.toFinset := (sum_sdiff hsub).symm
    omega
  | _ => cases h

/-- The known fault of a `done` leaf. -/
private theorem done_fault {n : ℕ} {A R : List ℕ} {G : Finset ℕ} (hall : ∀ j < n, j ∈ A ∨ j ∈ R) (hG : ∀ j ∈ G, j < n)
    (hAG : ∀ j ∈ A, j ∈ G) (hRG : ∀ j ∈ R, j ∉ G) : ((List.range n).filter A.contains).toFinset = G := by
  ext j
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.contains_iff_mem]
  exact ⟨fun h => hAG j h.2, fun h => ⟨hG j h, (hall j (hG j h)).resolve_right fun h' => hRG j h' h⟩⟩

theorem done_sound {lo hi : SDem} {fired pred : List ℕ} {big gap : ℕ} {W : List ℕ} {A R : List ℕ} {adj : Array (List ℕ)}
    (h : checkBranch lo hi adj fired pred big gap (.done W) A R = true) : SettledBy lo hi fired pred gap A R [W] := by
  intro G hG hne hAG hRG
  simp only [checkBranch, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨hall, h⟩ := h
  have hF := done_fault hall hG.1 hAG hRG
  have hn : ((List.range lo.cols.size).filter A.contains).Nodup := List.nodup_range.filter _
  rcases h with (h | h) | ⟨h, hle⟩
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, matchesOn_iff hn, hF] at h
    exact absurd (by simpa using hG.2) h
  · rw [matchesOn_iff hn, hF] at h
    exact absurd h hne
  · obtain ⟨hWn, hWe, hWa⟩ := insideB_iff.mp h
    refine ⟨W, List.mem_singleton_self _, hWe, hWa, ?_⟩
    rw [cornerVal_eq hG.1 fun j hj => hWe.1 j (List.mem_toFinset.mpr hj)]
    have := of_decide_eq_true hle
    rw [costL_eq hWn, costL_eq hn, hF] at this
    omega

theorem checkBranch_sound {lo hi : SDem} (hD : lo.wf = true) {fired pred : List ℕ} {big gap : ℕ} (t : BTree) :
    ∀ A R : List ℕ, A.Nodup → checkBranch lo hi lo.adj fired pred big gap t A R = true →
      SettledBy lo hi fired pred gap A R t.witnesses := by
  induction t with
  | leaf W opp => exact fun A R hA h => leaf_sound hD hA h
  | done W => exact fun A R _ h => done_sound h
  | split j t t' ih ih' =>
    intro A R hA h G hG hne hAG hRG
    simp only [checkBranch, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨_, hjA⟩, _⟩, h1⟩, h2⟩ := h
    by_cases hj : j ∈ G
    · obtain ⟨W, hW, h⟩ := ih _ _ (List.nodup_cons.mpr ⟨hjA, hA⟩) h1 G hG hne (by simpa using ⟨hj, hAG⟩) hRG
      exact ⟨W, List.mem_append_left _ hW, h⟩
    · obtain ⟨W, hW, h⟩ := ih' _ _ hA h2 G hG hne hAG (by simpa using ⟨hj, hRG⟩)
      exact ⟨W, List.mem_append_right _ hW, h⟩

/-- If everything outside is beaten, some tree is accepted: branch on the mechanisms `i - 1, …, 0`. -/
theorem checkBranch_complete {lo hi : SDem} {fired pred : List ℕ} {gap : ℕ} (big : ℕ) (adj : Array (List ℕ))
    (hset : Settled lo hi fired pred gap [] []) :
    ∀ i ≤ lo.cols.size, ∀ A R : List ℕ, (∀ j < lo.cols.size, i ≤ j → j ∈ A ∨ j ∈ R) → (∀ j ∈ A, i ≤ j) → (∀ j ∈ R, i ≤ j) →
      ∃ t, checkBranch lo hi adj fired pred big gap t A R = true := by
  intro i
  induction i with
  | zero =>
    intro _ A R hall _ _
    have hn : ((List.range lo.cols.size).filter A.contains).Nodup := List.nodup_range.filter _
    set F := (List.range lo.cols.size).filter A.contains with hF
    have hb : ∀ j ∈ F.toFinset, j < lo.cols.size := fun j hj => by
      simp only [hF, List.mem_toFinset, List.mem_filter, List.mem_range] at hj; exact hj.1
    by_cases h1 : matchesOn lo F 0 lo.m fired = true
    · by_cases h2 : matchesOn lo F lo.m lo.k pred = true
      · refine ⟨.done [], ?_⟩
        simp only [checkBranch, ← hF, h2, Bool.or_true, Bool.true_or, Bool.and_true]
        simpa using hall
      · obtain ⟨W, hWe, hWa, hv⟩ := hset F.toFinset ⟨hb, by simpa using (matchesOn_iff hn _ _ _).mp h1⟩
          (fun h => h2 ((matchesOn_iff hn _ _ _).mpr h)) (by simp) (by simp)
        have hWl : W.toList.toFinset = W := toList_toFinset W
        refine ⟨.done W.toList, ?_⟩
        have hin : insideB lo fired pred W.toList = true := insideB_iff.mpr ⟨W.nodup_toList, by rwa [hWl], by rwa [hWl]⟩
        rw [← hWl, cornerVal_eq hb fun j hj => hWe.1 j (mem_toList.mp hj)] at hv
        have hle : costL (corner lo hi W.toList) W.toList + gap ≤ costL (corner lo hi W.toList) F := by
          rw [costL_eq W.nodup_toList, costL_eq hn]; omega
        simp only [checkBranch, ← hF, hin, hle, decide_true, Bool.and_true, Bool.or_true]
        simpa using hall
    · refine ⟨.done [], ?_⟩
      simp only [checkBranch, ← hF, h1, Bool.not_false, Bool.true_or, Bool.and_true]
      simpa using hall
  | succ i ih =>
    intro hi' A R hall hA hR
    have hnA : i ∉ A := fun h => by have := hA i h; omega
    have hnR : i ∉ R := fun h => by have := hR i h; omega
    have key : ∀ j < lo.cols.size, i ≤ j → j = i ∨ j ∈ A ∨ j ∈ R := fun j hj hij => by
      rcases Nat.eq_or_lt_of_le hij with h | h
      · exact .inl h.symm
      · exact .inr (hall j hj h)
    obtain ⟨t, ht⟩ := ih (by omega) (i :: A) R (fun j hj hij => by have := key j hj hij; simp only [List.mem_cons]; tauto)
      (by simpa using fun j hj => Nat.le_of_succ_le (hA j hj)) (fun j hj => Nat.le_of_succ_le (hR j hj))
    obtain ⟨t', ht'⟩ := ih (by omega) A (i :: R) (fun j hj hij => by have := key j hj hij; simp only [List.mem_cons]; tauto)
      (fun j hj => Nat.le_of_succ_le (hA j hj)) (by simpa using fun j hj => Nat.le_of_succ_le (hR j hj))
    refine ⟨.split i t t', ?_⟩
    simp [checkBranch, ht, ht', hnA, hnR, Nat.lt_of_succ_le hi']

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **T4.** For a box of two well-formed compatible models and `gap > 0`: some branch certificate for `gap` is accepted exactly when
the prediction has margin at least `δ * gap` for every weight function in the box. -/
theorem branch_iff {lo hi : SDem} (hD : lo.wf = true) (hB : isBox lo hi = true) {fired pred : List ℕ} {gap : ℕ} (hg : 0 < gap)
    {δ : K} (hδ : 0 < δ) :
    (∃ t, branchVerdict lo hi fired pred gap t = true) ↔
      ∀ u, InBox lo hi δ u → MarginAtLeast lo fired pred u (δ * gap) := by
  rw [box_margin_exact hB hδ (gap : K)]
  have cast : ∀ F W, ((gap : ℤ) ≤ cornerVal lo hi F W) ↔ (gap : K) ≤ (cornerVal lo hi F W : K) := fun F W => by
    rw [← Int.cast_natCast (R := K), Int.cast_le]
  constructor
  · rintro ⟨t, h⟩ F hF hne
    simp only [branchVerdict, branchVerdictWith, Bool.and_eq_true] at h
    obtain ⟨W, _, h1, h2, h3⟩ := checkBranch_sound hD t [] [] List.nodup_nil h.2.2 F hF hne (by simp) (by simp)
    exact ⟨W.toFinset, h1, h2, (cast F _).mp h3⟩
  · intro h
    obtain ⟨t, ht⟩ := checkBranch_complete (lo := lo) (hi := hi) (fired := fired) (pred := pred) (gap := gap)
      (bigWeight hi) lo.adj
      (fun F hF hne _ _ => let ⟨W, h1, h2, h3⟩ := h F hF hne; ⟨W, h1, h2, (cast F W).mpr h3⟩)
      lo.cols.size le_rfl [] [] (fun j hj hij => absurd hj (by omega)) (by simp) (by simp)
    exact ⟨t, by simp [branchVerdict, branchVerdictWith, hD, hB, hg, ht]⟩

/-- **Soundness**, in the form used in practice: an accepted tree proves that the decision holds on the box. -/
theorem branch_holdsOn {lo hi : SDem} {fired pred : List ℕ} {gap : ℕ} {t : BTree}
    (h : branchVerdict lo hi fired pred gap t = true) {δ : K} (hδ : 0 < δ) : HoldsOn lo fired pred (boxSet lo hi δ) := by
  have h' := h
  simp only [branchVerdict, branchVerdictWith, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨hD, hB⟩, hg, _⟩ := h'
  exact fun u hu => ⟨δ * gap, mul_pos hδ (by exact_mod_cast hg), (branch_iff hD hB hg hδ).mp ⟨t, h⟩ u hu⟩

end QecCert.Plain
