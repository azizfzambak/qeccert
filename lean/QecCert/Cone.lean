import QecCert.Branch
import QecCert.Farkas
import QecCert.ConeExec

/-!
# Certificates over all weights that finitely many models generate: soundness and completeness

The statements to read are `cone_holds_iff`, `cone_fails_iff` and `box_fails_iff`. For every model with whole weights, hyperedges and
several observables included: a decision holds on the set exactly when a tree proves it, and it fails strictly at some member exactly
when a tree refutes it. What is left over is a worst case with an exact tie (`cone_trichotomy`).
-/

namespace QecCert.Plain
open Finset

/-- The fault is on the unknown side. -/
def OnSide (D : SDem) (out : Bool) (pred : List ℕ) (F : Finset ℕ) : Prop := if out = true then ¬ Agrees D pred F else Agrees D pred F

/-- The fault explains the syndrome and is on the side of the witnesses. -/
def Witness (D : SDem) (out : Bool) (fired pred : List ℕ) (F : Finset ℕ) : Prop := Explains D fired F ∧ ¬ OnSide D out pred F

theorem witnessB_iff {D : SDem} {out : Bool} {fired pred W : List ℕ} :
    witnessB D out fired pred W = true ↔ W.Nodup ∧ Witness D out fired pred W.toFinset := by
  unfold witnessB Witness Explains
  rw [Bool.and_eq_true, Bool.and_eq_true, faultWf_iff]
  constructor
  · rintro ⟨⟨⟨hn, hb⟩, h1⟩, h2⟩
    refine ⟨hn, ⟨fun j hj => hb j (List.mem_toFinset.mp hj), by simpa using (matchesOn_iff hn _ _ _).mp h1⟩, ?_⟩
    have := matchesOn_iff (D := D) hn D.m D.k pred
    unfold OnSide Agrees
    rw [beq_iff_eq] at h2
    cases out
    · simp only [Bool.false_eq_true, ite_false]; rw [← this]; simp [h2]
    · simp only [ite_true, not_not]; rw [← this]; exact h2
  · rintro ⟨hn, ⟨hb, h1⟩, h2⟩
    refine ⟨⟨⟨hn, fun j hj => hb j (List.mem_toFinset.mpr hj)⟩, (matchesOn_iff hn _ _ _).mpr (by simpa using h1)⟩, ?_⟩
    have := matchesOn_iff (D := D) hn D.m D.k pred
    unfold OnSide Agrees at h2
    rw [beq_iff_eq]
    cases out
    · simp only [Bool.false_eq_true, ite_false] at h2; rw [← this] at h2; simpa using h2
    · simp only [ite_true, not_not] at h2; rw [← this] at h2; exact h2

/-- A packing on the system of the predicted class bounds every explanation in that class. -/
theorem same_bound {D : SDem} (hD : D.wf = true) {fired pred : List ℕ} {P : SPacking} {v : ℕ} (hs : shotWf D fired pred = true)
    (h : checkSame D D.adj (rhsBits D fired pred) P = some v) {G : Finset ℕ} (hG : Explains D fired G) (ha : Agrees D pred G) :
    v ≤ cost D G := by
  simp only [shotWf, Bool.and_eq_true] at hs
  have hf := sortedBelow_spec _ _ hs.1
  have hp := sortedBelow_spec _ _ hs.2
  obtain ⟨Q, hv, hQ⟩ := checkSame_spec D fired pred hf.1 P v h
  have := same_class_bound hQ ((consistent_iff hD (hf.2.imp fun h => Nat.ne_of_lt h) hG.1).mpr hG)
    ((class_iff hD (hp.2.imp fun h => Nat.ne_of_lt h) hG.1).mpr ha)
  rwa [weight_bits hG.1, hv] at this

theorem sideBound_sound {M : SDem} (hM : M.wf = true) {out : Bool} {fired pred : List ℕ} {Ps : List SPacking} {v : ℕ}
    (h : sideBound M M.adj out fired pred Ps = some v) {G : Finset ℕ} (hG : Explains M fired G) (hs : OnSide M out pred G) :
    v ≤ cost M G := by
  unfold sideBound at h
  cases out with
  | true =>
    simp only [ite_true] at h
    generalize hv : verdictWith _ _ _ _ _ = x at h
    cases x with
    | radiusOnly Γ =>
      injection h with h; subst h
      by_contra hlt
      exact hs (radius hM hv G hG (by omega))
    | _ => cases h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · split at h
      · rename_i hw
        exact same_bound hM hw h hG hs
      · cases h
    · cases h

/-! ## What a tree proves about one fault -/

/-- Some mix of witnesses is lighter than `G` on average, at every generator. -/
def Beaten (D : SDem) (gens : Gens) (out : Bool) (fired pred : List ℕ) (G : Finset ℕ) : Prop :=
  ∃ mix, mixOK D out fired pred mix = true ∧ ∀ g ∈ gens, lighter g mix (cost g.1 G) = true

/-- The generators have the mechanisms of `D`. -/
def Aligned (D : SDem) (gens : Gens) : Prop := ∀ g ∈ gens, ∃ M, g.1 = comb D M 0 1

theorem align_aligned (D : SDem) (gens : Gens) : Aligned D (align D gens) := by
  intro g hg
  obtain ⟨h, _, rfl⟩ := List.mem_map.mp hg
  exact ⟨_, rfl⟩

theorem lighter_mono {g : SDem × Bool} {mix : List (ℕ × List ℕ)} {v w : ℕ} (h : lighter g mix v = true) (hv : v ≤ w) :
    lighter g mix w = true := by
  unfold lighter at *
  rw [decide_eq_true_eq] at *
  exact h.trans (Nat.mul_le_mul_left _ hv)

theorem leafOK_sound {D : SDem} (hD : D.wf = true) {out : Bool} {fired pred : List ℕ} {mix : List (ℕ × List ℕ)} {A R : List ℕ}
    (hA : A.Nodup) {G : Finset ℕ} (hG : Explains D fired G) (hs : OnSide D out pred G) (hAG : ∀ j ∈ A, j ∈ G) (hRG : ∀ j ∈ R, j ∉ G) :
    ∀ (gens : Gens) (packs : List (List SPacking)), Aligned D gens → leafOK D D.adj out fired pred mix A (A ++ R) gens packs = true →
      ∀ g ∈ gens, lighter g mix (cost g.1 G) = true := by
  intro gens
  induction gens with
  | nil => intro _ _ _ g hg; cases hg
  | cons g gens ih =>
    intro packs hal h
    cases packs with
    | nil => cases h
    | cons Ps packs =>
      simp only [leafOK, Bool.and_eq_true] at h
      intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hg'
      swap
      · exact ih packs (fun g hg => hal g (List.mem_cons_of_mem _ hg)) h.2 g' hg'
      obtain ⟨M, hM⟩ := hal g' (List.mem_cons_self ..)
      have h1 := h.1
      split at h1
      swap
      · cases h1
      rename_i v hv
      have hsub : A.toFinset ⊆ G := fun j hj => hAG j (List.mem_toFinset.mp hj)
      set c := g'.1 with hc
      set B : SDem := { c with cols := Array.replicate c.cols.size ⟨[], bigWeight c⟩ }
      have hsize : c.cols.size = D.cols.size := by rw [hM, comb_size]
      have hadj : (relax c (bigWeight c) (A ++ R)).adj = D.adj := by rw [relax, corner_adj, hM, comb_adj]
      have hwf : (relax c (bigWeight c) (A ++ R)).wf = true := corner_wf c B (A ++ R) (by rw [hM]; exact comb_wf D M 0 1 hD)
      rw [← hadj] at hv
      have hex : Explains (relax c (bigWeight c) (A ++ R)) (residual D A 0 D.m fired) (G \ A.toFinset) := by
        rw [relax, corner_explains, hM, comb_explains]
        refine ⟨fun j hj => hG.1 j (mem_sdiff.mp hj).1, ?_⟩
        have := (residual_iff (D := D) hA hsub (off := 0) (n := D.m) (s := fired)).mpr (by simpa using hG.2)
        simpa using this
      have hside : OnSide (relax c (bigWeight c) (A ++ R)) out (residual D A D.m D.k pred) (G \ A.toFinset) := by
        have : Agrees (relax c (bigWeight c) (A ++ R)) (residual D A D.m D.k pred) (G \ A.toFinset) ↔ Agrees D pred G := by
          rw [relax, corner_agrees, hM, comb_agrees]; exact residual_iff hA hsub
        unfold OnSide at *
        rwa [this]
      have hcost : cost (relax c (bigWeight c) (A ++ R)) (G \ A.toFinset) = cost c (G \ A.toFinset) := by
        unfold cost
        refine sum_congr rfl fun j hj => ?_
        obtain ⟨h1, h2⟩ := mem_sdiff.mp hj
        have hj' : j < c.cols.size := by rw [hsize]; exact hG.1 j h1
        have h3 : j ∉ A ++ R := fun hm => (List.mem_append.mp hm).elim (fun h => h2 (List.mem_toFinset.mpr h)) fun h => hRG j h h1
        rw [relax, corner_col _ _ _ hj']; simp [h3]
      have hge := sideBound_sound hwf hv hex hside
      rw [hcost] at hge
      have hsum : cost c G = cost c (G \ A.toFinset) + cost c A.toFinset := (sum_sdiff hsub).symm
      exact lighter_mono h1 (by rw [costL_eq hA]; omega)

theorem done_fault' {n : ℕ} {A R : List ℕ} {G : Finset ℕ} (hall : ∀ j < n, j ∈ A ∨ j ∈ R) (hG : ∀ j ∈ G, j < n)
    (hAG : ∀ j ∈ A, j ∈ G) (hRG : ∀ j ∈ R, j ∉ G) : ((List.range n).filter A.contains).toFinset = G := by
  ext j
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.contains_iff_mem]
  exact ⟨fun h => hAG j h.2, fun h => ⟨hG j h, (hall j (hG j h)).resolve_right fun h' => hRG j h' h⟩⟩

theorem checkCone_sound {D : SDem} (hD : D.wf = true) {gens : Gens} (hal : Aligned D gens) {out : Bool} {fired pred : List ℕ} (t : CTree) :
    ∀ A R : List ℕ, A.Nodup → checkCone D gens D.adj out fired pred t A R = true →
      ∀ G, Explains D fired G → OnSide D out pred G → (∀ j ∈ A, j ∈ G) → (∀ j ∈ R, j ∉ G) → Beaten D gens out fired pred G := by
  induction t with
  | leaf mix packs =>
    intro A R hA h G hG hs hAG hRG
    simp only [checkCone, Bool.and_eq_true] at h
    exact ⟨mix, h.1, leafOK_sound hD hA hG hs hAG hRG gens packs hal h.2⟩
  | done mix =>
    intro A R _ h G hG hs hAG hRG
    simp only [checkCone, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.contains_iff_mem] at h
    obtain ⟨hall, h⟩ := h
    have hF := done_fault' hall hG.1 hAG hRG
    have hn : ((List.range D.cols.size).filter A.contains).Nodup := List.nodup_range.filter _
    have hw : ¬ witnessB D out fired pred ((List.range D.cols.size).filter A.contains) = true := by
      rw [witnessB_iff, hF]; exact fun h => h.2.2 hs
    rcases h with (h | h) | ⟨h, hle⟩
    · rw [Bool.not_eq_true', ← Bool.not_eq_true, matchesOn_iff hn, hF] at h
      exact absurd (by simpa using hG.2) h
    · refine absurd ?_ hw
      unfold witnessB
      rw [Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨faultWf_iff.mpr ⟨hn, fun j hj => hG.1 j (by rw [← hF]; exact List.mem_toFinset.mpr hj)⟩, ?_⟩, h⟩
      rw [matchesOn_iff hn, hF]; simpa using hG.2
    · refine ⟨mix, h, fun g hg => ?_⟩
      have := hle g hg
      rwa [costL_eq hn, hF] at this
  | split j t t' ih ih' =>
    intro A R hA h G hG hs hAG hRG
    simp only [checkCone, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨_, hjA⟩, _⟩, h1⟩, h2⟩ := h
    by_cases hj : j ∈ G
    · exact ih _ _ (List.nodup_cons.mpr ⟨hjA, hA⟩) h1 G hG hs (by simpa using ⟨hj, hAG⟩) hRG
    · exact ih' _ _ hA h2 G hG hs hAG (by simpa using ⟨hj, hRG⟩)

/-- If every fault on the unknown side is beaten, some tree is accepted. -/
theorem checkCone_complete {D : SDem} {gens : Gens} {out : Bool} {fired pred : List ℕ} (adj : Array (List ℕ))
    (hb : ∀ G, Explains D fired G → OnSide D out pred G → Beaten D gens out fired pred G) :
    ∀ i ≤ D.cols.size, ∀ A R : List ℕ, (∀ j < D.cols.size, i ≤ j → j ∈ A ∨ j ∈ R) → (∀ j ∈ A, i ≤ j) → (∀ j ∈ R, i ≤ j) →
      ∃ t, checkCone D gens adj out fired pred t A R = true := by
  intro i
  induction i with
  | zero =>
    intro _ A R hall _ _
    have hn : ((List.range D.cols.size).filter A.contains).Nodup := List.nodup_range.filter _
    set F := (List.range D.cols.size).filter A.contains with hF
    have hbd : ∀ j ∈ F, j < D.cols.size := fun j hj => by
      simp only [hF, List.mem_filter, List.mem_range] at hj; exact hj.1
    by_cases h1 : matchesOn D F 0 D.m fired = true
    · by_cases h2 : (matchesOn D F D.m D.k pred == out) = true
      · refine ⟨.done [], ?_⟩
        simp only [checkCone, ← hF, h2, Bool.or_true, Bool.true_or, Bool.and_true]
        simpa using hall
      · have hE : Explains D fired F.toFinset :=
          ⟨fun j hj => hbd j (List.mem_toFinset.mp hj), by simpa using (matchesOn_iff hn _ _ _).mp h1⟩
        have hS : OnSide D out pred F.toFinset := by
          by_contra hs
          have := witnessB_iff.mpr ⟨hn, hE, hs⟩
          simp only [witnessB, Bool.and_eq_true] at this
          exact h2 this.2
        obtain ⟨mix, hm, hl⟩ := hb _ hE hS
        refine ⟨.done mix, ?_⟩
        have hl' : (gens.all fun g => lighter g mix (costL g.1 F)) = true :=
          List.all_eq_true.mpr fun g hg => by rw [costL_eq hn]; exact hl g hg
        simp only [checkCone, ← hF, hm, hl', Bool.and_true, Bool.or_true]
        simpa using hall
    · refine ⟨.done [], ?_⟩
      simp only [checkCone, ← hF, h1, Bool.not_false, Bool.true_or, Bool.and_true]
      simpa using hall
  | succ i ih =>
    intro hi' A R hall hA hR
    have hnA : i ∉ A := fun h => by have := hA i h; omega
    have hnR : i ∉ R := fun h => by have := hR i h; omega
    have key : ∀ j < D.cols.size, i ≤ j → j = i ∨ j ∈ A ∨ j ∈ R := fun j hj hij => by
      rcases Nat.eq_or_lt_of_le hij with h | h
      · exact .inl h.symm
      · exact .inr (hall j hj h)
    obtain ⟨t, ht⟩ := ih (by omega) (i :: A) R (fun j hj hij => by have := key j hj hij; simp only [List.mem_cons]; tauto)
      (by simpa using fun j hj => Nat.le_of_succ_le (hA j hj)) (fun j hj => Nat.le_of_succ_le (hR j hj))
    obtain ⟨t', ht'⟩ := ih (by omega) A (i :: R) (fun j hj hij => by have := key j hj hij; simp only [List.mem_cons]; tauto)
      (fun j hj => Nat.le_of_succ_le (hA j hj)) (by simpa using fun j hj => Nat.le_of_succ_le (hR j hj))
    refine ⟨.split i t t', ?_⟩
    simp [checkCone, ht, ht', hnA, hnR, Nat.lt_of_succ_le hi']

theorem checkCone_iff {D : SDem} (hD : D.wf = true) {gens : Gens} (hal : Aligned D gens) {out : Bool} {fired pred : List ℕ} :
    (∃ t, checkCone D gens D.adj out fired pred t [] [] = true) ↔
      ∀ G, Explains D fired G → OnSide D out pred G → Beaten D gens out fired pred G :=
  ⟨fun ⟨t, h⟩ G hG hs => checkCone_sound hD hal t [] [] List.nodup_nil h G hG hs (by simp) (by simp),
    fun h => checkCone_complete D.adj h D.cols.size le_rfl [] [] (fun j hj hij => absurd hj (by omega)) (by simp) (by simp)⟩

/-! ## The set of weights -/

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- All combinations `∑ c t * gens t` with `c t ≥ 0`, and `c t > 0` for some point. -/
def genSet (gens : Gens) : Set (ℕ → K) :=
  { u | ∃ c : Fin gens.length → K, (∀ t, 0 ≤ c t) ∧ (∃ t, gens[t].2 = true ∧ 0 < c t) ∧ u = fun j => ∑ t, c t * ((gens[t].1.col j).w : K) }

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem ucost_gen (gens : Gens) (c : Fin gens.length → K) (F : Finset ℕ) :
    ucost (fun j => ∑ t, c t * ((gens[t].1.col j).w : K)) F = ∑ t, c t * (cost gens[t].1 F : K) := by
  unfold ucost cost
  rw [sum_comm]
  exact sum_congr rfl fun t _ => by push_cast; rw [mul_sum]

theorem mixCost_eq {D M : SDem} {out : Bool} {fired pred : List ℕ} : ∀ {mix : List (ℕ × List ℕ)}, (∀ p ∈ mix, witnessB D out fired pred p.2 = true) →
    mixCost M mix = (mix.map fun p => p.1 * cost M p.2.toFinset).sum
  | [], _ => rfl
  | p :: mix, h => by
    have h1 := (witnessB_iff.mp (h p (List.mem_cons_self ..))).1
    have h2 := mixCost_eq (M := M) (mix := mix) fun p hp => h p (List.mem_cons_of_mem _ hp)
    unfold mixCost at *
    rw [List.map_cons, List.sum_cons, h2, costL_eq h1, List.map_cons, List.sum_cons]

/-- One fault is beaten by a mix exactly when at every weight function of the set some witness is lighter. The direction from right to
left is Farkas' lemma. -/
theorem beaten_iff {D : SDem} {gens : Gens} (hp : ∃ g ∈ gens, g.2 = true) {out : Bool} {fired pred : List ℕ} {G : Finset ℕ} :
    Beaten D gens out fired pred G ↔ ∀ u ∈ genSet (K := K) gens, ∃ W, Witness D out fired pred W ∧ ucost u W < ucost u G := by
  classical
  constructor
  · rintro ⟨mix, hm, hl⟩ u ⟨c, hc, ⟨t₀, ht₀, hct₀⟩, rfl⟩
    simp only [mixOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hm
    obtain ⟨hΛ, hw⟩ := hm
    by_contra hno
    push Not at hno
    simp only [ucost_gen] at hno
    -- at every generator the mix is not heavier than `G`, at `t₀` it is lighter
    have key : ∀ t : Fin gens.length, ((mix.map fun p => p.1 * cost gens[t].1 p.2.toFinset).sum : K) + (if gens[t].2 = true then 1 else 0)
        ≤ mixTotal mix * cost gens[t].1 G := fun t => by
      have := hl gens[t] (List.getElem_mem _)
      unfold lighter at this
      rw [decide_eq_true_eq, mixCost_eq hw] at this
      exact_mod_cast this
    have h1 : ∑ t, c t * (((mix.map fun p => p.1 * cost gens[t].1 p.2.toFinset).sum : ℕ) : K) <
        ∑ t, c t * (mixTotal mix * cost gens[t].1 G : K) := by
      refine sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left ?_ (hc t)) ⟨t₀, mem_univ _, mul_lt_mul_of_pos_left ?_ hct₀⟩
      · have := key t; split at this <;> linarith
      · have := key t₀; rw [ite_eq_left ht₀] at this; linarith
    have h2 : ∑ t, c t * (mixTotal mix * cost gens[t].1 G : K) = mixTotal mix * ∑ t, c t * (cost gens[t].1 G : K) := by
      rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
    have h3 : ∀ mix' : List (ℕ × List ℕ), (∀ p ∈ mix', witnessB D out fired pred p.2 = true) →
        (mixTotal mix' : K) * ∑ t, c t * (cost gens[t].1 G : K) ≤
          ∑ t, c t * (((mix'.map fun p => p.1 * cost gens[t].1 p.2.toFinset).sum : ℕ) : K) := by
      intro mix'
      induction mix' with
      | nil => intro _; simp [mixTotal]
      | cons p mix' ih =>
        intro h
        have h4 := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
        have h5 := hno _ (witnessB_iff.mp (h p (List.mem_cons_self ..))).2
        have h6 : (p.1 : K) * ∑ t, c t * (cost gens[t].1 G : K) ≤ p.1 * ∑ t, c t * (cost gens[t].1 p.2.toFinset : K) :=
          mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
        have h7 : ∑ t, c t * ((((p :: mix').map fun p => p.1 * cost gens[t].1 p.2.toFinset).sum : ℕ) : K) =
            p.1 * ∑ t, c t * (cost gens[t].1 p.2.toFinset : K) +
              ∑ t, c t * (((mix'.map fun p => p.1 * cost gens[t].1 p.2.toFinset).sum : ℕ) : K) := by
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun t _ => ?_
          rw [List.map_cons, List.sum_cons]; push_cast; ring
        have h8 : (mixTotal (p :: mix') : K) = p.1 + mixTotal mix' := by unfold mixTotal; simp
        rw [h7, h8, add_mul]; linarith
    have := h3 mix hw
    rw [h2] at h1
    linarith
  · intro h
    let S := (range D.cols.size).powerset.filter (Witness D out fired pred)
    let a : Fin gens.length → S → ℤ := fun t W => (cost gens[t].1 G : ℤ) - cost gens[t].1 W.1
    rcases Farkas.alternative (fun t => gens[t].2 = true) a with ⟨n, hn⟩ | ⟨c, ⟨t₀, ht₀, hc₀⟩, hc⟩
    · let mix : List (ℕ × List ℕ) := (univ : Finset S).toList.map fun W => (n W, W.1.toList)
      have hsum : ∀ f : S → ℕ, ((univ : Finset S).toList.map f).sum = ∑ W, f W := fun f => sum_map_toList _ _
      have hw : ∀ p ∈ mix, witnessB D out fired pred p.2 = true := fun p hp => by
        obtain ⟨W, _, rfl⟩ := List.mem_map.mp hp
        exact witnessB_iff.mpr ⟨W.1.nodup_toList, by rw [toList_toFinset]; exact (mem_filter.mp W.2).2⟩
      have hT : mixTotal mix = ∑ W, n W := by
        unfold mixTotal; rw [List.map_map]; exact hsum _
      have hC : ∀ M, mixCost M mix = ∑ W, n W * cost M W.1 := fun M => by
        rw [mixCost_eq hw, List.map_map, ← hsum]
        exact congrArg List.sum (List.map_congr_left fun W _ => by simp [toList_toFinset])
      have hrow : ∀ t, ∑ W, (n W : ℤ) * a t W = (mixTotal mix * cost gens[t].1 G : ℕ) - (mixCost gens[t].1 mix : ℕ) := fun t => by
        rw [hT, hC]; push_cast
        simp only [a, mul_sub, sum_sub_distrib, sum_mul]
      refine ⟨mix, ?_, fun g hg => ?_⟩
      · obtain ⟨g, hg, hg2⟩ := hp
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hg
        have := (hn ⟨t, ht⟩).1 hg2
        simp only [mixOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨?_, hw⟩
        by_contra h0
        have h0' : ∑ W, n W = 0 := by rw [← hT]; omega
        have h1 : ∀ W, n W = 0 := fun W => (sum_eq_zero_iff.mp h0') W (mem_univ _)
        simp [h1] at this
      · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hg
        have h1 := hn ⟨t, ht⟩
        rw [hrow] at h1
        unfold lighter
        rw [decide_eq_true_eq]
        simp only [Fin.getElem_fin] at h1
        split
        · rename_i hs; have := h1.1 hs; omega
        · have := h1.2; omega
    · exfalso
      obtain ⟨W, hW, hlt⟩ := h _ ⟨fun t => (c t : K), fun t => Nat.cast_nonneg _, ⟨t₀, ht₀, Nat.cast_pos.mpr hc₀⟩, rfl⟩
      rw [ucost_gen, ucost_gen] at hlt
      have hWS : W ∈ S := mem_filter.mpr ⟨mem_powerset.mpr fun j hj => mem_range.mpr (hW.1.1 j hj), hW⟩
      have := hc ⟨W, hWS⟩
      have h1 : ((∑ t, (c t : ℤ) * a t ⟨W, hWS⟩ : ℤ) : K) = ∑ t, (c t : K) * (cost gens[t].1 G : K) - ∑ t, (c t : K) * (cost gens[t].1 W : K) := by
        rw [← sum_sub_distrib]; push_cast; exact sum_congr rfl fun t _ => by simp only [a]; push_cast; ring
      have h2 : ((∑ t, (c t : ℤ) * a t ⟨W, hWS⟩ : ℤ) : K) ≤ 0 := by exact_mod_cast this
      rw [h1] at h2; linarith

/-! ## The statements -/

/-- The decision fails strictly somewhere in `U`: one explanation outside the class is lighter than every one inside. -/
def FailsStrictlyIn (D : SDem) (fired pred : List ℕ) (U : Set (ℕ → K)) : Prop :=
  ∃ u ∈ U, ∃ F, Explains D fired F ∧ ¬ Agrees D pred F ∧ ∀ W, Explains D fired W → Agrees D pred W → ucost u F < ucost u W

theorem align_cost {D : SDem} {g : SDem × Bool} {F : Finset ℕ} (hF : ∀ j ∈ F, j < D.cols.size) :
    cost (comb D g.1 0 1) F = cost g.1 F := by
  unfold cost
  exact sum_congr rfl fun j hj => by rw [comb_col _ _ _ _ (hF j hj)]; simp

/-- Aligning changes no weight of a fault. -/
theorem beaten_align {D : SDem} {gens : Gens} {out : Bool} {fired pred : List ℕ} {G : Finset ℕ} (hG : ∀ j ∈ G, j < D.cols.size) :
    Beaten D (align D gens) out fired pred G ↔ Beaten D gens out fired pred G := by
  unfold Beaten
  refine exists_congr fun mix => and_congr_right fun hm => ?_
  simp only [mixOK, Bool.and_eq_true, List.all_eq_true] at hm
  have key : ∀ g : SDem × Bool, lighter (comb D g.1 0 1, g.2) mix (cost (comb D g.1 0 1) G) = lighter g mix (cost g.1 G) := fun g => by
    unfold lighter
    rw [align_cost hG, mixCost_eq hm.2, mixCost_eq hm.2]
    have : (mix.map fun p => p.1 * cost (comb D g.1 0 1) p.2.toFinset) = mix.map fun p => p.1 * cost g.1 p.2.toFinset :=
      List.map_congr_left fun p hp => by rw [align_cost (witnessB_iff.mp (hm.2 p hp)).2.1.1]
    rw [this]
  unfold align
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, key]

theorem coneTree_iff {D : SDem} (hD : D.wf = true) {gens : Gens} (hp : ∃ g ∈ gens, g.2 = true) {out : Bool} {fired pred : List ℕ} :
    (∃ t, checkCone D (align D gens) D.adj out fired pred t [] [] = true) ↔
      ∀ G, Explains D fired G → OnSide D out pred G →
        ∀ u ∈ genSet (K := K) gens, ∃ W, Witness D out fired pred W ∧ ucost u W < ucost u G := by
  rw [checkCone_iff hD (align_aligned D gens)]
  exact forall_congr' fun G => forall_congr' fun hG => forall_congr' fun _ => (beaten_align hG.1).trans (beaten_iff hp)

/-- **Holding is certified exactly.** `gens` are models with whole weights, at least one of them a point. Some tree is accepted if and
only if the decision holds for every weight function in the set that they generate. -/
theorem cone_holds_iff {D : SDem} (hD : D.wf = true) {gens : Gens} (hp : ∃ g ∈ gens, g.2 = true) {fired pred : List ℕ} :
    (∃ t, coneVerdict D gens fired pred t = true) ↔ HoldsOn D fired pred (genSet (K := K) gens) := by
  have h1 : (∃ t, coneVerdict D gens fired pred t = true) ↔ ∃ t, checkCone D (align D gens) D.adj true fired pred t [] [] = true := by
    refine exists_congr fun t => ?_
    unfold coneVerdict
    rw [Bool.and_eq_true, Bool.and_eq_true, List.any_eq_true]
    exact ⟨fun h => h.2, fun h => ⟨⟨hD, hp⟩, h⟩⟩
  rw [h1, coneTree_iff (K := K) hD hp]
  constructor
  · intro h u hu
    refine holds_iff_lightest.mpr fun G hG => ?_
    by_contra hne
    obtain ⟨W, hW, hlt⟩ := h G hG.1 hne u hu
    exact absurd (hG.2 W hW.1) (not_le.mpr hlt)
  · intro h G hG hs u hu
    obtain ⟨v, hv, hm⟩ := h u hu
    obtain ⟨W, hW, hWa, hle⟩ := hm G hG hs
    exact ⟨W, ⟨hW, fun hn => hn hWa⟩, by linarith⟩

omit [IsStrictOrderedRing K] in
theorem exists_lightest_outside {D : SDem} {fired pred : List ℕ} (u : ℕ → K) (h : ∃ F, Explains D fired F ∧ ¬ Agrees D pred F) :
    ∃ F, (Explains D fired F ∧ ¬ Agrees D pred F) ∧ ∀ G, Explains D fired G → ¬ Agrees D pred G → ucost u F ≤ ucost u G := by
  classical
  let S := (range D.cols.size).powerset.filter fun F => Explains D fired F ∧ ¬ Agrees D pred F
  have hS : ∀ F, Explains D fired F → ¬ Agrees D pred F → F ∈ S := fun F h1 h2 =>
    mem_filter.mpr ⟨mem_powerset.mpr fun j hj => mem_range.mpr (h1.1 j hj), h1, h2⟩
  obtain ⟨F, h1, h2⟩ := h
  obtain ⟨G, hG, hmin⟩ := S.exists_min_image (ucost u) ⟨F, hS F h1 h2⟩
  exact ⟨G, (mem_filter.mp hG).2, fun H h1 h2 => hmin H (hS H h1 h2)⟩

theorem mem_genSet_single {M : SDem} {u : ℕ → K} : u ∈ genSet (K := K) [(M, true)] ↔ ∃ c : K, 0 < c ∧ u = fun j => c * ((M.col j).w : K) := by
  constructor
  · rintro ⟨c, _, ⟨t, _, ht⟩, rfl⟩
    refine ⟨c 0, ?_, ?_⟩
    · have : t = 0 := Subsingleton.elim (α := Fin 1) _ _
      rwa [this] at ht
    · funext j; exact Fin.sum_univ_one fun t : Fin 1 => c t * ((([(M, true)] : Gens)[t].1.col j).w : K)
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun _ => c, fun _ => hc.le, ⟨0, rfl, hc⟩, ?_⟩
    funext j; exact (Fin.sum_univ_one fun t : Fin 1 => c * ((([(M, true)] : Gens)[t].1.col j).w : K)).symm

/-- A fault outside the class that is lighter at `M` than every fault inside can be shown to the checker. -/
theorem point_refutes_of {D : SDem} (hD : D.wf = true) (M : SDem) {fired pred : List ℕ} {F : Finset ℕ} (hF : Explains D fired F)
    (hne : ¬ Agrees D pred F) (hall : ∀ W, Explains D fired W → Agrees D pred W →
      ucost (fun j => ((M.col j).w : K)) F < ucost (fun j => ((M.col j).w : K)) W) :
    ∃ t, pointRefutes D M fired pred F.toList t = true := by
  have hp : ∃ g ∈ [(M, true)], g.2 = true := ⟨_, List.mem_singleton_self _, rfl⟩
  have tree := coneTree_iff (K := K) hD hp (out := false) (fired := fired) (pred := pred)
  have hw : ∀ F, Witness D false fired pred F ↔ Explains D fired F ∧ ¬ Agrees D pred F := fun F => by simp [Witness, OnSide]
  obtain ⟨t, ht⟩ := tree.mpr fun W hW ha u hu => by
    obtain ⟨c, hc, rfl⟩ := mem_genSet_single.mp hu
    refine ⟨F, (hw F).mpr ⟨hF, hne⟩, ?_⟩
    have := hall W hW (by simpa [OnSide] using ha)
    have e : ∀ H : Finset ℕ, ucost (fun j => c * ((M.col j).w : K)) H = c * ucost (fun j => ((M.col j).w : K)) H := fun H => by
      simp only [ucost, mul_sum]
    rw [e, e]; exact mul_lt_mul_of_pos_left this hc
  refine ⟨t, ?_⟩
  simp only [pointRefutes, Bool.and_eq_true]
  exact ⟨⟨hD, witnessB_iff.mpr ⟨F.nodup_toList, by rw [toList_toFinset]; exact (hw F).mpr ⟨hF, hne⟩⟩⟩, ht⟩

theorem point_refutes_iff {D : SDem} (hD : D.wf = true) (M : SDem) {fired pred : List ℕ} :
    (∃ F t, pointRefutes D M fired pred F t = true) ↔
      FailsStrictlyIn D fired pred {fun j => ((M.col j).w : K)} := by
  have hp : ∃ g ∈ [(M, true)], g.2 = true := ⟨_, List.mem_singleton_self _, rfl⟩
  have tree := coneTree_iff (K := K) hD hp (out := false) (fired := fired) (pred := pred)
  have hw : ∀ F, Witness D false fired pred F ↔ Explains D fired F ∧ ¬ Agrees D pred F := fun F => by simp [Witness, OnSide]
  have one : (fun j => ((M.col j).w : K)) ∈ genSet (K := K) [(M, true)] := mem_genSet_single.mpr ⟨1, one_pos, by simp⟩
  constructor
  · rintro ⟨F, t, h⟩
    simp only [pointRefutes, Bool.and_eq_true] at h
    obtain ⟨F₀, h0, hmin⟩ := exists_lightest_outside (fun j => ((M.col j).w : K)) ⟨_, (hw _).mp (witnessB_iff.mp h.1.2).2⟩
    refine ⟨_, rfl, F₀, h0.1, h0.2, fun W hW ha => ?_⟩
    obtain ⟨G, hG, hlt⟩ := tree.mp ⟨t, h.2⟩ W hW (by simpa [OnSide] using ha) _ one
    exact (hmin G ((hw G).mp hG).1 ((hw G).mp hG).2).trans_lt hlt
  · rintro ⟨_, rfl, F, hF, hne, hall⟩
    exact ⟨F.toList, point_refutes_of hD M hF hne hall⟩

theorem combo_ucost {D : SDem} {gens : Gens} {c : List ℕ} (hc : c.length = gens.length) {F : Finset ℕ} (hF : ∀ j ∈ F, j < D.cols.size) :
    ucost (fun j => (((combo D gens c).col j).w : K)) F = ∑ t : Fin gens.length, ((c[(t : ℕ)]'(t.2.trans_eq hc.symm) : ℕ) : K) * (cost gens[t].1 F : K) := by
  rw [← ucost_gen]
  unfold ucost
  refine sum_congr rfl fun j hj => ?_
  have h1 : ((combo D gens c).col j).w = ((c.zip gens).map fun p => p.1 * (p.2.1.col j).w).sum := by
    simp [combo, SDem.col, Array.getD, hF j hj]
  beta_reduce
  rw [h1, ← Fin.sum_univ_getElem]
  push_cast
  have hl : ((c.zip gens).map fun p => p.1 * (p.2.1.col j).w).length = gens.length := by simp [hc]
  refine (Fintype.sum_equiv (finCongr hl) _ _ fun t => ?_)
  simp

/-- **Failing is certified exactly.** Some model `∑ c t * gens t` of the set, with whole `c`, and some tree refute the decision if and only
if it fails strictly for some weight function of the set, real ones included. -/
theorem cone_fails_iff {D : SDem} (hD : D.wf = true) {gens : Gens} {fired pred : List ℕ} :
    (∃ c F t, coneRefutes D gens fired pred c F t = true) ↔ FailsStrictlyIn D fired pred (genSet (K := K) gens) := by
  classical
  constructor
  · rintro ⟨c, F, t, h⟩
    simp only [coneRefutes, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hc, p, hp, h0, h1⟩, h2⟩ := h
    obtain ⟨_, rfl, F, hF, hne, hall⟩ := (point_refutes_iff (K := K) hD (combo D gens c)).mp ⟨F, t, h2⟩
    obtain ⟨t₀, ht₀, rfl⟩ := List.getElem_of_mem hp
    have hl : t₀ < gens.length := by simp at ht₀; omega
    refine ⟨_, ⟨fun t => ((c[(t : ℕ)]'(t.2.trans_eq hc.symm) : ℕ) : K), fun t => Nat.cast_nonneg _, ⟨⟨t₀, hl⟩, ?_, ?_⟩, rfl⟩, F, hF, hne, fun W hW ha => ?_⟩
    · simpa using h1
    · simpa using h0
    · rw [ucost_gen, ucost_gen, ← combo_ucost hc hF.1, ← combo_ucost hc hW.1]; exact hall W hW ha
  · rintro ⟨_, ⟨k, hk, ⟨t₀, ht₀, hk₀⟩, rfl⟩, F, hF, hne, hall⟩
    let S := (range D.cols.size).powerset.filter fun W => Explains D fired W ∧ Agrees D pred W
    -- one row for every inside fault, and one that asks for a share of some point
    let a : Option S → Fin gens.length → ℤ := fun r t => match r with
      | none => if gens[t].2 = true then 1 else 0
      | some W => (cost gens[t].1 W.1 : ℤ) - cost gens[t].1 F
    have hpos : ∀ r, 0 < ∑ t, k t * (a r t : K) := by
      rintro (_ | W)
      · refine sum_pos' (fun t _ => mul_nonneg (hk t) ?_) ⟨t₀, mem_univ _, ?_⟩
        · simp only [a]; split <;> simp
        · simp only [a, ht₀, ite_true]; simpa using hk₀
      · have := hall W.1 (mem_filter.mp W.2).2.1 (mem_filter.mp W.2).2.2
        rw [ucost_gen, ucost_gen] at this
        have e : ∑ t, k t * (a (some W) t : K) = ∑ t, k t * (cost gens[t].1 W.1 : K) - ∑ t, k t * (cost gens[t].1 F : K) := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun t _ => by simp only [a]; push_cast; ring
        rw [e]; linarith
    rcases Farkas.alternative (fun _ => True) a with ⟨n, hn⟩ | ⟨c, ⟨r₀, _, hr₀⟩, hc⟩
    · let c := List.ofFn n
      have hc : c.length = gens.length := by simp [c]
      have hct : ∀ t : Fin gens.length, c[(t : ℕ)]'(t.2.trans_eq hc.symm) = n t := fun t => by simp [c]
      have hf : FailsStrictlyIn (K := K) D fired pred {fun j => (((combo D gens c).col j).w : K)} := by
        refine ⟨_, rfl, F, hF, hne, fun W hW ha => ?_⟩
        have hWS : W ∈ S := mem_filter.mpr ⟨mem_powerset.mpr fun j hj => mem_range.mpr (hW.1 j hj), hW, ha⟩
        have := (hn (some ⟨W, hWS⟩)).1 trivial
        rw [combo_ucost hc hF.1, combo_ucost hc hW.1]
        simp only [hct]
        have h1 : (0 : K) < ((∑ t, (n t : ℤ) * a (some ⟨W, hWS⟩) t : ℤ) : K) := by exact_mod_cast this
        have e : ((∑ t, (n t : ℤ) * a (some ⟨W, hWS⟩) t : ℤ) : K) = ∑ t, (n t : K) * (cost gens[t].1 W : K) - ∑ t, (n t : K) * (cost gens[t].1 F : K) := by
          rw [← sum_sub_distrib]; push_cast; exact sum_congr rfl fun t _ => by simp only [a]; push_cast; ring
        rw [e] at h1; linarith
      obtain ⟨F', t, ht⟩ := (point_refutes_iff (K := K) hD _).mpr hf
      refine ⟨c, F', t, ?_⟩
      simp only [coneRefutes, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
      refine ⟨⟨hc, ?_⟩, ht⟩
      have h1 := (hn none).1 trivial
      obtain ⟨t, _, h2⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : Fin gens.length => (0 : ℤ)) (by simpa using h1)
      have h3 : gens[t].2 = true := by
        by_contra h; simp only [a, h] at h2; simp at h2
      have h4 : 0 < n t := by
        rcases Nat.eq_zero_or_pos (n t) with h | h
        · rw [h] at h2; simp at h2
        · exact h
      have ht' : (t : ℕ) < (c.zip gens).length := by simp [hc]
      exact ⟨(c.zip gens)[(t : ℕ)], List.getElem_mem _, by simpa [c] using h4, by simpa using h3⟩
    · exfalso
      have h1 : ∑ t, k t * ∑ r, (c r : K) * (a r t : K) ≤ 0 := sum_nonpos fun t _ => mul_nonpos_of_nonneg_of_nonpos (hk t) (by
        have := hc t; exact_mod_cast this)
      have h2 : ∑ t, k t * ∑ r, (c r : K) * (a r t : K) = ∑ r, (c r : K) * ∑ t, k t * (a r t : K) := by
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun r _ => sum_congr rfl fun t _ => by ring
      have h3 : 0 < ∑ r, (c r : K) * ∑ t, k t * (a r t : K) :=
        sum_pos' (fun r _ => mul_nonneg (Nat.cast_nonneg _) (hpos r).le) ⟨r₀, mem_univ _, mul_pos (Nat.cast_pos.mpr hr₀) (hpos r₀)⟩
      linarith

/-- **Failing in a box is certified exactly**, at the corner of one outside fault. -/
theorem box_fails_iff {lo hi : SDem} (hD : lo.wf = true) (hB : isBox lo hi = true) {fired pred : List ℕ} {δ : K} (hδ : 0 < δ) :
    (∃ F t, boxRefutes lo hi fired pred F t = true) ↔ FailsStrictlyIn lo fired pred (boxSet lo hi δ) := by
  have hle : lo.cols.size = hi.cols.size ∧ ∀ j < lo.cols.size, (lo.col j).w ≤ (hi.col j).w := by
    simp only [isBox, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hB
    exact ⟨hB.1.2, fun j hj => (hB.2 j hj).2⟩
  have scale : ∀ (M : SDem) (H : Finset ℕ), ucost (fun j => δ * ((M.col j).w : K)) H = δ * ucost (fun j => ((M.col j).w : K)) H := fun M H => by
    simp only [ucost, mul_sum]
  constructor
  · rintro ⟨F, t, h⟩
    simp only [boxRefutes, Bool.and_eq_true] at h
    obtain ⟨_, rfl, G, hG, hne, hall⟩ := (point_refutes_iff (K := K) hD _).mp ⟨F, t, h.2⟩
    refine ⟨fun j => δ * (((corner hi lo F).col j).w : K), fun j hj => ?_, G, hG, hne, fun W hW ha => ?_⟩
    · beta_reduce
      rw [corner_col hi lo F (hle.1 ▸ hj)]
      have := hle.2 j hj
      simp only
      split
      · exact ⟨le_rfl, mul_le_mul_of_nonneg_left (by exact_mod_cast this) hδ.le⟩
      · exact ⟨mul_le_mul_of_nonneg_left (by exact_mod_cast this) hδ.le, le_rfl⟩
    · rw [scale, scale]; exact mul_lt_mul_of_pos_left (hall W hW ha) hδ
  · rintro ⟨u, hu, F, hF, hne, hall⟩
    obtain ⟨t, ht⟩ := point_refutes_of (K := K) hD (corner hi lo F.toList) hF hne fun W hW ha => by
        -- moving from `u` to the corner of `F` helps `F` against every `W`
        have h1 := hall W hW ha
        have h2 := ucost_sub u W F
        have h3 := ucost_sub (fun j => δ * (((corner hi lo F.toList).col j).w : K)) W F
        have h4 : ∑ j ∈ W.filter (· ∉ F), u j ≤ ∑ j ∈ W.filter (· ∉ F), δ * (((corner hi lo F.toList).col j).w : K) :=
          sum_le_sum fun j hj => by
            obtain ⟨h5, h6⟩ := mem_filter.mp hj
            rw [corner_col hi lo _ (hle.1 ▸ hW.1 j h5)]
            simp only [mem_toList, h6, ite_false]
            exact (hu j (hW.1 j h5)).2
        have h5 : ∑ j ∈ F.filter (· ∉ W), δ * (((corner hi lo F.toList).col j).w : K) ≤ ∑ j ∈ F.filter (· ∉ W), u j :=
          sum_le_sum fun j hj => by
            obtain ⟨h5, _⟩ := mem_filter.mp hj
            rw [corner_col hi lo _ (hle.1 ▸ hF.1 j h5)]
            simp only [mem_toList, h5, ite_true]
            exact (hu j (hF.1 j h5)).1
        rw [scale, scale] at h3
        have h6 : 0 < δ * (ucost (fun j => (((corner hi lo F.toList).col j).w : K)) W - ucost (fun j => (((corner hi lo F.toList).col j).w : K)) F) := by
          rw [mul_sub]; linarith
        have := (mul_pos_iff_of_pos_left hδ).mp h6
        linarith
    exact ⟨F.toList, t, by simp only [boxRefutes, Bool.and_eq_true]; exact ⟨hB, ht⟩⟩

/-- What neither side certifies: the decision holds nowhere worse than with an exact tie, and a tie occurs. -/
theorem cone_trichotomy {D : SDem} (hD : D.wf = true) {gens : Gens} (hp : ∃ g ∈ gens, g.2 = true) {fired pred : List ℕ} :
    (∃ t, coneVerdict D gens fired pred t = true) ∨ (∃ c F t, coneRefutes D gens fired pred c F t = true) ∨
      ((∀ u ∈ genSet (K := K) gens, ∀ F, Explains D fired F → ¬ Agrees D pred F → ∃ W, Explains D fired W ∧ Agrees D pred W ∧ ucost u W ≤ ucost u F) ∧
        ∃ u ∈ genSet (K := K) gens, ∃ F W, Explains D fired F ∧ ¬ Agrees D pred F ∧ Explains D fired W ∧ Agrees D pred W ∧
          LightestFor D fired u F ∧ LightestFor D fired u W) := by
  rw [cone_holds_iff (K := K) hD hp, cone_fails_iff (K := K) hD]
  by_cases h1 : HoldsOn D fired pred (genSet (K := K) gens)
  · exact .inl h1
  by_cases h2 : FailsStrictlyIn D fired pred (genSet (K := K) gens)
  · exact .inr (.inl h2)
  refine .inr (.inr ?_)
  have h3 : ∀ u ∈ genSet (K := K) gens, ∀ F, Explains D fired F → ¬ Agrees D pred F →
      ∃ W, Explains D fired W ∧ Agrees D pred W ∧ ucost u W ≤ ucost u F := fun u hu F hF hne => by
    by_contra hno
    push Not at hno
    exact h2 ⟨u, hu, F, hF, hne, hno⟩
  refine ⟨h3, ?_⟩
  obtain ⟨u, hu, F, hF, hne⟩ := failsIn_iff_not_holdsOn.mpr h1
  obtain ⟨W, hW, ha, hle⟩ := h3 u hu F hF.1 hne
  exact ⟨u, hu, F, W, hF.1, hne, hW, ha, hF, hW, fun G hG => hle.trans (hF.2 G hG)⟩

end QecCert.Plain
