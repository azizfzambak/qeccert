import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.Sublists
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Certified class masses from a pruned forward recursion

Independent mechanisms `(f, r)` flip a parity vector by `f : G` with odds `r ≥ 0`. The weight of a logical
class is the sum, over all sets of mechanisms with the observed syndrome and that logical value, of the product
of their odds (`mass`). A decoder that works through the mechanisms in order, closes detectors on the way and
throws states away computes only part of this sum. This file proves that the missing part is bounded:

* `mass_eq`: closing a detector early, once no later mechanism touches it, does not change the class weight.
* `le_back`: the backward recursion `back`, in which any detector may be ignored and any parity may be forgotten
  (by taking the larger of the two values), is an upper bound on the weight of all completions of a state.
* `le_super`: more generally, any functions that satisfy the recursion as inequalities are upper bounds;
  `weighted_flip` and `weighted_forget` give the inequalities for tables with weights on untracked parities.
* `run_sound`: whatever the rule for keeping states, `kept ≤ mass ≤ kept + discarded`, where every discarded state
  is charged its mass times such a bound.
* `decision_sound`: if the kept mass of class `a` exceeds the kept plus the discarded mass of class `b`, then class
  `a` really is the more likely one. `surface_decision` states this for detectors and one logical observable,
  `plan_decision` for the bounds that `back` computes, with no hypothesis on them left.

Arithmetic is exact (`ℚ`). The C++ program rounds; that step is not covered here.
-/

set_option linter.unusedSectionVars false

namespace QecCert.PrunedMass

variable {G : Type*} [AddCommGroup G]

/-- One step of the recursion: a mechanism, or the test of a closed detector. -/
inductive Op (G : Type*) where
  | flip (f : G) (r : ℚ)
  | check (P : G → Bool)

/-- Weight of all completions of state `x` that pass every later test and end in `T`. -/
def compl (T : G → Bool) : List (Op G) → G → ℚ
  | [], x => if T x then 1 else 0
  | .flip f r :: ops, x => compl T ops x + r * compl T ops (x + f)
  | .check P :: ops, x => if P x then compl T ops x else 0

/-- All odds are nonnegative. -/
def Nonneg : List (Op G) → Prop
  | [] => True
  | .flip _ r :: ops => 0 ≤ r ∧ Nonneg ops
  | .check _ :: ops => Nonneg ops

theorem compl_nonneg (T : G → Bool) : ∀ (ops : List (Op G)), Nonneg ops → ∀ x, 0 ≤ compl T ops x
  | [], _, x => by unfold compl; split_ifs <;> norm_num
  | .flip f r :: ops, h, x => by
      have h1 := compl_nonneg T ops h.2 x
      have h2 := compl_nonneg T ops h.2 (x + f)
      have h3 := mul_nonneg h.1 h2
      unfold compl; linarith
  | .check P :: ops, h, x => by
      have := compl_nonneg T ops h x
      unfold compl; split_ifs <;> first | exact this | exact le_rfl

/-! ## The class weight as a sum over sets of mechanisms -/

/-- The mechanisms among the steps. -/
def mechs : List (Op G) → List (G × ℚ)
  | [] => []
  | .flip f r :: ops => (f, r) :: mechs ops
  | .check _ :: ops => mechs ops

/-- All tests among the steps hold at `x`. -/
def tests : List (Op G) → G → Bool
  | [], _ => true
  | .flip _ _ :: ops, x => tests ops x
  | .check P :: ops, x => P x && tests ops x

/-- Sum over all sets of mechanisms whose joint effect satisfies `T`, of the product of their odds. -/
def mass (T : G → Bool) (ms : List (G × ℚ)) : ℚ :=
  ((ms.sublists').map fun S => if T (S.map Prod.fst).sum then (S.map Prod.snd).prod else 0).sum

/-- A test may only be made when no later mechanism changes its outcome. -/
def Closed : List (Op G) → Prop
  | [] => True
  | .flip _ _ :: ops => Closed ops
  | .check P :: ops => (∀ m ∈ mechs ops, ∀ x, P (x + m.1) = P x) ∧ Closed ops

/-- `mass` started at `x`. -/
def massAt (T : G → Bool) (ms : List (G × ℚ)) (x : G) : ℚ :=
  ((ms.sublists').map fun S => if T (x + (S.map Prod.fst).sum) then (S.map Prod.snd).prod else 0).sum

theorem massAt_nil (T : G → Bool) (x : G) : massAt T [] x = if T x then 1 else 0 := by
  simp [massAt]

theorem massAt_cons (T : G → Bool) (f : G) (r : ℚ) (ms : List (G × ℚ)) (x : G) :
    massAt T ((f, r) :: ms) x = massAt T ms x + r * massAt T ms (x + f) := by
  unfold massAt
  rw [List.sublists'_cons, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
  congr 2
  refine List.map_congr_left fun S _ => ?_
  simp only [Function.comp, List.map_cons, List.sum_cons, List.prod_cons, add_assoc, mul_ite, mul_zero]

theorem massAt_and (P T : G → Bool) : ∀ (ms : List (G × ℚ)), (∀ m ∈ ms, ∀ x, P (x + m.1) = P x) → ∀ x,
    massAt (fun y => P y && T y) ms x = if P x then massAt T ms x else 0
  | [], _, x => by simp only [massAt_nil]; cases P x <;> simp
  | (f, r) :: ms, h, x => by
      have ih := massAt_and P T ms fun m hm => h m (List.mem_cons_of_mem _ hm)
      have hf : P (x + f) = P x := h (f, r) List.mem_cons_self x
      rw [massAt_cons, massAt_cons, ih, ih, hf]
      split_ifs <;> simp

theorem compl_eq_massAt (T : G → Bool) : ∀ (ops : List (Op G)), Closed ops → ∀ x,
    compl T ops x = massAt (fun y => tests ops y && T y) (mechs ops) x
  | [], _, x => by simp [compl, tests, mechs, massAt_nil]
  | .flip f r :: ops, h, x => by
      have ih := compl_eq_massAt T ops h
      simp only [compl, tests, mechs, massAt_cons, ih]
  | .check P :: ops, h, x => by
      have ih := compl_eq_massAt T ops h.2
      simp only [compl, tests, mechs, ih, Bool.and_assoc]
      rw [massAt_and P _ _ h.1]

/-- The recursion without pruning computes the class weight. -/
theorem mass_eq (T : G → Bool) (ops : List (Op G)) (h : Closed ops) :
    compl T ops 0 = mass (fun y => tests ops y && T y) (mechs ops) := by
  rw [compl_eq_massAt T ops h]; simp [massAt, mass]

/-! ## The relaxed backward recursion -/

/-- Forget the parities `bs`: take the larger value over adding each of them or not. -/
def forget : List G → (G → ℚ) → G → ℚ
  | [], g, x => g x
  | b :: bs, g, x => max (forget bs g x) (forget bs g (x + b))

theorem le_forget (g : G → ℚ) : ∀ (bs : List G) (x : G), g x ≤ forget bs g x
  | [], _ => le_rfl
  | _ :: bs, x => (le_forget g bs x).trans (le_max_left _ _)

/-- A forgotten parity no longer matters, so the table needs no entry for it. -/
theorem forget_invariant (g : G → ℚ) (b : G) (hb : b + b = 0) (bs : List G) (x : G) :
    forget (b :: bs) g (x + b) = forget (b :: bs) g x := by
  simp only [forget, add_assoc, hb, add_zero]; exact max_comm _ _

/-- Backward recursion; before every step parities may be forgotten, and tests marked `true` are ignored. -/
def back (T : G → Bool) : List (Op G × Bool × List G) → G → ℚ
  | [], x => if T x then 1 else 0
  | (.flip f r, _, bs) :: l, x => forget bs (back T l) x + r * forget bs (back T l) (x + f)
  | (.check P, ignore, bs) :: l, x => if ignore || P x then forget bs (back T l) x else 0

theorem le_back (T : G → Bool) : ∀ (l : List (Op G × Bool × List G)), Nonneg (l.map Prod.fst) → ∀ x,
    compl T (l.map Prod.fst) x ≤ back T l x
  | [], _, x => le_rfl
  | (.flip f r, i, bs) :: l, h, x => by
      have h1 := (le_back T l h.2 x).trans (le_forget _ bs x)
      have h2 := (le_back T l h.2 (x + f)).trans (le_forget _ bs (x + f))
      exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 h.1)
  | (.check P, i, bs) :: l, h, x => by
      have h1 := (le_back T l h x).trans (le_forget _ bs x)
      have h0 := compl_nonneg T (l.map Prod.fst) h x
      simp only [List.map_cons, compl, back]
      cases P x <;> cases i <;> simp <;> linarith

/-! ## Any bound that is checked step by step -/

/-- `Super T l g`: the functions listed in `l`, one after each step, and `g` before the first step satisfy the
backward recursion as inequalities. How they were chosen does not matter. -/
def Super (T : G → Bool) : List (Op G × (G → ℚ)) → (G → ℚ) → Prop
  | [], g => ∀ x, (if T x then 1 else 0) ≤ g x
  | (.flip f r, k) :: l, g => (∀ x, k x + r * k (x + f) ≤ g x) ∧ Super T l k
  | (.check P, k) :: l, g => (∀ x, (if P x then k x else 0) ≤ g x) ∧ Super T l k

/-- A chain of step-by-step inequalities is an upper bound on the weight of all completions. -/
theorem le_super (T : G → Bool) : ∀ (l : List (Op G × (G → ℚ))) (g : G → ℚ), Nonneg (l.map Prod.fst) →
    Super T l g → ∀ x, compl T (l.map Prod.fst) x ≤ g x
  | [], _, _, h, x => h x
  | (.flip f r, k) :: l, g, hn, h, x => by
      have ih := le_super T l k hn.2 h.2
      have h1 := ih x
      have h2 := mul_le_mul_of_nonneg_left (ih (x + f)) hn.1
      have h3 := h.1 x
      simp only [List.map_cons, compl]; linarith
  | (.check P, k) :: l, g, hn, h, x => by
      have ih := le_super T l k hn h.2 x
      have h3 := h.1 x
      simp only [List.map_cons, compl]
      cases hP : P x <;> simp only [hP, ite_true, Bool.false_eq_true, ite_false] at h3 ⊢ <;> linarith

/-- Weighted tables: `t` depends on the tracked parities, `u` is the product of the weights of the untracked
parities that the mechanism touches, `z` that of the untouched ones. The inequality for a mechanism has to be
checked without `z`, that is, for the few patterns of the touched parities only. -/
theorem weighted_flip (t t' u u' z : G → ℚ) (f : G) (r : ℚ) (hz : ∀ x, 0 ≤ z x) (hf : ∀ x, z (x + f) = z x)
    (h : ∀ x, t x * u x + r * (t (x + f) * u (x + f)) ≤ t' x * u' x) (x : G) :
    t x * (u x * z x) + r * (t (x + f) * (u (x + f) * z (x + f))) ≤ t' x * (u' x * z x) := by
  have := mul_le_mul_of_nonneg_right (h x) (hz x)
  rw [hf]; linarith

/-- A tracked parity may be replaced by a weight `v`: `t x ≤ t' x * v x` keeps the bound. With `v = 1` this is
`forget`. -/
theorem weighted_forget (t t' v w : G → ℚ) (hw : ∀ x, 0 ≤ w x) (h : ∀ x, t x ≤ t' x * v x) (x : G) :
    t x * w x ≤ t' x * (v x * w x) := by
  have := mul_le_mul_of_nonneg_right (h x) (hw x)
  linarith

/-! ## The pruned forward recursion -/

/-- States with their masses. -/
abbrev States (G : Type*) := List (G × ℚ)

/-- Total weight of the completions of all listed states. -/
def value (h : G → ℚ) (L : States G) : ℚ := (L.map fun s => s.2 * h s.1).sum

/-- One exact step on a list of states. -/
def step : Op G → States G → States G
  | .flip f r, L => L ++ L.map fun s => (s.1 + f, r * s.2)
  | .check P, L => L.filter fun s => P s.1

/-- A layer: the step, an arbitrary tidying of the list (merging equal states), the rule for keeping a state,
and a bound on the completions of a state after the step. -/
structure Layer (G : Type*) where
  op : Op G
  tidy : States G → States G
  keep : G × ℚ → Bool
  bound : G → ℚ

/-- Kept mass that ends in `T`, and the charge for everything discarded. -/
def run (T : G → Bool) : List (Layer G) → States G → ℚ × ℚ
  | [], L => (value (fun x => if T x then 1 else 0) L, 0)
  | a :: l, L =>
    let M := a.tidy (step a.op L)
    let next := run T l (M.filter a.keep)
    (next.1, next.2 + value a.bound (M.filter fun s => !a.keep s))

/-- Tidying keeps masses nonnegative and the value of every function, as merging equal states does. -/
def Tidy (t : States G → States G) : Prop :=
  ∀ L, (∀ s ∈ L, 0 ≤ s.2) → (∀ s ∈ t L, 0 ≤ s.2) ∧ ∀ h, value h (t L) = value h L

/-- Every layer tidies correctly and its bound holds for the steps that follow. -/
def Valid (T : G → Bool) : List (Layer G) → Prop
  | [] => True
  | a :: l => Tidy a.tidy ∧ (∀ x, compl T (l.map Layer.op) x ≤ a.bound x) ∧ Valid T l

theorem value_split (h : G → ℚ) (p : G × ℚ → Bool) : ∀ L : States G,
    value h L = value h (L.filter p) + value h (L.filter fun s => !p s)
  | [] => by simp [value]
  | s :: L => by
      have ih := value_split h p L
      unfold value at *
      cases hp : p s <;> simp [hp, ih] <;> ring

theorem value_mono {h k : G → ℚ} (hk : ∀ x, h x ≤ k x) : ∀ L : States G, (∀ s ∈ L, 0 ≤ s.2) →
    value h L ≤ value k L
  | [], _ => le_rfl
  | s :: L, hL => by
      have ih := value_mono hk L fun t ht => hL t (List.mem_cons_of_mem _ ht)
      have := mul_le_mul_of_nonneg_left (hk s.1) (hL s List.mem_cons_self)
      unfold value at *; simp only [List.map_cons, List.sum_cons]; linarith

theorem value_nonneg {h : G → ℚ} (hh : ∀ x, 0 ≤ h x) (L : States G) (hL : ∀ s ∈ L, 0 ≤ s.2) :
    0 ≤ value h L := by
  have := value_mono hh L hL
  simpa [value] using this

theorem value_step (T : G → Bool) (o : Op G) (ops : List (Op G)) : ∀ L : States G,
    value (compl T (o :: ops)) L = value (compl T ops) (step o L) := by
  intro L
  cases o with
  | flip f r =>
    induction L with
    | nil => simp [value, step]
    | cons s L ih =>
      simp only [value, step, compl, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
        List.map_map, List.cons_append] at ih ⊢
      rw [ih]; ring
  | check P =>
    induction L with
    | nil => simp [value, step]
    | cons s L ih =>
      simp only [value, step, compl, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      cases hP : P s.1 <;> simp [hP]

theorem step_nonneg (o : Op G) (ops : List (Op G)) (h : Nonneg (o :: ops)) (L : States G)
    (hL : ∀ s ∈ L, 0 ≤ s.2) : ∀ s ∈ step o L, 0 ≤ s.2 := by
  cases o with
  | flip f r =>
    intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · exact hL s hs
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      exact mul_nonneg h.1 (hL t ht)
  | check P => exact fun s hs => hL s (List.mem_filter.1 hs).1

theorem Nonneg.tail {o : Op G} {ops : List (Op G)} (h : Nonneg (o :: ops)) : Nonneg ops := by
  cases o with
  | flip f r => exact h.2
  | check P => exact h

/-- The exact value lies between the kept mass and the kept mass plus the charge for the discarded states. -/
theorem run_bounds (T : G → Bool) : ∀ (l : List (Layer G)), Nonneg (l.map Layer.op) → Valid T l →
    ∀ L : States G, (∀ s ∈ L, 0 ≤ s.2) →
    (run T l L).1 ≤ value (compl T (l.map Layer.op)) L ∧
      value (compl T (l.map Layer.op)) L ≤ (run T l L).1 + (run T l L).2
  | [], _, _, L, _ => by simp [run, value, compl]
  | a :: l, hn, hv, L, hL => by
      have hn' : Nonneg (l.map Layer.op) := Nonneg.tail hn
      obtain ⟨hM, hval⟩ := hv.1 (step a.op L) (step_nonneg a.op _ hn L hL)
      set M := a.tidy (step a.op L) with hMdef
      have hK : ∀ s ∈ M.filter a.keep, 0 ≤ s.2 := fun s hs => hM s (List.mem_filter.1 hs).1
      have hD : ∀ s ∈ M.filter (fun s => !a.keep s), 0 ≤ s.2 := fun s hs => hM s (List.mem_filter.1 hs).1
      obtain ⟨h1, h2⟩ := run_bounds T l hn' hv.2.2 _ hK
      have e : value (compl T ((a :: l).map Layer.op)) L =
          value (compl T (l.map Layer.op)) (M.filter a.keep) +
          value (compl T (l.map Layer.op)) (M.filter fun s => !a.keep s) := by
        rw [List.map_cons, value_step, ← hval, value_split _ a.keep]
      have d0 := value_nonneg (compl_nonneg T _ hn') _ hD
      have d1 := value_mono hv.2.1 _ hD
      simp only [run, ← hMdef]
      rw [e]
      constructor <;> linarith

/-- Kept mass and discarded charge enclose the class weight. -/
theorem run_sound (T : G → Bool) (l : List (Layer G)) (hn : Nonneg (l.map Layer.op))
    (hc : Closed (l.map Layer.op)) (hv : Valid T l) :
    (run T l [(0, 1)]).1 ≤ mass (fun y => tests (l.map Layer.op) y && T y) (mechs (l.map Layer.op)) ∧
    mass (fun y => tests (l.map Layer.op) y && T y) (mechs (l.map Layer.op)) ≤
      (run T l [(0, 1)]).1 + (run T l [(0, 1)]).2 := by
  have h := run_bounds T l hn hv [(0, 1)] (by simp)
  rw [← mass_eq T _ hc]
  simpa [value] using h

/-- A certified decision between two classes is the maximum-likelihood decision. The two runs may use
different bounds and even different rules for keeping states, but the same steps. -/
theorem decision_sound (A B : G → Bool) (la lb : List (Layer G)) (hs : la.map Layer.op = lb.map Layer.op)
    (hn : Nonneg (la.map Layer.op)) (hc : Closed (la.map Layer.op)) (ha : Valid A la) (hb : Valid B lb)
    (h : (run B lb [(0, 1)]).1 + (run B lb [(0, 1)]).2 < (run A la [(0, 1)]).1) :
    mass (fun y => tests (la.map Layer.op) y && B y) (mechs (la.map Layer.op)) <
      mass (fun y => tests (la.map Layer.op) y && A y) (mechs (la.map Layer.op)) := by
  have h1 := (run_sound A la hn hc ha).1
  have h2 := (run_sound B lb (hs ▸ hn) (hs ▸ hc) hb).2
  rw [← hs] at h2
  linarith

/-- The smaller of two valid bounds is valid, so several relaxations can be combined. -/
theorem le_min_back (T : G → Bool) (l k : List (Op G × Bool × List G)) (h : l.map Prod.fst = k.map Prod.fst)
    (hn : Nonneg (l.map Prod.fst)) (x : G) :
    compl T (l.map Prod.fst) x ≤ min (back T l x) (back T k x) :=
  le_min (le_back T l hn x) (h ▸ le_back T k (h ▸ hn) x)

/-! ## The hypotheses can be met: merging of equal states and layers bounded by the backward recursion -/

section Concrete
variable [DecidableEq G]

/-- Add a state to a list, joining it with an equal one. -/
def insertState (s : G × ℚ) : States G → States G
  | [] => [s]
  | t :: L => if t.1 = s.1 then (t.1, s.2 + t.2) :: L else t :: insertState s L

/-- Join all equal states. -/
def merge (L : States G) : States G := L.foldr insertState []

theorem insertState_spec (s : G × ℚ) (hs : 0 ≤ s.2) : ∀ L : States G, (∀ t ∈ L, 0 ≤ t.2) →
    (∀ t ∈ insertState s L, 0 ≤ t.2) ∧ ∀ h, value h (insertState s L) = s.2 * h s.1 + value h L
  | [], _ => by simp [insertState, value, hs]
  | t :: L, hL => by
      have ht := hL t List.mem_cons_self
      have hL' : ∀ u ∈ L, 0 ≤ u.2 := fun u hu => hL u (List.mem_cons_of_mem _ hu)
      obtain ⟨h1, h2⟩ := insertState_spec s hs L hL'
      unfold insertState
      split_ifs with e
      · refine ⟨fun u hu => ?_, fun h => ?_⟩
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact add_nonneg hs ht
          · exact hL' u hu
        · simp only [value, List.map_cons, List.sum_cons, e]; ring
      · refine ⟨fun u hu => ?_, fun h => ?_⟩
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact ht
          · exact h1 u hu
        · have := h2 h
          simp only [value, List.map_cons, List.sum_cons] at this ⊢
          rw [this]; ring

theorem merge_tidy : Tidy (merge (G := G)) := by
  intro L hL
  induction L with
  | nil => simp [merge]
  | cons s L ih =>
    obtain ⟨h1, h2⟩ := ih fun u hu => hL u (List.mem_cons_of_mem _ hu)
    obtain ⟨h3, h4⟩ := insertState_spec s (hL s List.mem_cons_self) (merge L) h1
    refine ⟨h3, fun h => (h4 h).trans ?_⟩
    rw [h2 h]; simp [value]

/-- Layers for a relaxation plan: equal states are merged, a state is charged the backward value that forgets
the parities scheduled at that point, and `keep` may depend on the position in any way. -/
def layers (T : G → Bool) (keep : ℕ → G × ℚ → Bool) : List (Op G × Bool × List G) → List (Layer G)
  | [] => []
  | (o, _, bs) :: l => ⟨o, merge, keep l.length, forget bs (back T l)⟩ :: layers T keep l

theorem layers_op (T : G → Bool) (keep : ℕ → G × ℚ → Bool) (l : List (Op G × Bool × List G)) :
    (layers T keep l).map Layer.op = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [layers, ih]

theorem layers_valid (T : G → Bool) (keep : ℕ → G × ℚ → Bool) : ∀ l : List (Op G × Bool × List G),
    Nonneg (l.map Prod.fst) → Valid T (layers T keep l)
  | [], _ => trivial
  | (o, i, bs) :: l, h => by
      have h' : Nonneg (l.map Prod.fst) := Nonneg.tail h
      refine ⟨merge_tidy, fun x => ?_, layers_valid T keep l h'⟩
      rw [layers_op]
      exact (le_back T l h' x).trans (le_forget _ bs x)

end Concrete

/-! ## Detectors and one logical observable -/

section Detectors
variable {κ : Type*} [DecidableEq κ]

/-- Parities of the detectors, and the logical value. -/
abbrev Parity (κ : Type*) := (κ → ZMod 2) × ZMod 2

/-- Test of detector `v` against the observed syndrome `s`. -/
def detector (s : κ → ZMod 2) (v : κ) : Op (Parity κ) := .check fun x => decide (x.1 v = s v)

/-- States of logical class `c`. -/
def cls (c : ZMod 2) : Parity κ → Bool := fun x => decide (x.2 = c)

/-- Steps for a model: `order` lists the detectors, each with the mechanisms handled before it is closed. -/
def steps (s : κ → ZMod 2) (order : List (List (Parity κ × ℚ) × κ)) : List (Op (Parity κ)) :=
  order.flatMap fun p => (p.1.map fun m => Op.flip m.1 m.2) ++ [detector s p.2]

theorem mechs_append (a b : List (Op G)) : mechs (a ++ b) = mechs a ++ mechs b := by
  induction a with
  | nil => rfl
  | cons o a ih => cases o <;> simp [mechs, ih]

theorem tests_append (a b : List (Op G)) (x : G) : tests (a ++ b) x = (tests a x && tests b x) := by
  induction a with
  | nil => simp [tests]
  | cons o a ih => cases o <;> simp [tests, ih, Bool.and_assoc]

theorem mechs_flips (ms : List (G × ℚ)) : mechs (ms.map fun m => Op.flip m.1 m.2) = ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [mechs, ih]

theorem tests_flips (ms : List (G × ℚ)) (x : G) : tests (ms.map fun m => Op.flip m.1 m.2) x = true := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simpa [tests] using ih

theorem mechs_steps (s : κ → ZMod 2) (order : List (List (Parity κ × ℚ) × κ)) :
    mechs (steps s order) = order.flatMap Prod.fst := by
  induction order with
  | nil => rfl
  | cons p order ih =>
    simp only [steps, List.flatMap_cons] at ih ⊢
    rw [mechs_append, mechs_append, ih, mechs_flips]; simp [mechs, detector]

theorem tests_steps (s : κ → ZMod 2) (order : List (List (Parity κ × ℚ) × κ)) (x : Parity κ) :
    tests (steps s order) x = true ↔ ∀ p ∈ order, x.1 p.2 = s p.2 := by
  induction order with
  | nil => simp [steps, tests]
  | cons p order ih =>
    simp only [steps, List.flatMap_cons] at ih ⊢
    rw [tests_append, tests_append, tests_flips, Bool.true_and, Bool.and_eq_true, ih]
    simp only [tests, detector, Bool.and_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]

/-- Weight of class `c`: all sets of mechanisms that produce the observed syndrome and logical value `c`. -/
def classWeight (s : κ → ZMod 2) (order : List (List (Parity κ × ℚ) × κ)) (c : ZMod 2) : ℚ :=
  (((order.flatMap Prod.fst).sublists').map fun S =>
    if (∀ p ∈ order, (S.map Prod.fst).sum.1 p.2 = s p.2) ∧ (S.map Prod.fst).sum.2 = c
    then (S.map Prod.snd).prod else 0).sum

theorem classWeight_eq (s : κ → ZMod 2) (order : List (List (Parity κ × ℚ) × κ)) (c : ZMod 2) :
    classWeight s order c = mass (fun y => tests (steps s order) y && cls c y) (mechs (steps s order)) := by
  unfold classWeight mass
  rw [mechs_steps]
  congr 1
  refine List.map_congr_left fun S _ => ?_
  refine if_congr ?_ rfl rfl
  rw [Bool.and_eq_true, tests_steps]; simp [cls]

/-- If the pruned recursion certifies class `a` against class `b`, then class `a` has the larger weight. -/
theorem surface_decision (s : κ → ZMod 2) (order : List (List (Parity κ × ℚ) × κ)) (a b : ZMod 2)
    (la lb : List (Layer (Parity κ))) (ea : la.map Layer.op = steps s order)
    (eb : lb.map Layer.op = steps s order) (hn : Nonneg (steps s order)) (hc : Closed (steps s order))
    (ha : Valid (cls a) la) (hb : Valid (cls b) lb)
    (h : (run (cls b) lb [(0, 1)]).1 + (run (cls b) lb [(0, 1)]).2 < (run (cls a) la [(0, 1)]).1) :
    classWeight s order b < classWeight s order a := by
  rw [classWeight_eq, classWeight_eq, ← ea]
  exact decision_sound _ _ la lb (ea.trans eb.symm) (ea ▸ hn) (ea ▸ hc) ha hb h

/-- The same, with all hypotheses on the bounds discharged: for any two relaxation plans of the steps and any rule
for keeping states, a certified decision is the maximum-likelihood decision. -/
theorem plan_decision [Fintype κ] (s : κ → ZMod 2) (order : List (List (Parity κ × ℚ) × κ)) (a b : ZMod 2)
    (keep : ℕ → Parity κ × ℚ → Bool) (pa pb : List (Op (Parity κ) × Bool × List (Parity κ)))
    (ea : pa.map Prod.fst = steps s order) (eb : pb.map Prod.fst = steps s order)
    (hn : Nonneg (steps s order)) (hc : Closed (steps s order))
    (h : (run (cls b) (layers (cls b) keep pb) [(0, 1)]).1 + (run (cls b) (layers (cls b) keep pb) [(0, 1)]).2 <
      (run (cls a) (layers (cls a) keep pa) [(0, 1)]).1) :
    classWeight s order b < classWeight s order a :=
  surface_decision s order a b _ _ ((layers_op _ _ _).trans ea) ((layers_op _ _ _).trans eb) hn hc
    (layers_valid _ _ _ (ea ▸ hn)) (layers_valid _ _ _ (eb ▸ hn)) h

end Detectors

#print axioms plan_decision

end QecCert.PrunedMass
