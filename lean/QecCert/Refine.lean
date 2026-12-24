import QecCert.Semantics

/-! # Refinement: the executable checks imply the matrix-level statements -/

namespace QecCert
open Matrix

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem bit_false : bit false = 0 := rfl
@[simp] theorem bit_true : bit true = 1 := rfl
theorem bit_xor : ∀ a b, bit (a ^^ b) = bit a + bit b := by decide
theorem bit_not : ∀ a, bit (!a) = bit a + 1 := by decide
theorem bit_eq_one : ∀ a, bit a = 1 ↔ a = true := by decide
theorem bit_eq_zero : ∀ a, bit a = 0 ↔ a = false := by decide

@[simp] theorem cnt_nil (r : ℕ) : cnt [] r = 0 := by simp [cnt]

theorem cnt_cons (a : ℕ) (l : List ℕ) (r : ℕ) :
    cnt (a :: l) r = (if a = r then 1 else 0) + cnt l r := by
  by_cases h : a = r <;> simp [cnt, h, add_comm]

theorem cnt_append (l l' : List ℕ) (r : ℕ) : cnt (l ++ l') r = cnt l r + cnt l' r := by
  simp [cnt, List.count_append]

theorem cnt_of_not_mem {l : List ℕ} {r : ℕ} (h : r ∉ l) : cnt l r = 0 := by
  simp [cnt, List.count_eq_zero_of_not_mem h]

theorem cnt_flatMap (l : List ℕ) (f : ℕ → List ℕ) (r : ℕ) :
    cnt (l.flatMap f) r = (l.map fun a => cnt (f a) r).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [cnt_append, ih]

theorem mem_of_cnt_eq_one {l : List ℕ} {r : ℕ} (h : cnt l r = 1) : r ∈ l := by
  by_contra hc
  rw [cnt_of_not_mem hc] at h
  exact absurd h (by decide)

/-! ## Arrays of bits -/

theorem toggle_size (js : List ℕ) (a : Array Bool) : (toggle a js).size = a.size := by
  induction js generalizing a with
  | nil => rfl
  | cons j js ih => simpa [toggle] using ih (a.modify j (! ·))

theorem getD_modify {α : Type*} (a : Array α) (j r : ℕ) (f : α → α) (d : α) (hr : r < a.size) :
    (a.modify j f).getD r d = if j = r then f (a.getD r d) else a.getD r d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : j = r <;> simp [h, hr]

theorem toggle_get (js : List ℕ) (a : Array Bool) (r : ℕ) (hr : r < a.size) :
    bit ((toggle a js).getD r false) = bit (a.getD r false) + cnt js r := by
  induction js generalizing a with
  | nil => simp [toggle]
  | cons j js ih =>
    have h := ih (a.modify j (! ·)) (by simpa using hr)
    have e : toggle a (j :: js) = toggle (a.modify j (! ·)) js := rfl
    rw [e, h, getD_modify _ _ _ _ _ hr, cnt_cons]
    by_cases hj : j = r
    · simp only [hj, ite_true, bit_not]; ring
    · simp [hj]

theorem replicate_getD {α : Type*} (n r : ℕ) (d : α) : (Array.replicate n d).getD r d = d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-! ## Loads -/

theorem flush_spec (n : ℕ) (cap : ℕ → ℕ) (y : ℕ) (js : List ℕ) (mk : Array Bool) (ld : Array ℕ) (sup : List ℕ)
    (mk' : Array Bool) (ld' : Array ℕ) (sup' : List ℕ)
    (hm : mk.size = n) (hl : ld.size = n)
    (hcap : ∀ r < n, ld.getD r 0 ≤ cap r)
    (h : flush cap y js mk ld sup = some (mk', ld', sup')) :
    mk'.size = n ∧ ld'.size = n ∧
    (∀ r < n, ld'.getD r 0 ≤ cap r) ∧
    (∀ r < n, mk'.getD r false = if r ∈ js then false else mk.getD r false) ∧
    (∀ r < n,
      ld'.getD r 0 = ld.getD r 0 + if r ∈ js ∧ mk.getD r false = true then y else 0) ∧
    (∀ r < n,
      cnt sup' r = cnt sup r + if r ∈ js ∧ mk.getD r false = true then 1 else 0) := by
  induction js generalizing mk ld sup with
  | nil =>
    simp only [flush, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hm, hl, hcap, fun r _ => by simp, fun r _ => by simp, fun r _ => by simp⟩
  | cons j js ih =>
    unfold flush at h
    by_cases hj : mk.getD j false = true
    · simp only [hj, ite_true] at h
      split at h
      · rename_i hw
        have hc' : ∀ r < n,
            (ld.modify j fun _ => ld.getD j 0 + y).getD r 0 ≤ cap r := by
          intro r hr
          rw [getD_modify _ _ _ _ _ (by omega)]
          split
          · subst_vars; exact hw
          · exact hcap r hr
        obtain ⟨a, b, c, d, e, f⟩ := ih _ _ _ (by simpa using hm) (by simpa using hl) hc' h
        refine ⟨a, b, c, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
        · rw [d r hr, getD_modify _ _ _ _ _ (by omega)]
          by_cases h1 : j = r
          · subst h1; simp
          · have : r ≠ j := fun h => h1 h.symm
            simp [h1, this]
        · rw [e r hr, getD_modify _ _ _ _ _ (by omega), getD_modify _ _ _ _ _ (by omega)]
          by_cases h1 : j = r
          · subst h1; simp [hj]
          · have : r ≠ j := fun h => h1 h.symm
            simp [h1, this]
        · rw [f r hr, getD_modify _ _ _ _ _ (by omega), cnt_cons]
          by_cases h1 : j = r
          · subst h1; simp [hj, add_comm]
          · have : r ≠ j := fun h => h1 h.symm
            simp [h1, this]
      · exact absurd h (by simp)
    · simp only [hj] at h
      obtain ⟨a, b, c, d, e, f⟩ := ih _ _ _ hm hl hcap h
      have hj' : mk.getD j false = false := by simpa using hj
      refine ⟨a, b, c, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
      · rw [d r hr]
        by_cases h1 : r = j
        · subst h1; simp [hj']
        · simp [h1]
      · rw [e r hr]
        by_cases h1 : r = j
        · subst h1; simp [hj']
        · simp [h1]
      · rw [f r hr]
        by_cases h1 : r = j
        · subst h1; simp [hj']
        · simp [h1]

theorem parity_eq (rhs : ℕ → Bool) (u : List ℕ) :
    bit (parity rhs u) = (u.map fun r => bit (rhs r)).sum := by
  have : ∀ b, bit (u.foldl (fun b r => b ^^ rhs r) b) = bit b + (u.map fun r => bit (rhs r)).sum := by
    induction u with
    | nil => simp
    | cons a u ih => intro b; simp [ih, bit_xor, add_assoc]
  have h := this false
  rw [bit_false, zero_add] at h
  exact h

/-- Support of a row combination, with multiplicity. -/
def supp (adj : Array (List ℕ)) (u : List ℕ) : List ℕ := u.flatMap fun r => adj.getD r []

/-- Load on mechanism `j` of a packing given by explicit row lists. -/
def sload (adj : Array (List ℕ)) (Q : List (List ℕ × ℕ)) (j : ℕ) : ℕ :=
  (Q.map fun p => if cnt (supp adj p.1) j = 1 then p.2 else 0).sum

/-- A stack entry stands for some row combination `u`. -/
def Entry (n : ℕ) (adj : Array (List ℕ)) (allowed rhs : ℕ → Bool) (c : List ℕ × Bool) : Prop :=
  ∃ u : List ℕ, (∀ r ∈ u, allowed r = true) ∧ c.2 = parity rhs u ∧
    ∀ j < n, cnt c.1 j = cnt (supp adj u) j

theorem bit_inj : ∀ a b, bit a = bit b → a = b := by decide

/-- Adding up stack entries and further rows gives the corresponding row combination. -/
theorem entries_sum {n : ℕ} {adj : Array (List ℕ)} {allowed rhs : ℕ → Bool}
    (sub : List (List ℕ × Bool)) (h : ∀ c ∈ sub, Entry n adj allowed rhs c)
    (own : List ℕ) (ho : ∀ r ∈ own, allowed r = true) :
    ∃ u : List ℕ, (∀ r ∈ u, allowed r = true) ∧
      sub.foldl (fun b c => b ^^ c.2) (parity rhs own) = parity rhs u ∧
      ∀ j < n, cnt (sub.flatMap (·.1) ++ supp adj own) j = cnt (supp adj u) j := by
  induction sub generalizing own with
  | nil => exact ⟨own, ho, rfl, fun j _ => by simp⟩
  | cons c sub ih =>
    obtain ⟨u, hu, hp, hc⟩ := h c List.mem_cons_self
    obtain ⟨u', hu', hp', hc'⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) (own ++ u) (by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact ho r hr
      · exact hu r hr)
    refine ⟨u', hu', ?_, fun j hj => ?_⟩
    · rw [← hp', List.foldl_cons]
      congr 1
      apply bit_inj
      rw [bit_xor, hp, parity_eq, parity_eq, parity_eq, List.map_append, List.sum_append]
    · rw [← hc' j hj]
      simp only [List.flatMap_cons, cnt_append, hc j hj, supp, List.flatMap_append]
      ring

theorem checkItems_spec (n : ℕ) (cap : ℕ → ℕ) (adj : Array (List ℕ)) (allowed rhs : ℕ → Bool)
    (P : List Node) (st : List (List ℕ × Bool)) (mk : Array Bool) (ld : Array ℕ) (v V : ℕ)
    (hst : ∀ c ∈ st, Entry n adj allowed rhs c)
    (hm : mk.size = n) (hl : ld.size = n)
    (hz : ∀ r < n, mk.getD r false = false)
    (hcap : ∀ r < n, ld.getD r 0 ≤ cap r)
    (h : checkItems cap adj allowed rhs P st mk ld v = some V) :
    ∃ Q : List (List ℕ × ℕ), V = v + (Q.map (·.2)).sum ∧
    (∀ p ∈ Q, (∀ r ∈ p.1, allowed r = true) ∧ parity rhs p.1 = true) ∧
    ∀ j < n, ld.getD j 0 + sload adj Q j ≤ cap j := by
  induction P generalizing st mk ld v with
  | nil =>
    simp only [checkItems, Option.some.injEq] at h
    refine ⟨[], by simp [h], by simp, fun j hj => ?_⟩
    simpa only [sload, List.map_nil, List.sum_nil, Nat.add_zero] using hcap j hj
  | cons p P ih =>
    unfold checkItems at h
    simp only at h
    split at h
    · rename_i hu
      simp only [Bool.and_eq_true, List.all_eq_true] at hu
      split at h
      · exact absurd h (by simp)
      · rename_i mk' ld' sup hf
        obtain ⟨u, hua, hup, huc⟩ := entries_sum (st.take p.arity)
          (fun c hc => hst c (List.mem_of_mem_take hc)) p.own hu.1
        rw [hup] at hu h
        have hjs : ∀ j < n, cnt ((st.take p.arity).flatMap (·.1) ++
            p.own.flatMap fun r => adj.getD r []) j = cnt (supp adj u) j := huc
        generalize (st.take p.arity).flatMap (·.1) ++ p.own.flatMap (fun r => adj.getD r []) = js
          at hf hjs
        have hts : (toggle mk js).size = n := by rw [toggle_size, hm]
        have hmark : ∀ r < n, ((toggle mk js).getD r false = true ↔ cnt js r = 1) := by
          intro r hr
          rw [← bit_eq_one, toggle_get _ _ _ (by omega), hz r hr]
          simp
        obtain ⟨a, b, c, d, e, f⟩ := flush_spec n cap p.y js _ ld [] mk' ld' sup hts hl hcap hf
        have hz' : ∀ r < n, mk'.getD r false = false := by
          intro r hr
          rw [d r hr]
          split
          · rfl
          · rename_i hn
            by_contra hc
            exact hn (mem_of_cnt_eq_one ((hmark r hr).mp (by simpa using hc)))
        have h5 : ∀ j < n,
            ((j ∈ js ∧ (toggle mk js).getD j false = true) ↔ cnt (supp adj u) j = 1) := by
          intro j hj
          rw [hmark j hj, ← hjs j hj]
          exact ⟨fun h => h.2, fun h => ⟨mem_of_cnt_eq_one h, h⟩⟩
        have hent : ∀ c ∈ (sup, parity rhs u) :: st.drop p.arity, Entry n adj allowed rhs c := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · refine ⟨u, hua, rfl, fun j hj => ?_⟩
            have h6 := f j hj
            simp only [h5 j hj, cnt_nil, zero_add] at h6
            rw [h6]
            have : ∀ x : ZMod 2, (if x = 1 then (1 : ZMod 2) else 0) = x := by decide
            exact this _
          · exact hst c (List.mem_of_mem_drop hc)
        obtain ⟨Q, h1, h2, h3⟩ := ih _ mk' ld' (v + p.y) hent a b hz' c h
        refine ⟨(u, p.y) :: Q, by simp [h1, Nat.add_assoc], ?_, fun j hj => ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨hua, hu.2⟩
          · exact h2 q hq
        · have h4 := h3 j hj
          rw [e j hj] at h4
          simp only [h5 j hj] at h4
          simp only [sload, List.map_cons, List.sum_cons] at h4 ⊢
          omega
    · exact absurd h (by simp)

/-- What an accepted packing means at the level of lists. -/
def ListOK (D : SDem) (adj : Array (List ℕ)) (allowed rhs : ℕ → Bool) (V : ℕ) : Prop :=
  ∃ Q : List (List ℕ × ℕ), V = (Q.map (·.2)).sum ∧
    (∀ p ∈ Q, (∀ r ∈ p.1, allowed r = true) ∧ parity rhs p.1 = true) ∧
    ∀ j < D.cols.size, sload adj Q j ≤ (D.col j).w

/-! ## Sweeping a chain -/

/-- Invariant of a sweep that has reached the row set `u` with total multiplicity `Y`. -/
structure Sweep.Inv (n : ℕ) (adj : Array (List ℕ)) (u : List ℕ) (Y : ℕ) (s : Sweep) : Prop where
  hon : s.on.size = n
  hstart : s.start.size = n
  hload : s.load.size = n
  bits : ∀ r < n, bit (s.on.getD r false) = cnt (supp adj u) r
  le : ∀ r < n, s.on.getD r false = true → s.start.getD r 0 ≤ Y

theorem flip_spec (n Y : ℕ) (js : List ℕ) (s : Sweep)
    (h1 : s.on.size = n) (h2 : s.start.size = n) (h3 : s.load.size = n)
    (hle : ∀ r < n, s.on.getD r false = true → s.start.getD r 0 ≤ Y) :
    (flip Y js s).on.size = n ∧ (flip Y js s).start.size = n ∧ (flip Y js s).load.size = n ∧
    (∀ r < n, bit ((flip Y js s).on.getD r false) = bit (s.on.getD r false) + cnt js r) ∧
    (∀ r < n, (flip Y js s).on.getD r false = true → (flip Y js s).start.getD r 0 ≤ Y) ∧
    (∀ r < n, (flip Y js s).total Y r = s.total Y r) := by
  induction js generalizing s with
  | nil => simpa [flip, flipGo, h1, h2, h3] using hle
  | cons j js ih =>
    obtain ⟨on, start, load⟩ := s
    simp only at h1 h2 h3 hle
    by_cases hj : on.getD j false = true
    · have hf : flip Y (j :: js) ⟨on, start, load⟩ = flip Y js ⟨on.modify j fun _ => false, start,
          load.modify j (· + (Y - start.getD j 0))⟩ := by simp only [flip, flipGo, hj, ite_true]
      rw [hf]
      obtain ⟨a, b, c, d, e, f⟩ := ih ⟨on.modify j fun _ => false, start,
        load.modify j (· + (Y - start.getD j 0))⟩ (by simpa using h1) h2 (by simpa using h3) (by
          intro r hr hon
          simp only at hon ⊢
          rw [getD_modify _ _ _ _ _ (by omega)] at hon
          split at hon
          · exact absurd hon (by simp)
          · exact hle r hr hon)
      refine ⟨a, b, c, fun r hr => ?_, e, fun r hr => ?_⟩
      · rw [d r hr, getD_modify _ _ _ _ _ (by omega), cnt_cons]
        by_cases h : j = r
        · subst h
          have t : ∀ x : ZMod 2, 0 + x = 1 + (1 + x) := by decide
          simp only [ite_true, hj, bit_false, bit_true]
          exact t _
        · simp only [h, ite_false, zero_add]
      · rw [f r hr]
        simp only [Sweep.total]
        rw [getD_modify _ _ _ _ _ (by omega), getD_modify _ _ _ _ _ (by omega)]
        by_cases h : j = r
        · subst h
          simp only [ite_true, hj, Bool.false_eq_true, ite_false, Nat.add_zero]
        · simp only [h, ite_false]
    · have hj' : on.getD j false = false := by simpa using hj
      have hf : flip Y (j :: js) ⟨on, start, load⟩ = flip Y js ⟨on.modify j fun _ => true,
          start.modify j fun _ => Y, load⟩ := by simp only [flip, flipGo, hj', Bool.false_eq_true, ite_false]
      rw [hf]
      obtain ⟨a, b, c, d, e, f⟩ := ih ⟨on.modify j fun _ => true, start.modify j fun _ => Y, load⟩
        (by simpa using h1) (by simpa using h2) h3 (by
          intro r hr hon
          simp only at hon ⊢
          rw [getD_modify _ _ _ _ _ (by omega)] at hon ⊢
          split
          · exact le_rfl
          · rename_i hne
            simp only [hne, ite_false] at hon
            exact hle r hr hon)
      refine ⟨a, b, c, fun r hr => ?_, e, fun r hr => ?_⟩
      · rw [d r hr, getD_modify _ _ _ _ _ (by omega), cnt_cons]
        by_cases h : j = r
        · subst h
          simp only [ite_true, hj', bit_false, bit_true, zero_add]
        · simp only [h, ite_false, zero_add]
      · rw [f r hr]
        simp only [Sweep.total]
        rw [getD_modify _ _ _ _ _ (by omega), getD_modify _ _ _ _ _ (by omega)]
        by_cases h : j = r
        · subst h
          simp only [ite_true, hj', Bool.false_eq_true, ite_false, Nat.sub_self]
        · simp only [h, ite_false]

theorem flipRows_spec (n : ℕ) (adj : Array (List ℕ)) (u own : List ℕ) (Y : ℕ) (s : Sweep)
    (h : s.Inv n adj u Y) :
    (own.foldl (fun s r => flip Y (adj.getD r []) s) s).Inv n adj (u ++ own) Y ∧
    ∀ r < n, (own.foldl (fun s r => flip Y (adj.getD r []) s) s).total Y r = s.total Y r := by
  induction own generalizing u s with
  | nil => simpa using h
  | cons a own ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := flip_spec n Y (adj.getD a []) s h.hon h.hstart h.hload h.le
    have hi : (flip Y (adj.getD a []) s).Inv n adj (u ++ [a]) Y := ⟨h1, h2, h3, fun r hr => by
      rw [h4 r hr, h.bits r hr]
      simp only [supp, List.flatMap_append, cnt_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil], h5⟩
    obtain ⟨j1, j2⟩ := ih (u ++ [a]) _ hi
    rw [List.append_assoc, List.singleton_append] at j1
    exact ⟨j1, fun r hr => (j2 r hr).trans (h6 r hr)⟩

theorem sweep_spec (n : ℕ) (adj : Array (List ℕ)) (allowed rhs : ℕ → Bool) (ls : List Link)
    (u : List ℕ) (Y : ℕ) (s : Sweep) (Y' : ℕ) (s' : Sweep)
    (hu : ∀ r ∈ u, allowed r = true) (hi : s.Inv n adj u Y)
    (h : sweep adj allowed rhs ls (parity rhs u) Y s = some (Y', s')) :
    ∃ Q : List (List ℕ × ℕ), Y' = Y + (Q.map (·.2)).sum ∧
      (∀ p ∈ Q, (∀ r ∈ p.1, allowed r = true) ∧ parity rhs p.1 = true) ∧
      ∀ j < n, s'.total Y' j = s.total Y j + sload adj Q j := by
  induction ls generalizing u Y s with
  | nil =>
    simp only [sweep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, by simp, fun j _ => by simp [sload]⟩
  | cons l ls ih =>
    have hpar : (parity rhs u ^^ parity rhs l.own) = parity rhs (u ++ l.own) := by
      apply bit_inj
      rw [bit_xor, parity_eq, parity_eq, parity_eq, List.map_append, List.sum_append]
    unfold sweep at h
    simp only [hpar] at h
    split at h
    · rename_i hl
      simp only [Bool.and_eq_true, List.all_eq_true] at hl
      obtain ⟨j1, j2⟩ := flipRows_spec n adj u l.own Y s hi
      generalize l.own.foldl (fun s r => flip Y (adj.getD r []) s) s = s1 at h j1 j2
      have hu' : ∀ r ∈ u ++ l.own, allowed r = true := by
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hu r hr
        · exact hl.1 r hr
      obtain ⟨Q, q1, q2, q3⟩ := ih (u ++ l.own) (Y + l.y) s1 hu'
        ⟨j1.hon, j1.hstart, j1.hload, j1.bits, fun r hr ho => (j1.le r hr ho).trans (by omega)⟩ h
      refine ⟨(u ++ l.own, l.y) :: Q, by simp [q1, Nat.add_assoc], ?_, fun j hj => ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨hu', hl.2⟩
        · exact q2 q hq
      · rw [q3 j hj, ← j2 j hj]
        have hb : s1.on.getD j false = true ↔ cnt (supp adj (u ++ l.own)) j = 1 := by
          rw [← bit_eq_one, j1.bits j hj]
        have hle := j1.le j hj
        simp only [Sweep.total, sload, List.map_cons, List.sum_cons, ← hb]
        by_cases ho : s1.on.getD j false = true
        · have := hle ho
          simp only [ho, ite_true]; omega
        · simp only [ho, ite_false, Bool.false_eq_true]; omega
    · exact absurd h (by simp)

theorem allBelow_spec (p : ℕ → Bool) (n : ℕ) (h : allBelow p n = true) : ∀ j < n, p j = true := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ih h.2 j hj
    · exact h.1

theorem checkPacking_list {D : SDem} {adj : Array (List ℕ)} {allowed rhs : ℕ → Bool} {P : SPacking}
    {V : ℕ} (h : checkPacking D adj allowed rhs P = some V) : ListOK D adj allowed rhs V := by
  unfold checkPacking at h
  simp only at h
  split at h
  · obtain ⟨Q, hV, hitems, hload⟩ := checkItems_spec D.cols.size _ adj allowed rhs P.items [] _ _ 0 V
      (by simp) (by simp) (by simp) (fun r _ => replicate_getD _ _ _)
      (fun r _ => by rw [replicate_getD]; exact Nat.zero_le _) h
    refine ⟨Q, by simpa using hV, hitems, fun j hj => ?_⟩
    have := hload j hj
    rwa [replicate_getD, Nat.zero_add] at this
  · split at h
    · exact absurd h (by simp)
    · rename_i Y s hs
      split at h
      · rename_i hcap
        have hcap := allBelow_spec _ _ hcap
        simp only [decide_eq_true_eq] at hcap
        obtain ⟨Q1, a1, a2, a3⟩ := sweep_spec D.cols.size adj allowed rhs _ [] 0 _ Y s (by simp)
          ⟨by simp, by simp, by simp, fun r _ => by rw [replicate_getD]; simp [supp],
            fun r _ hr => by rw [replicate_getD] at hr; exact absurd hr (by simp)⟩ hs
        obtain ⟨Q2, b1, b2, b3⟩ := checkItems_spec D.cols.size _ adj allowed rhs P.items [] _ _ Y V
          (by simp) (by simp) (by simp) (fun r _ => replicate_getD _ _ _)
          (fun r _ => by rw [replicate_getD]; exact Nat.zero_le _) h
        refine ⟨Q1 ++ Q2, by rw [b1, a1]; simp, ?_, fun j hj => ?_⟩
        · intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · exact a2 q hq
          · exact b2 q hq
        · have c1 := a3 j hj
          have c2 := b3 j hj
          have c3 := hcap j hj
          have c4 : sload adj (Q1 ++ Q2) j = sload adj Q1 j + sload adj Q2 j := by simp [sload]
          have c5 : Sweep.total ⟨Array.replicate D.cols.size false, Array.replicate D.cols.size 0,
              Array.replicate D.cols.size 0⟩ 0 j = 0 := by
            simp only [Sweep.total, replicate_getD, Bool.false_eq_true, ite_false]
          rw [replicate_getD, Nat.zero_add] at c2
          rw [c5, Nat.zero_add] at c1
          omega
      · exact absurd h (by simp)

/-! ## From lists to matrices -/

theorem sum_cnt {ι : Type*} [Fintype ι] (g : ι → ℕ) (hg : Function.Injective g) (a : ℕ → ZMod 2)
    (U : List ℕ) (hU : ∀ r ∈ U, ∃ i, g i = r) :
    ∑ i, cnt U (g i) * a (g i) = (U.map a).sum := by
  classical
  induction U with
  | nil => simp
  | cons r U ih =>
    obtain ⟨i₀, hi₀⟩ := hU r List.mem_cons_self
    have h1 : ∀ i, cnt (r :: U) (g i) * a (g i)
        = (if i = i₀ then a r else 0) + cnt U (g i) * a (g i) := by
      intro i
      rw [cnt_cons, add_mul]
      congr 1
      by_cases h : i = i₀
      · subst h; simp [hi₀]
      · have : r ≠ g i := fun h' => h (hg (by rw [← h', hi₀]))
        simp [h, this]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      List.map_cons, List.sum_cons]
    rw [ih fun q hq => hU q (List.mem_cons_of_mem _ hq)]

theorem cnt_row (D : SDem) (r j : ℕ) (hj : j < D.cols.size) :
    cnt (D.row r) j = cnt (D.col j).rows r := by
  have hnd : (D.row r).Nodup := List.nodup_range.filter _
  have hmem : j ∈ D.row r ↔ (D.col j).rows.count r % 2 = 1 := by simp [SDem.row, hj]
  unfold cnt
  rcases Nat.mod_two_eq_zero_or_one ((D.col j).rows.count r) with h | h
  · have : j ∉ D.row r := by rw [hmem]; omega
    rw [List.count_eq_zero_of_not_mem this, ← ZMod.natCast_mod (List.count r _) 2, h]
  · rw [List.count_eq_one_of_mem hnd (hmem.mpr h), ← ZMod.natCast_mod (List.count r _) 2, h]

theorem adj_getD (D : SDem) (r : ℕ) (hr : r < D.m + D.k) : D.adj.getD r [] = D.row r := by
  simp [SDem.adj, Array.getD_eq_getD_getElem?, hr]

/-- An accepted sparse packing denotes a feasible packing of the same value. -/
theorem listOK_refines {ι : Type*} [Fintype ι] (D : SDem) (allowed rhs : ℕ → Bool)
    (g : ι → ℕ) (hg : Function.Injective g)
    (hallowed : ∀ r, allowed r = true → r < D.m + D.k ∧ ∃ i, g i = r)
    (V : ℕ) (h : ListOK D D.adj allowed rhs V) :
    ∃ Q : Packing ι, Q.value = V ∧
      Q.Feasible (fun i (j : Fin D.cols.size) => cnt (D.col j).rows (g i))
        (fun j => (D.col j).w) (fun i => bit (rhs (g i))) := by
  obtain ⟨P, hV, hitems, hload⟩ := h
  refine ⟨P.map fun p => (fun i => cnt p.1 (g i), p.2), ?_, ?_, ?_⟩
  · simp [Packing.value, hV, Function.comp_def]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨ha, hpar⟩ := hitems p hp
    have := sum_cnt g hg (fun r => bit (rhs r)) p.1 fun r hr => (hallowed r (ha r hr)).2
    simp only [dotProduct]
    rw [this, ← parity_eq, hpar]; rfl
  · intro j
    have hj := hload j j.2
    refine le_trans (le_of_eq ?_) hj
    simp only [Packing.load, sload, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have ha := (hitems p hp).1
    have h1 : ((fun i => cnt p.1 (g i)) ᵥ* fun i (j : Fin D.cols.size) => cnt (D.col j).rows (g i)) j
        = cnt (supp D.adj p.1) j := by
      have := sum_cnt g hg (fun r => cnt (D.col j).rows r) p.1 fun r hr => (hallowed r (ha r hr)).2
      simp only [vecMul, dotProduct]
      rw [this, supp, cnt_flatMap]
      congr 1
      refine List.map_congr_left fun r hr => ?_
      rw [adj_getD D r (hallowed r (ha r hr)).1, cnt_row D r j j.2]
    simp only [Function.comp_apply]
    rw [h1]

/-! ## Right-hand sides and faults -/

theorem sortedBelow_spec (n : ℕ) (l : List ℕ) (h : sortedBelow n l = true) :
    (∀ a ∈ l, a < n) ∧ l.Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simpa [sortedBelow] using h
    | cons b l =>
      simp only [sortedBelow, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := ih h.2
      have hb := h1 b List.mem_cons_self
      refine ⟨?_, List.pairwise_cons.mpr ⟨?_, h2⟩⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · omega
        · exact h1 c hc
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact h.1
        · exact h.1.trans ((List.pairwise_cons.mp h2).1 c hc)

theorem cnt_map_add (m : ℕ) (l : List ℕ) (i : ℕ) : cnt (l.map (m + ·)) (m + i) = cnt l i := by
  induction l with
  | nil => simp
  | cons a l ih => simp [cnt_cons, ih]

theorem rhsBits_det (D : SDem) (fired pred : List ℕ) (i : ℕ) (hi : i < D.m) :
    bit ((rhsBits D fired pred).getD i false) = cnt fired i := by
  have h0 : cnt (pred.map (D.m + ·)) i = 0 := by
    apply cnt_of_not_mem
    simp only [List.mem_map, not_exists, not_and]
    intro a _; omega
  rw [rhsBits, toggle_get _ _ _ (by simp; omega), replicate_getD, cnt_append, h0]
  simp

theorem rhsBits_obs (D : SDem) (fired pred : List ℕ) (hf : ∀ a ∈ fired, a < D.m) (i : ℕ)
    (hi : i < D.k) : bit ((rhsBits D fired pred).getD (D.m + i) false) = cnt pred i := by
  have h0 : cnt fired (D.m + i) = 0 := cnt_of_not_mem fun h => by have := hf _ h; omega
  rw [rhsBits, toggle_get _ _ _ (by simp; omega), replicate_getD, cnt_append, h0, cnt_map_add]
  simp

theorem weight_vec (n : ℕ) (W : ℕ → ℕ) (e : List ℕ) (hb : ∀ a ∈ e, a < n)
    (hp : e.Pairwise (· < ·)) :
    weight (fun j : Fin n => W j) (vec n e) = (e.map W).sum := by
  induction e with
  | nil => simp [weight, vec]
  | cons a e ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    have ha : a < n := hb a List.mem_cons_self
    have hna : a ∉ e := fun h => absurd (h1 a h) (lt_irrefl _)
    rw [List.map_cons, List.sum_cons, ← ih (fun b hb' => hb b (List.mem_cons_of_mem _ hb')) h2]
    unfold weight vec
    have key : ∀ j : Fin n, (if cnt (a :: e) j = 1 then W j else 0)
        = (if j = ⟨a, ha⟩ then W a else 0) + if cnt e j = 1 then W j else 0 := by
      intro j
      rw [cnt_cons]
      by_cases h : j = ⟨a, ha⟩
      · subst h; simp [cnt_of_not_mem hna]
      · have : a ≠ j := fun h' => h (Fin.ext h'.symm)
        simp [h, this]
    simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem mulVec_vec (D : SDem) (e : List ℕ) (hb : ∀ a ∈ e, a < D.cols.size) (r : ℕ) :
    ∑ j : Fin D.cols.size, cnt (D.col j).rows r * vec D.cols.size e j
      = cnt (e.flatMap fun j => (D.col j).rows) r := by
  rw [cnt_flatMap, ← sum_cnt (fun j : Fin D.cols.size => (j : ℕ)) Fin.val_injective
    (fun j => cnt (D.col j).rows r) e fun a ha => ⟨⟨a, hb a ha⟩, rfl⟩]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem zmod2_eq : ∀ a b : ZMod 2, a + b = 0 ↔ b = a := by decide

/-- An accepted fault really has the syndrome, the class and the weight that the checker reports. -/
theorem checkFault_spec (D : SDem) (fired pred e : List ℕ) (hf : ∀ a ∈ fired, a < D.m)
    (x : Found) (h : checkFault D (rhsBits D fired pred) e = some x) :
    Consistent D.toDEM (vec D.m fired) (vec D.cols.size e) ∧
    weight D.toDEM.w (vec D.cols.size e) = x.w ∧ faults (vec D.cols.size e) = x.size ∧
    (x.same = true ↔ D.toDEM.L *ᵥ vec D.cols.size e = vec D.k pred) := by
  unfold checkFault at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hc
    obtain ⟨hb, hp⟩ := sortedBelow_spec _ _ hc.1
    have hsz : (rhsBits D fired pred).size = D.m + D.k := by simp [rhsBits, toggle_size]
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext i
      have h1 := hc.2 i i.2
      rw [← bit_eq_zero, toggle_get _ _ _ (by omega), rhsBits_det _ _ _ _ i.2, zmod2_eq] at h1
      exact (mulVec_vec D e hb i).trans h1
    · exact weight_vec _ (fun j => (D.col j).w) e hb hp
    · exact (weight_vec _ (fun _ => 1) e hb hp).trans (by simp)
    · simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']
      constructor
      · intro ha
        funext i
        have h1 := ha i i.2
        rw [← bit_eq_zero, toggle_get _ _ _ (by omega), rhsBits_obs _ _ _ hf _ i.2, zmod2_eq] at h1
        exact (mulVec_vec D e hb _).trans h1
      · intro ha i hi
        rw [← bit_eq_zero, toggle_get _ _ _ (by omega), rhsBits_obs _ _ _ hf _ hi, zmod2_eq]
        exact (mulVec_vec D e hb _).symm.trans (congrFun ha ⟨i, hi⟩)
  · exact absurd h (by simp)

/-! ## The three systems -/

theorem checkOpp_spec (D : SDem) (fired pred : List ℕ) (hf : ∀ a ∈ fired, a < D.m)
    (i : ℕ) (hi : i < D.k) (P : SPacking) (V : ℕ)
    (h : checkOpp D D.adj (rhsBits D fired pred) i P = some V) :
    ∃ Q : Packing (Fin D.m ⊕ Unit), Q.value = V ∧
      Q.Feasible (oppMatrix D.toDEM ⟨i, hi⟩) D.toDEM.w
        (oppRhs (vec D.m fired) (vec D.k pred) ⟨i, hi⟩) := by
  let g : Fin D.m ⊕ Unit → ℕ := Sum.elim (fun d => d) fun _ => D.m + i
  have hg : Function.Injective g := by
    rintro (a | a) (b | b) hab
    · exact congrArg _ (Fin.ext hab)
    · have : (a : ℕ) = D.m + i := hab
      omega
    · have : D.m + i = (b : ℕ) := hab
      omega
    · rfl
  obtain ⟨Q, hv, hQ⟩ := listOK_refines D _ _ g hg (by
    intro r hr
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    rcases hr with hr | hr
    · exact ⟨by omega, Sum.inl ⟨r, hr⟩, rfl⟩
    · exact ⟨by omega, Sum.inr (), hr.symm⟩) V (checkPacking_list h)
  refine ⟨Q, hv, ?_⟩
  have hM : oppMatrix D.toDEM ⟨i, hi⟩ = fun r (j : Fin D.cols.size) => cnt (D.col j).rows (g r) := by
    funext r j
    rcases r with d | u <;> rfl
  have hs : oppRhs (vec D.m fired) (vec D.k pred) ⟨i, hi⟩ =
      fun r => bit ((rhsBits D fired pred).getD (g r) false ^^ (g r == D.m + i)) := by
    funext r
    rcases r with d | u
    · have hd := d.2
      have : ((d : ℕ) == D.m + i) = false := by simp; omega
      simp only [oppRhs, Sum.elim_inl, g, this, Bool.xor_false]
      exact (rhsBits_det D fired pred d d.2).symm
    · simp only [oppRhs, Sum.elim_inr, g, beq_self_eq_true, bit_xor, bit_true]
      rw [rhsBits_obs D fired pred hf i hi]; rfl
  rw [hM, hs]; exact hQ

theorem checkSynd_spec (D : SDem) (fired pred : List ℕ) (P : SPacking) (V : ℕ)
    (h : checkSynd D D.adj (rhsBits D fired pred) P = some V) :
    ∃ Q : Packing (Fin D.m), Q.value = V ∧ Q.Feasible D.toDEM.H D.toDEM.w (vec D.m fired) := by
  obtain ⟨Q, hv, hQ⟩ := listOK_refines D _ _ (fun d : Fin D.m => (d : ℕ)) Fin.val_injective
    (by
      intro r hr
      simp only [decide_eq_true_eq] at hr
      exact ⟨by omega, ⟨r, hr⟩, rfl⟩) V (checkPacking_list h)
  refine ⟨Q, hv, ?_⟩
  have hs : vec D.m fired = fun d : Fin D.m => bit ((rhsBits D fired pred).getD d false) :=
    funext fun d => (rhsBits_det D fired pred d d.2).symm
  rw [hs]; exact hQ

theorem checkSame_spec (D : SDem) (fired pred : List ℕ) (hf : ∀ a ∈ fired, a < D.m)
    (P : SPacking) (V : ℕ) (h : checkSame D D.adj (rhsBits D fired pred) P = some V) :
    ∃ Q : Packing (Fin D.m ⊕ Fin D.k), Q.value = V ∧
      Q.Feasible (sameMatrix D.toDEM) D.toDEM.w (sameRhs (vec D.m fired) (vec D.k pred)) := by
  let g : Fin D.m ⊕ Fin D.k → ℕ := Sum.elim (fun d => d) fun i => D.m + i
  have hg : Function.Injective g := by
    rintro (a | a) (b | b) hab
    · exact congrArg _ (Fin.ext hab)
    · have : (a : ℕ) = D.m + b := hab
      omega
    · have : D.m + a = (b : ℕ) := hab
      omega
    · have : D.m + a = D.m + (b : ℕ) := hab
      exact congrArg _ (Fin.ext (by omega))
  obtain ⟨Q, hv, hQ⟩ := listOK_refines D _ _ g hg (by
    intro r hr
    simp only [decide_eq_true_eq] at hr
    refine ⟨hr, ?_⟩
    by_cases h : r < D.m
    · exact ⟨Sum.inl ⟨r, h⟩, rfl⟩
    · exact ⟨Sum.inr ⟨r - D.m, by omega⟩, by simp only [g, Sum.elim_inr]; omega⟩) V (checkPacking_list h)
  refine ⟨Q, hv, ?_⟩
  have hM : sameMatrix D.toDEM = fun r (j : Fin D.cols.size) => cnt (D.col j).rows (g r) := by
    funext r j
    rcases r with d | u <;> rfl
  have hs : sameRhs (vec D.m fired) (vec D.k pred) =
      fun r => bit ((rhsBits D fired pred).getD (g r) false) := by
    funext r
    rcases r with d | i
    · exact (rhsBits_det D fired pred d d.2).symm
    · exact (rhsBits_obs D fired pred hf i i.2).symm
  rw [hM, hs]; exact hQ

theorem checkRadius_spec (D : SDem) (fired pred : List ℕ) (hf : ∀ a ∈ fired, a < D.m)
    (Ps : List SPacking) (i Γ : ℕ)
    (h : checkRadius D D.adj (rhsBits D fired pred) i Ps = some Γ) :
    ∀ l : Fin D.k, i ≤ l → ∃ Q : Packing (Fin D.m ⊕ Unit),
      Q.Feasible (oppMatrix D.toDEM l) D.toDEM.w (oppRhs (vec D.m fired) (vec D.k pred) l) ∧
      Γ ≤ Q.value := by
  induction Ps generalizing i Γ with
  | nil => exact absurd h (by simp [checkRadius])
  | cons P Ps ih =>
    cases Ps with
    | nil =>
      simp only [checkRadius] at h
      split at h
      · rename_i hk
        intro l hl
        have : i = l := by omega
        subst this
        obtain ⟨Q, hv, hQ⟩ := checkOpp_spec D fired pred hf l l.2 P Γ h
        exact ⟨Q, hQ, hv.ge⟩
      · exact absurd h (by simp)
    | cons P' Ps =>
      simp only [checkRadius] at h
      split at h
      · rename_i x y hx hy
        simp only [Option.some.injEq] at h
        intro l hl
        rcases Nat.eq_or_lt_of_le hl with he | hlt
        · subst he
          obtain ⟨Q, hv, hQ⟩ := checkOpp_spec D fired pred hf l l.2 P x hx
          exact ⟨Q, hQ, by omega⟩
        · obtain ⟨Q, hQ, hv⟩ := ih (i + 1) y hy l hlt
          exact ⟨Q, hQ, by omega⟩
      · exact absurd h (by simp)

end QecCert
