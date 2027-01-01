namespace QecCert.Recheck

/-! ## What is computed -/

/-- An independent mechanism. It occurs with probability `a / (a + b)`. Bit 0 of `flip` says whether it flips the
logical observable, bit `v + 1` whether it flips detector `v`. -/
structure Mech where
  flip : Nat
  a : Nat
  b : Nat
deriving Inhabited, Repr

/-- Every mechanism occurs (factor `a`) or does not (factor `b`). `weight T ms x` adds the products over all choices
whose joint effect, together with `x`, is exactly `T`. -/
def weight (T : Nat) : List Mech → Nat → Nat
  | [], x => if x = T then 1 else 0
  | m :: ms, x => m.b * weight T ms x + m.a * weight T ms (x ^^^ m.flip)

/-- Weight of logical class `c` for the detection events `s` (bit `v` for detector `v`). Divided by the product of
all `a + b` it is the probability that the events are `s` and the logical value is `c`. -/
def classWeight (ms : List Mech) (s c : Nat) : Nat := weight (2 * s + c) ms 0

/-! ### The same as a sum over all sets of mechanisms -/

/-- All ways to say for every mechanism whether it occurs. -/
def choices : List Mech → List (List (Mech × Bool))
  | [] => [[]]
  | m :: ms => (choices ms).map ((m, false) :: ·) ++ (choices ms).map ((m, true) :: ·)

def effect (F : List (Mech × Bool)) : Nat := F.foldr (fun e x => (if e.2 then e.1.flip else 0) ^^^ x) 0
def prob (F : List (Mech × Bool)) : Nat := F.foldr (fun e x => (if e.2 then e.1.a else e.1.b) * x) 1

theorem sum_map_mul (c : Nat) (l : List α) (f : α → Nat) : (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Nat.mul_add]

theorem weight_eq_sum (T : Nat) : ∀ (ms : List Mech) (x : Nat),
    weight T ms x = ((choices ms).map fun F => if x ^^^ effect F = T then prob F else 0).sum
  | [], x => by simp [weight, choices, effect, prob]
  | m :: ms, x => by
    rw [weight, weight_eq_sum T ms, weight_eq_sum T ms, choices, List.map_append, List.sum_append, List.map_map,
      List.map_map, ← sum_map_mul, ← sum_map_mul]
    congr 2
    · apply List.map_congr_left; intro F _; simp only [effect, prob, Function.comp, List.foldr_cons, Bool.false_eq_true, ite_false, Nat.zero_xor]; split <;> simp_all
    · apply List.map_congr_left; intro F _; simp only [effect, prob, Function.comp, List.foldr_cons, ite_true, Nat.xor_assoc]; split <;> simp_all

/-! ## Order does not matter -/

theorem weight_perm (T : Nat) {l k : List Mech} (h : l.Perm k) : ∀ x, weight T l x = weight T k x := by
  induction h with
  | nil => intro x; rfl
  | cons m _ ih => intro x; simp only [weight, ih]
  | swap m n l =>
    intro x
    simp only [weight]
    have e : x ^^^ n.flip ^^^ m.flip = x ^^^ m.flip ^^^ n.flip := by
      rw [Nat.xor_assoc, Nat.xor_comm n.flip, ← Nat.xor_assoc]
    rw [e]; grind
  | trans _ _ h1 h2 => intro x; rw [h1, h2]

/-- If no mechanism can change bit `q` and it is wrong, the weight is zero. -/
theorem weight_zero (T q : Nat) : ∀ (ms : List Mech), (∀ m ∈ ms, m.flip.testBit q = false) → ∀ x,
    x.testBit q ≠ T.testBit q → weight T ms x = 0
  | [], _, x, h => by
    have : x ≠ T := fun e => h (e ▸ rfl)
    simp [weight, this]
  | m :: ms, hm, x, h => by
    have h1 := weight_zero T q ms (fun n hn => hm n (List.mem_cons_of_mem _ hn))
    have hq := hm m List.mem_cons_self
    rw [weight, h1 x h, h1 (x ^^^ m.flip) (by rw [Nat.testBit_xor, hq]; simpa using h)]
    simp

/-! ## The recursion that closes detectors on the way

A state keeps the logical value in bit 0 and the parities of the detectors from the current one on in bits 1, 2, ... -/

inductive Op where
  | flip (m : Mech)
  | close (s : Bool)

/-- Remove the current detector. -/
def sh (x : Nat) : Nat := (x >>> 2) <<< 1 ||| (x &&& 1)

/-- State during step `v`, from the parities of all detectors. -/
def win (v x : Nat) : Nat := (x >>> (v + 1)) <<< 1 ||| (x &&& 1)

theorem testBit_and_one (x q : Nat) : (x &&& 1).testBit q = (decide (q = 0) && x.testBit q) := by
  rw [Nat.testBit_and]
  cases q with
  | zero => simp
  | succ q => simp [Nat.testBit_succ]

theorem sh_bit (x q : Nat) : (sh x).testBit q = if q = 0 then x.testBit 0 else x.testBit (q + 1) := by
  unfold sh
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, testBit_and_one]
  cases q with
  | zero => simp
  | succ q => simp [show 2 + q = q + 1 + 1 by omega]

theorem win_bit (v x q : Nat) : (win v x).testBit q = if q = 0 then x.testBit 0 else x.testBit (v + q) := by
  unfold win
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, testBit_and_one]
  cases q with
  | zero => simp
  | succ q => simp [show v + 1 + q = v + (q + 1) by omega]

theorem win_zero (x : Nat) : win 0 x = x := by
  apply Nat.eq_of_testBit_eq; intro q; rw [win_bit]; cases q <;> simp

theorem sh_win (v x : Nat) : sh (win v x) = win (v + 1) x := by
  apply Nat.eq_of_testBit_eq; intro q; rw [sh_bit, win_bit, win_bit, win_bit]
  cases q <;> simp [show ∀ q, v + (q + 1 + 1) = v + 1 + (q + 1) by omega]

theorem win_xor (v x y : Nat) : win v (x ^^^ y) = win v x ^^^ win v y := by
  apply Nat.eq_of_testBit_eq; intro q; simp only [win_bit, Nat.testBit_xor]; split <;> rfl

theorem sh_xor (x y : Nat) : sh (x ^^^ y) = sh x ^^^ sh y := by
  apply Nat.eq_of_testBit_eq; intro q; simp only [sh_bit, Nat.testBit_xor]; split <;> rfl

/-- Weight of all completions of a state that pass the remaining tests and end in class `c`. -/
def W (c : Nat) : List Op → Nat → Nat
  | [], x => if x = c then 1 else 0
  | .flip m :: l, x => m.b * W c l x + m.a * W c l (x ^^^ m.flip)
  | .close s :: l, x => if x.testBit 1 = s then W c l (sh x) else 0

def flips (ms : List Mech) : List Op := ms.map .flip

def shift (v : Nat) (m : Mech) : Mech := { m with flip := win v m.flip }

/-- The steps for detectors `v, v+1, ...` (`k` of them), or nothing if the mechanisms are not in a suitable order:
the mechanisms at the front that touch detector `v` are used, and none of the others may touch it. -/
def steps (T : Nat) (v : Nat) : Nat → List Mech → Option (List (List Mech × Bool))
  | 0, ms => if ms.isEmpty then some [] else none
  | k + 1, ms =>
    let now := ms.takeWhile (fun m => m.flip.testBit (v + 1))
    let rest := ms.dropWhile (fun m => m.flip.testBit (v + 1))
    if rest.all (fun m => !m.flip.testBit (v + 1)) then
      (steps T (v + 1) k rest).map ((now.map (shift v), T.testBit (v + 1)) :: ·)
    else none

def opsOf : List (List Mech × Bool) → List Op
  | [] => []
  | (ms, s) :: l => flips ms ++ .close s :: opsOf l

theorem W_flips (c T v : Nat) (l : List Op) (rest : List Mech)
    (low : ∀ m ∈ rest, ∀ u, u < v → m.flip.testBit (u + 1) = false)
    (h : ∀ x, (∀ u, u < v → x.testBit (u + 1) = T.testBit (u + 1)) → W c l (win v x) = weight T rest x) :
    ∀ now : List Mech, (∀ m ∈ now, ∀ u, u < v → m.flip.testBit (u + 1) = false) →
    ∀ x, (∀ u, u < v → x.testBit (u + 1) = T.testBit (u + 1)) →
      W c (flips (now.map (shift v)) ++ l) (win v x) = weight T (now ++ rest) x
  | [], _, x, hx => by simpa [flips] using h x hx
  | m :: now, hn, x, hx => by
    have ih := W_flips c T v l rest low h now (fun n hn' => hn n (List.mem_cons_of_mem _ hn'))
    have hm := hn m List.mem_cons_self
    have h2 := ih (x ^^^ m.flip) (fun u hu => by rw [Nat.testBit_xor, hm u hu, hx u hu]; simp)
    simp only [flips, List.map_cons, List.cons_append, W, weight, shift] at ih h2 ⊢
    rw [ih x hx, ← win_xor, h2]

theorem steps_weight (c T : Nat) : ∀ (k v : Nat) (ms : List Mech) (st : List (List Mech × Bool)),
    steps T v k ms = some st → win (v + k) T = c →
    (∀ m ∈ ms, ∀ u, u < v → m.flip.testBit (u + 1) = false) →
    ∀ x, (∀ u, u < v → x.testBit (u + 1) = T.testBit (u + 1)) → W c (opsOf st) (win v x) = weight T ms x
  | 0, v, ms, st, h, hT, _, x, hx => by
    simp only [steps] at h
    split at h
    · rename_i e
      have e : ms = [] := by simpa using e
      cases h; subst e
      simp only [opsOf, W, weight]
      have : win v x = c ↔ x = T := by
        constructor
        · intro e
          apply Nat.eq_of_testBit_eq; intro q
          have e2 : win v x = win v T := by rw [e, ← hT]; rfl
          rcases Nat.lt_or_ge q (v + 1) with hq | hq
          · cases q with
            | zero =>
              have := congrArg (·.testBit 0) e2
              simp only [win_bit, ite_true] at this
              exact this
            | succ q => exact hx q (by omega)
          · have := congrArg (·.testBit (q - v)) e2
            simp only [win_bit] at this
            rw [ite_eq_right (by omega), ite_eq_right (by omega), show v + (q - v) = q by omega] at this
            exact this
        · intro e; rw [e, ← hT]; rfl
      simp only [this]
    · cases h
  | k + 1, v, ms, st, h, hT, hlow, x, hx => by
    simp only [steps] at h
    split at h
    · rename_i hall
      rw [Option.map_eq_some_iff] at h
      obtain ⟨st', h', rfl⟩ := h
      have hall' : ∀ m ∈ ms.dropWhile (fun m => m.flip.testBit (v + 1)), m.flip.testBit (v + 1) = false := by
        intro m hm; have := List.all_eq_true.1 hall m hm; simpa using this
      have hrest : ∀ m ∈ ms.dropWhile (fun m => m.flip.testBit (v + 1)), m ∈ ms := fun m hm =>
        (List.dropWhile_sublist _).subset hm
      have hnow : ∀ m ∈ ms.takeWhile (fun m => m.flip.testBit (v + 1)), m ∈ ms := fun m hm =>
        (List.takeWhile_sublist _).subset hm
      have ih := steps_weight c T k (v + 1) _ st' h' (by rw [← hT]; congr 1; omega) (by
        intro m hm u hu
        rcases Nat.lt_or_ge u v with h1 | h1
        · exact hlow m (hrest m hm) u h1
        · rw [show u = v by omega]; exact hall' m hm)
      simp only [opsOf]
      rw [W_flips c T v _ (ms.dropWhile fun m => m.flip.testBit (v + 1)) (fun m hm => hlow m (hrest m hm)) ?_ _
        (fun m hm => hlow m (hnow m hm)) x hx, List.takeWhile_append_dropWhile]
      intro y hy
      simp only [W, sh_win]
      have bit : (win v y).testBit 1 = y.testBit (v + 1) := by rw [win_bit]; simp
      rw [bit]
      split
      · rename_i e
        apply ih
        intro u hu
        rcases Nat.lt_or_ge u v with h1 | h1
        · exact hy u h1
        · rw [show u = v by omega]; exact e
      · rename_i e
        exact (weight_zero T (v + 1) _ hall' y e).symm
    · cases h

/-! ## Rounding -/

/-- Fixed point: masses and tables count in units of `2^-S`, odds in units of `2^-P`. -/
def S : Nat := 448
def P : Nat := 64
def unit : Nat := 2 ^ S
def one : Nat := 2 ^ P
def almost : Nat := 2 ^ P - 1

def oddsUp (m : Mech) : Nat := (m.a * one + (m.b - 1)) / m.b
def oddsDn (m : Mech) : Nat := m.a * one / m.b
def mulUp (r x : Nat) : Nat := (r * x + almost) >>> P
def mulDn (r x : Nat) : Nat := (r * x) >>> P

theorem one_pos : 0 < one := Nat.two_pow_pos _

theorem mulUp_spec (r x : Nat) : r * x ≤ mulUp r x * one := by
  unfold mulUp almost one
  rw [Nat.shiftRight_eq_div_pow]
  have hp := Nat.two_pow_pos P
  generalize 2 ^ P = q at *
  have h := Nat.div_add_mod (r * x + (q - 1)) q
  have h2 := Nat.mod_lt (r * x + (q - 1)) hp
  rw [Nat.mul_comm] at h; omega

theorem mulDn_spec (r x : Nat) : mulDn r x * one ≤ r * x := by
  unfold mulDn one; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self _ _

theorem oddsUp_spec (m : Mech) (h : 0 < m.b) : m.a * one ≤ oddsUp m * m.b := by
  unfold oddsUp
  have h1 := Nat.div_add_mod (m.a * one + (m.b - 1)) m.b
  have h2 := Nat.mod_lt (m.a * one + (m.b - 1)) h
  rw [Nat.mul_comm] at h1; omega

theorem oddsDn_spec (m : Mech) : oddsDn m * m.b ≤ m.a * one := Nat.div_mul_le_self _ _

theorem up_mul (m : Mech) (h : 0 < m.b) (y : Nat) : m.a * y ≤ m.b * mulUp (oddsUp m) y := by
  have h1 := mulUp_spec (oddsUp m) y
  have h2 := oddsUp_spec m h
  apply Nat.le_of_mul_le_mul_right _ one_pos
  calc m.a * y * one = m.a * one * y := by grind
    _ ≤ oddsUp m * m.b * y := Nat.mul_le_mul_right _ h2
    _ = m.b * (oddsUp m * y) := by grind
    _ ≤ m.b * (mulUp (oddsUp m) y * one) := Nat.mul_le_mul_left _ h1
    _ = m.b * mulUp (oddsUp m) y * one := by grind

theorem dn_mul (m : Mech) (y : Nat) : m.b * mulDn (oddsDn m) y ≤ m.a * y := by
  have h1 := mulDn_spec (oddsDn m) y
  have h2 := oddsDn_spec m
  apply Nat.le_of_mul_le_mul_right _ one_pos
  calc m.b * mulDn (oddsDn m) y * one = m.b * (mulDn (oddsDn m) y * one) := by grind
    _ ≤ m.b * (oddsDn m * y) := Nat.mul_le_mul_left _ h1
    _ = oddsDn m * m.b * y := by grind
    _ ≤ m.a * one * y := Nat.mul_le_mul_right _ h2
    _ = m.a * y * one := by grind

/-- Odds for the tables, rounded up: a number of about 31 bits and an exponent. -/
def shiftOf (m : Mech) : Nat := (m.b / m.a).log2
def oddsTab (m : Mech) : Nat := (m.a * 2 ^ (31 + shiftOf m) + (m.b - 1)) / m.b
def mask31 : Nat := 2 ^ 31 - 1

/-- Upper bound of `x * r / 2 ^ (31 + e)`. In two halves, so that no intermediate result exceeds 63 bits. -/
def mulTab (r e x : Nat) : Nat :=
  if x = 0 then 0 else (r * (x >>> 31) + ((r * (x &&& mask31)) >>> 31)) >>> e + 1

theorem lt_shift (n k : Nat) : n < (n >>> k + 1) * 2 ^ k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm (n / 2 ^ k + 1)]; exact Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)

theorem mulTab_spec (r e x : Nat) : r * x ≤ mulTab r e x * 2 ^ (31 + e) := by
  unfold mulTab; split
  · rename_i h; simp [h]
  · have hx : x = 2 ^ 31 * (x >>> 31) + (x &&& mask31) := by
      unfold mask31; rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]; exact (Nat.div_add_mod _ _).symm
    generalize x >>> 31 = u at *
    generalize x &&& mask31 = w at *
    have h1 : r * w < (((r * w) >>> 31) + 1) * 2 ^ 31 := lt_shift _ _
    generalize (r * w) >>> 31 = q at *
    have h2 : r * u + q < ((r * u + q) >>> e + 1) * 2 ^ e := lt_shift _ _
    generalize (r * u + q) >>> e = z at *
    have h3 : (r * u + q + 1) * 2 ^ 31 ≤ (z + 1) * 2 ^ e * 2 ^ 31 := Nat.mul_le_mul_right _ h2
    calc r * x = r * u * 2 ^ 31 + r * w := by rw [hx]; grind
      _ ≤ r * u * 2 ^ 31 + (q + 1) * 2 ^ 31 := Nat.add_le_add_left (Nat.le_of_lt h1) _
      _ = (r * u + q + 1) * 2 ^ 31 := by grind
      _ ≤ (z + 1) * 2 ^ e * 2 ^ 31 := h3
      _ = (z + 1) * 2 ^ (31 + e) := by rw [Nat.pow_add]; grind

theorem tab_mul (m : Mech) (h : 0 < m.b) (y : Nat) : m.a * y ≤ m.b * mulTab (oddsTab m) (shiftOf m) y := by
  have h1 := mulTab_spec (oddsTab m) (shiftOf m) y
  have h2 : m.a * 2 ^ (31 + shiftOf m) ≤ oddsTab m * m.b := by
    unfold oddsTab
    have h1 := Nat.div_add_mod (m.a * 2 ^ (31 + shiftOf m) + (m.b - 1)) m.b
    have h2 := Nat.mod_lt (m.a * 2 ^ (31 + shiftOf m) + (m.b - 1)) h
    rw [Nat.mul_comm] at h1; omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (31 + shiftOf m))
  generalize 2 ^ (31 + shiftOf m) = K at *
  calc m.a * y * K = m.a * K * y := by grind
    _ ≤ oddsTab m * m.b * y := Nat.mul_le_mul_right _ h2
    _ = m.b * (oddsTab m * y) := by grind
    _ ≤ m.b * (mulTab (oddsTab m) (shiftOf m) y * K) := Nat.mul_le_mul_left _ h1
    _ = m.b * mulTab (oddsTab m) (shiftOf m) y * K := by grind

/-! ## Backward tables over some of the parities -/

/-- Product of the `b` of all mechanisms. -/
def B : List Op → Nat
  | [] => 1
  | .flip m :: l => m.b * B l
  | .close _ :: l => B l

/-- `g` bounds the weight of the completions of every state whose parities lie in `O`. -/
def Bound (c : Nat) (l : List Op) (g : Nat → Nat) (O : Nat) : Prop :=
  ∀ x, x ||| O = O → unit * W c l x ≤ g x * B l

/-- Table position of a state: the parities listed in `qs`. -/
def idx : List Nat → Nat → Nat
  | [], _ => 0
  | q :: qs, x => (x.testBit q).toNat + 2 * idx qs x

/-- Table entries with a common exponent, so that they fit into machine words. -/
structure Tab where
  t : Array Nat
  ex : Nat

def look (qs : List Nat) (t : Tab) (x : Nat) : Nat := t.t[idx qs x]! * 2 ^ t.ex

theorem idx_lt (qs : List Nat) (x : Nat) : idx qs x < 2 ^ qs.length := by
  induction qs with
  | nil => simp [idx]
  | cons q qs ih =>
    have : (x.testBit q).toNat ≤ 1 := Bool.toNat_le _
    simp only [idx, List.length_cons, Nat.pow_succ]; omega

theorem bit_xor (a b : Bool) (u v : Nat) :
    (a.toNat + 2 * u) ^^^ (b.toNat + 2 * v) = (a ^^ b).toNat + 2 * (u ^^^ v) := by
  apply Nat.eq_of_testBit_eq; intro q
  have key : ∀ (a : Bool) (u q : Nat), (a.toNat + 2 * u).testBit q = if q = 0 then a else u.testBit (q - 1) := by
    intro a u q
    cases q with
    | zero => cases a <;> simp <;> omega
    | succ q =>
      rw [Nat.testBit_succ]
      have : (a.toNat + 2 * u) / 2 = u := by cases a <;> simp <;> omega
      simp [this]
  rw [Nat.testBit_xor, key, key, key]; split <;> simp [Nat.testBit_xor]

theorem idx_xor (qs : List Nat) (x f : Nat) : idx qs (x ^^^ f) = idx qs x ^^^ idx qs f := by
  induction qs with
  | nil => simp [idx]
  | cons q qs ih => simp only [idx, ih, bit_xor, Nat.testBit_xor]

theorem ofFn_get (n : Nat) (f : Fin n → Nat) (i : Nat) (h : i < n) : (Array.ofFn f)[i]! = f ⟨i, h⟩ := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp

/-- One mechanism. -/
def flipT (r e f : Nat) (t : Tab) : Tab :=
  ⟨Array.ofFn (n := t.t.size) fun i => t.t[i.1]! + mulTab r e t.t[i.1 ^^^ f]!, t.ex⟩

theorem flipT_size (r e f : Nat) (t : Tab) : (flipT r e f t).t.size = t.t.size := by simp [flipT]

theorem or_xor {x f O : Nat} (hx : x ||| O = O) (hf : f ||| O = O) : (x ^^^ f) ||| O = O := by
  apply Nat.eq_of_testBit_eq; intro q
  have h1 := congrArg (·.testBit q) hx
  have h2 := congrArg (·.testBit q) hf
  simp only [Nat.testBit_or, Nat.testBit_xor] at *
  revert h1 h2; cases x.testBit q <;> cases f.testBit q <;> cases O.testBit q <;> simp

theorem flipT_bound {c : Nat} {l : List Op} {qs : List Nat} {t : Tab} {O : Nat} (m : Mech)
    (hs : t.t.size = 2 ^ qs.length) (hb : 0 < m.b) (hf : m.flip ||| O = O) (h : Bound c l (look qs t) O) :
    Bound c (.flip m :: l) (look qs (flipT (oddsTab m) (shiftOf m) (idx qs m.flip) t)) O := by
  intro x hx
  have h1 := h x hx
  have h2 := h _ (or_xor hx hf)
  have hi : idx qs x < t.t.size := hs ▸ idx_lt qs x
  have e : look qs (flipT (oddsTab m) (shiftOf m) (idx qs m.flip) t) x =
      (t.t[idx qs x]! + mulTab (oddsTab m) (shiftOf m) t.t[idx qs (x ^^^ m.flip)]!) * 2 ^ t.ex := by
    unfold look flipT; dsimp only; rw [ofFn_get _ _ _ hi, idx_xor]
  rw [e]
  have h3 := tab_mul m hb t.t[idx qs (x ^^^ m.flip)]!
  simp only [W, B, look] at h1 h2 ⊢
  generalize t.t[idx qs x]! = p at *
  generalize t.t[idx qs (x ^^^ m.flip)]! = q at *
  generalize mulTab (oddsTab m) (shiftOf m) q = r at *
  generalize W c l x = w1 at *
  generalize W c l (x ^^^ m.flip) = w2 at *
  generalize 2 ^ t.ex = K at *
  calc unit * (m.b * w1 + m.a * w2) = m.b * (unit * w1) + m.a * (unit * w2) := by grind
    _ ≤ m.b * (p * K * B l) + m.a * (q * K * B l) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = m.b * (p * K * B l) + m.a * q * (K * B l) := by grind
    _ ≤ m.b * (p * K * B l) + m.b * r * (K * B l) := Nat.add_le_add_left (Nat.mul_le_mul_right _ h3) _
    _ = (p + r) * K * (m.b * B l) := by grind

def back1 (q : Nat) : Nat := if q = 0 then 0 else q + 1

theorem idx_back1 (qs : List Nat) (x : Nat) : idx (qs.map back1) x = idx qs (sh x) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, idx, ih, sh_bit, back1]; split <;> simp_all

/-- The test of the current detector; its parity becomes the first one of the table. -/
def closeT (s : Bool) (t : Tab) : Tab :=
  ⟨Array.ofFn (n := 2 * t.t.size) fun i => if i.1.testBit 0 = s then t.t[i.1 >>> 1]! else 0, t.ex⟩

theorem or_sh {x O : Nat} (hx : x ||| O = O) : sh x ||| sh O = sh O := by
  apply Nat.eq_of_testBit_eq; intro q
  have h : ∀ q, (x.testBit q || O.testBit q) = O.testBit q := fun q => by rw [← Nat.testBit_or, hx]
  simp only [Nat.testBit_or, sh_bit]; split <;> exact h _

theorem closeT_bound {c : Nat} {l : List Op} {qs : List Nat} {t : Tab} {O : Nat} (s : Bool)
    (hs : t.t.size = 2 ^ qs.length) (h : Bound c l (look qs t) (sh O)) :
    Bound c (.close s :: l) (look (1 :: qs.map back1) (closeT s t)) O := by
  intro x hx
  have h1 := h _ (or_sh hx)
  have hi : idx (1 :: qs.map back1) x < 2 * t.t.size := by
    have := idx_lt (1 :: qs.map back1) x
    simp only [List.length_cons, List.length_map, Nat.pow_succ, ← hs] at this; omega
  have e : look (1 :: qs.map back1) (closeT s t) x = if x.testBit 1 = s then look qs t (sh x) else 0 := by
    unfold look closeT; dsimp only; rw [ofFn_get _ _ _ hi]
    simp only [idx, idx_back1]
    have e1 : ((x.testBit 1).toNat + 2 * idx qs (sh x)).testBit 0 = x.testBit 1 := by
      rw [Nat.testBit_zero]; cases x.testBit 1 <;> simp <;> omega
    have e2 : ((x.testBit 1).toNat + 2 * idx qs (sh x)) >>> 1 = idx qs (sh x) := by
      rw [Nat.shiftRight_eq_div_pow]; cases x.testBit 1 <;> simp <;> omega
    rw [e1, e2]; split <;> simp
  rw [e]; simp only [W, B]; split
  · exact h1
  · simp

/-- Put bit `b` in at position `j`. -/
def ins (b : Nat) : Nat → Nat → Nat
  | 0, y => b + 2 * y
  | j + 1, y => y % 2 + 2 * ins b j (y / 2)

theorem idx_ins (pre post : List Nat) (q x : Nat) :
    idx (pre ++ q :: post) x = ins (x.testBit q).toNat pre.length (idx (pre ++ post) x) := by
  induction pre with
  | nil => rfl
  | cons p pre ih =>
    simp only [List.cons_append, idx, List.length_cons, ins, ih]
    have : (x.testBit p).toNat ≤ 1 := Bool.toNat_le _
    rw [show ((x.testBit p).toNat + 2 * idx (pre ++ post) x) % 2 = (x.testBit p).toNat by omega,
      show ((x.testBit p).toNat + 2 * idx (pre ++ post) x) / 2 = idx (pre ++ post) x by omega]

/-- Stop tracking the parity at position `j`: it is known to be 0 (`fresh`), or the larger of both values is used. -/
def dropT (j : Nat) (fresh : Bool) (t : Tab) : Tab :=
  ⟨Array.ofFn (n := t.t.size / 2) fun i =>
    if fresh then t.t[ins 0 j i.1]! else max t.t[ins 0 j i.1]! t.t[ins 1 j i.1]!, t.ex⟩

theorem dropT_look {pre post : List Nat} {q : Nat} {t : Tab} {fresh : Bool} {x : Nat}
    (hs : t.t.size = 2 ^ (pre ++ q :: post).length) (hx : fresh = true → x.testBit q = false) :
    look (pre ++ q :: post) t x ≤ look (pre ++ post) (dropT pre.length fresh t) x := by
  have hi : idx (pre ++ post) x < t.t.size / 2 := by
    have := idx_lt (pre ++ post) x
    simp only [List.length_append, List.length_cons, ← Nat.add_assoc, Nat.pow_succ] at hs this ⊢; omega
  unfold look dropT; dsimp only; rw [ofFn_get _ _ _ hi, idx_ins]
  apply Nat.mul_le_mul_right
  cases fresh with
  | true => simp [hx rfl]
  | false => cases x.testBit q <;> simp <;> omega

/-- Remove the parities that are not open yet and those chosen by `cut`. -/
def relax (O : Nat) (cut : Nat → Bool) : List Nat → List Nat → Tab → List Nat × Tab
  | pre, [], t => (pre, t)
  | pre, q :: post, t =>
    if !O.testBit q || cut q then relax O cut pre post (dropT pre.length (!O.testBit q) t)
    else relax O cut (pre ++ [q]) post t

theorem relax_bound {c : Nat} {l : List Op} {O : Nat} {cut : Nat → Bool} : ∀ (post pre : List Nat) (t : Tab),
    t.t.size = 2 ^ (pre ++ post).length → Bound c l (look (pre ++ post) t) O →
    (relax O cut pre post t).2.t.size = 2 ^ (relax O cut pre post t).1.length ∧
      Bound c l (look (relax O cut pre post t).1 (relax O cut pre post t).2) O
  | [], pre, t, hs, h => by simpa [relax] using And.intro hs h
  | q :: post, pre, t, hs, h => by
    unfold relax; split
    · apply relax_bound post pre
      · simp only [dropT, Array.size_ofFn, hs, List.length_append, List.length_cons, ← Nat.add_assoc, Nat.pow_succ]
        omega
      · intro x hx
        refine Nat.le_trans (h x hx) (Nat.mul_le_mul_right _ (dropT_look hs ?_))
        intro hf
        have := congrArg (·.testBit q) hx
        simp only [Nat.testBit_or] at this
        revert this hf; cases x.testBit q <;> cases O.testBit q <;> simp
    · apply relax_bound post (pre ++ [q])
      · simpa using hs
      · simpa using h

/-! ## Steps with their tables -/

/-- Some mechanisms of a step, and the table that is valid just before them. -/
structure Block where
  ms : List Mech
  tab : Tab

/-- A step: tracked parities `qs`, parities `O` that may be in use, detection event `s` of the detector it closes. -/
structure Step where
  qs : List Nat
  O : Nat
  blocks : List Block
  s : Bool

def opsB (bs : List Block) (l : List Op) : List Op :=
  match bs with
  | [] => l
  | b :: bs => flips b.ms ++ opsB bs l

def opsS : List Step → List Op
  | [] => []
  | a :: r => opsB a.blocks (.close a.s :: opsS r)

/-- All tables of a step are valid. -/
def GoodB (c : Nat) (qs : List Nat) (O : Nat) (l : List Op) : List Block → Prop
  | [] => True
  | b :: bs => Bound c (flips b.ms ++ opsB bs l) (look qs b.tab) O ∧ (∀ m ∈ b.ms, m.flip ||| O = O ∧ 0 < m.b) ∧
      GoodB c qs O l bs

def GoodS (c : Nat) : List Step → Prop
  | [] => True
  | a :: r => GoodB c a.qs a.O (.close a.s :: opsS r) a.blocks ∧ GoodS c r

/-! ### Computing them -/

def backFlips (qs : List Nat) (t : Tab) : List Mech → Tab
  | [] => t
  | m :: ms => flipT (oddsTab m) (shiftOf m) (idx qs m.flip) (backFlips qs t ms)

def backBlocks (qs : List Nat) (t : Tab) : List (List Mech) → List Block × Tab
  | [] => ([], t)
  | b :: bs =>
    let r := backBlocks qs t bs
    let u := backFlips qs r.2 b
    (⟨b, u⟩ :: r.1, u)

def fours : List Mech → List (List Mech)
  | a :: b :: c :: d :: l => [a, b, c, d] :: fours l
  | [] => []
  | l => [l]

theorem fours_flatten : ∀ l, (fours l).flatten = l
  | a :: b :: c :: d :: l => by simp [fours, fours_flatten l]
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl

/-- One table for every four mechanisms, or only one for the whole step, which needs less memory. -/
def chunks (whole : Bool) (l : List Mech) : List (List Mech) := if whole then [l] else fours l

theorem chunks_flatten (whole : Bool) (l : List Mech) : (chunks whole l).flatten = l := by
  unfold chunks; split
  · simp
  · exact fours_flatten l

def full : Nat := 2 ^ 60
def endTable (c : Nat) : Tab :=
  ⟨if c = 0 then #[full, 0] else if c = 1 then #[0, full] else #[full, full], S - 60⟩

/-- Change the exponent so that the largest entry has 61 bits: exactly if it grows, otherwise rounded up. -/
def norm (t : Tab) : Tab :=
  let top := (t.t.foldl max 0).log2
  if top ≤ 60 then
    let k := min (60 - top) t.ex
    ⟨t.t.map (· <<< k), t.ex - k⟩
  else ⟨t.t.map (fun x => x >>> (top - 60) + 1), t.ex + (top - 60)⟩

theorem map_get (t : Array Nat) (f : Nat → Nat) (i : Nat) (h : i < t.size) : (t.map f)[i]! = f t[i]! := by
  rw [getElem!_pos _ _ (by simpa using h), getElem!_pos t i h]; simp

theorem norm_bound {c : Nat} {l : List Op} {qs : List Nat} {t : Tab} {O : Nat}
    (hs : t.t.size = 2 ^ qs.length) (h : Bound c l (look qs t) O) :
    (norm t).t.size = 2 ^ qs.length ∧ Bound c l (look qs (norm t)) O := by
  unfold norm; dsimp only; split
  · refine ⟨by simpa using hs, fun x hx => Nat.le_trans (h x hx) (Nat.mul_le_mul_right _ (Nat.le_of_eq ?_))⟩
    unfold look; dsimp only
    rw [map_get _ _ _ (hs ▸ idx_lt qs x), Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add]
    congr 2; omega
  · refine ⟨by simpa using hs, fun x hx => Nat.le_trans (h x hx) (Nat.mul_le_mul_right _ ?_)⟩
    unfold look; dsimp only
    rw [map_get _ _ _ (hs ▸ idx_lt qs x), Nat.pow_add, Nat.mul_comm (2 ^ t.ex), ← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    exact Nat.le_of_lt (lt_shift _ _)

structure Back where
  steps : List Step
  qs : List Nat
  tab : Tab

/-- Tables for all steps, from the last one to the first. `O` holds the parities in use before the first step.
`cut` gives, for each step, the parities that are not tracked before it. -/
def back (whole : Bool) (c : Nat) : List (List Mech × Bool) → List Nat → Nat → Back
  | [], _, _ => ⟨[], [0], endTable c⟩
  | (ms, s) :: l, cuts, O =>
    let O' := ms.foldl (fun x m => x ||| m.flip) O
    let r := back whole c l cuts.tail (sh O')
    let qs := 1 :: r.qs.map back1
    let u := backBlocks qs (norm (closeT s r.tab)) (chunks whole ms)
    let cut := cuts.headD 0
    let v := relax O (fun q => cut.testBit q) [] qs u.2
    ⟨⟨qs, O', u.1, s⟩ :: r.steps, v.1, v.2⟩

theorem foldl_or (ms : List Mech) : ∀ O, O ||| ms.foldl (fun x m => x ||| m.flip) O = ms.foldl (fun x m => x ||| m.flip) O ∧
    ∀ m ∈ ms, m.flip ||| ms.foldl (fun x m => x ||| m.flip) O = ms.foldl (fun x m => x ||| m.flip) O := by
  have trans : ∀ {a b c : Nat}, a ||| b = b → b ||| c = c → a ||| c = c := by
    intro a b c h1 h2; rw [← h2, ← Nat.or_assoc, h1]
  induction ms with
  | nil => intro O; simp
  | cons m ms ih =>
    intro O
    obtain ⟨h1, h2⟩ := ih (O ||| m.flip)
    simp only [List.foldl_cons]
    have a1 : O ||| (O ||| m.flip) = O ||| m.flip := by rw [← Nat.or_assoc, Nat.or_self]
    have a2 : m.flip ||| (O ||| m.flip) = O ||| m.flip := by
      rw [Nat.or_comm O, ← Nat.or_assoc, Nat.or_self]
    refine ⟨trans a1 h1, fun n hn => ?_⟩
    rcases List.mem_cons.1 hn with rfl | hn
    · exact trans a2 h1
    · exact h2 n hn

theorem backFlips_bound {c : Nat} {l : List Op} {qs : List Nat} {t : Tab} {O : Nat}
    (hs : t.t.size = 2 ^ qs.length) (h : Bound c l (look qs t) O) : ∀ ms : List Mech,
    (∀ m ∈ ms, m.flip ||| O = O ∧ 0 < m.b) →
    (backFlips qs t ms).t.size = 2 ^ qs.length ∧ Bound c (flips ms ++ l) (look qs (backFlips qs t ms)) O
  | [], _ => ⟨hs, by simpa [flips, backFlips] using h⟩
  | m :: ms, hm => by
    obtain ⟨h1, h2⟩ := backFlips_bound hs h ms fun n hn => hm n (List.mem_cons_of_mem _ hn)
    have h3 := hm m List.mem_cons_self
    refine ⟨by rw [backFlips, flipT_size, h1], ?_⟩
    simpa [flips, backFlips] using flipT_bound m h1 h3.2 h3.1 h2

theorem backBlocks_bound {c : Nat} {l : List Op} {qs : List Nat} {t : Tab} {O : Nat}
    (hs : t.t.size = 2 ^ qs.length) (h : Bound c l (look qs t) O) : ∀ bs : List (List Mech),
    (∀ b ∈ bs, ∀ m ∈ b, m.flip ||| O = O ∧ 0 < m.b) →
    (backBlocks qs t bs).2.t.size = 2 ^ qs.length ∧
      Bound c (opsB (backBlocks qs t bs).1 l) (look qs (backBlocks qs t bs).2) O ∧
      GoodB c qs O l (backBlocks qs t bs).1 ∧ opsB (backBlocks qs t bs).1 l = flips bs.flatten ++ l
  | [], _ => ⟨hs, h, trivial, by simp [backBlocks, opsB, flips]⟩
  | b :: bs, hm => by
    obtain ⟨h1, h2, h3, h4⟩ := backBlocks_bound hs h bs fun n hn => hm n (List.mem_cons_of_mem _ hn)
    have hb := hm b List.mem_cons_self
    obtain ⟨h5, h6⟩ := backFlips_bound h1 h2 b hb
    exact ⟨h5, h6, ⟨h6, hb, h3⟩, by simp only [backBlocks, opsB, h4]; simp [flips]⟩

theorem endTable_bound (c O : Nat) : (endTable c).t.size = 2 ^ [0].length ∧ Bound c [] (look [0] (endTable c)) O := by
  constructor
  · unfold endTable; dsimp only; split
    · rfl
    · split <;> rfl
  · intro x _
    have hu : full * 2 ^ (S - 60) = unit := by unfold full unit S; rw [← Nat.pow_add]
    simp only [W, B, look, idx, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    split
    · rename_i e; subst e
      rw [Nat.mul_one, ← hu]
      unfold endTable; dsimp only
      apply Nat.mul_le_mul_right
      split
      · rename_i e; subst e; simp
      · split
        · rename_i e; subst e; simp
        · cases x.testBit 0 <;> simp
    · simp

theorem back_bound (whole : Bool) (c : Nat) : ∀ (l : List (List Mech × Bool)) (cuts : List Nat) (O : Nat),
    (∀ a ∈ l, ∀ m ∈ a.1, 0 < m.b) →
    (back whole c l cuts O).tab.t.size = 2 ^ (back whole c l cuts O).qs.length ∧
      Bound c (opsS (back whole c l cuts O).steps) (look (back whole c l cuts O).qs (back whole c l cuts O).tab) O ∧
      GoodS c (back whole c l cuts O).steps ∧ opsS (back whole c l cuts O).steps = opsOf l
  | [], _, O, _ => ⟨(endTable_bound c O).1, (endTable_bound c O).2, trivial, rfl⟩
  | (ms, s) :: l, cuts, O, hb => by
    obtain ⟨hO, hO'⟩ := foldl_or ms O
    obtain ⟨h1, h2, h3, h4⟩ := back_bound whole c l cuts.tail (sh (ms.foldl (fun x m => x ||| m.flip) O))
      fun a ha => hb a (List.mem_cons_of_mem _ ha)
    have hc := closeT_bound s h1 h2
    have hs : (closeT s (back whole c l cuts.tail (sh (ms.foldl (fun x m => x ||| m.flip) O))).tab).t.size =
        2 ^ (1 :: (back whole c l cuts.tail (sh (ms.foldl (fun x m => x ||| m.flip) O))).qs.map back1).length := by
      simp only [closeT, Array.size_ofFn, h1, List.length_cons, List.length_map, Nat.pow_succ]; omega
    obtain ⟨hs', hc'⟩ := norm_bound hs hc
    obtain ⟨h5, h6, h7, h8⟩ := backBlocks_bound hs' hc' (chunks whole ms) (by
      intro b hb' m hm
      have : m ∈ ms := by rw [← chunks_flatten whole ms]; exact List.mem_flatten.2 ⟨b, hb', hm⟩
      exact ⟨hO' m this, hb (ms, s) List.mem_cons_self m this⟩)
    rw [chunks_flatten] at h8
    have h9 : Bound c _ _ O := fun x hx => h6 x (by rw [← hO, ← Nat.or_assoc, hx])
    obtain ⟨h10, h11⟩ := relax_bound (cut := fun q => (cuts.headD 0).testBit q) _ [] _ h5 h9
    exact ⟨h10, h11, ⟨h7, h3⟩, by simp only [back, opsS, opsOf]; rw [h8, h4]⟩

/-! ## The forward pass -/

/-- Total value of a list of states. -/
def V (h : Nat → Nat) (L : List (Nat × Nat)) : Nat := (L.map fun s => s.2 * h s.1).sum

/-- States with masses, a hash index that only serves speed, the charge, and whether every charge was allowed. -/
structure St where
  arr : Array (Nat × Nat)
  ix : Array Nat
  charge : Nat
  ok : Bool

/-- Join a state with the one at position `j` if they are equal, otherwise append it. -/
def add (arr : Array (Nat × Nat)) (j k m : Nat) : Array (Nat × Nat) :=
  if h : j < arr.size then
    let old := arr[j]
    if old.1 = k then arr.set j (k, old.2 + m) else arr.push (k, m)
  else arr.push (k, m)

theorem V_append (h : Nat → Nat) (L K : List (Nat × Nat)) : V h (L ++ K) = V h L + V h K := by simp [V]

theorem V_set (h : Nat → Nat) (k m : Nat) : ∀ (L : List (Nat × Nat)) (j : Nat) (hj : j < L.length), L[j].1 = k →
    V h (L.set j (k, L[j].2 + m)) = V h L + m * h k
  | s :: L, 0, _, e => by simp only [List.getElem_cons_zero] at e; subst e; simp [V, Nat.add_mul]; omega
  | s :: L, j + 1, hj, e => by
    have ih := V_set h k m L j (by simpa using hj) (by simpa using e)
    simp only [V, List.getElem_cons_succ, List.set_cons_succ, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem add_V (h : Nat → Nat) (arr : Array (Nat × Nat)) (j k m : Nat) :
    V h (add arr j k m).toList = V h arr.toList + m * h k := by
  have push : V h (arr.push (k, m)).toList = V h arr.toList + m * h k := by
    rw [Array.toList_push, V_append]; simp [V]
  unfold add; split
  · rename_i hj
    dsimp only
    split
    · rename_i e
      rw [Array.toList_set]
      exact V_set h k m arr.toList j (by simpa using hj) (by simpa using e)
    · exact push
  · exact push

def hash (k bits : Nat) : Nat := ((k.toUInt64 * 0x9E3779B97F4A7C15) >>> (64 - bits.toUInt64)).toNat

/-- Slot of key `k`: slot number and entry (0: free). -/
def probe (arr : Array (Nat × Nat)) (ix : Array Nat) (k : Nat) : Nat → Nat → Nat × Nat
  | 0, i => (i, 0)
  | n + 1, i =>
    let i := if i < ix.size then i else 0
    let e := ix[i]!
    if e = 0 then (i, 0) else if (arr[e - 1]!).1 = k then (i, e) else probe arr ix k n (i + 1)

/-- Keep a state if its possible contribution (in the unit of the table) exceeds `floor`, otherwise discard it and
charge that contribution. -/
def put (qs : List Nat) (tab : Tab) (O tw bits floor : Nat) (st : St) (k m : Nat) : St :=
  match st with
  | ⟨arr, ix, charge, ok⟩ =>
    let worth := m * tab.t[idx qs (k ^^^ tw)]!
    if worth ≤ floor then ⟨arr, ix, charge + worth <<< tab.ex, ok && k ||| O == O⟩
    else
      let e := probe arr ix k 32 (hash k bits)
      if e.2 = 0 then
        let n := arr.size
        ⟨add arr n k m, ix.set! e.1 (n + 1), charge, ok⟩
      else ⟨add arr (e.2 - 1) k m, ix, charge, ok⟩

/-- Give up all states worth no more than `floor`, and build a new index. -/
def prune (qs : List Nat) (tab : Tab) (O tw bits floor : Nat) (st : St) : St :=
  st.arr.foldl (fun a s => put qs tab O tw bits floor a s.1 s.2) ⟨#[], Array.replicate (2 ^ bits) 0, st.charge, st.ok⟩

def fwdFlip (up : Bool) (qs : List Nat) (tab : Tab) (O tw bits floor : Nat) (st : St) (m : Mech) : St :=
  let r := if up then oddsUp m else oddsDn m
  st.arr.foldl (fun a s => put qs tab O tw bits floor a (s.1 ^^^ m.flip) (if up then mulUp r s.2 else mulDn r s.2)) st

def fwdBlocks (up : Bool) (qs : List Nat) (O tw bits floor : Nat) : List Block → St → St
  | [], st => st
  | b :: bs, st => fwdBlocks up qs O tw bits floor bs
      (b.ms.foldl (fwdFlip up qs b.tab O tw bits (floor >>> b.tab.ex)) (prune qs b.tab O tw bits (floor >>> b.tab.ex) st))

def closeF (s : Bool) (st : St) : St :=
  { st with arr := st.arr.filterMap fun a => if a.1.testBit 1 = s then some (sh a.1, a.2) else none }

/-- `up`: all roundings upwards and every discarded state charged, an upper bound for the class of the tables.
Otherwise all roundings downwards, a lower bound for any class; states are then ranked for the other class (`tw = 1`). -/
def fwd (up : Bool) (tw bits : Nat) : List Step → List Nat → St → St
  | [], _, st => st
  | a :: r, fl, st => fwd up tw bits r fl.tail (closeF a.s (fwdBlocks up a.qs a.O tw bits (fl.headD 0) a.blocks st))

/-- Kept mass in class `c`. -/
def kept (c : Nat) (st : St) : Nat := (st.arr.toList.map fun s => if s.1 = c then s.2 else 0).sum

def start : St := ⟨#[(0, unit)], #[], 0, true⟩

/-! ### Upper bound -/

def Phi (c : Nat) (l : List Op) (st : St) : Nat := unit * V (W c l) st.arr.toList + st.charge * B l

theorem put_up {c : Nat} {l : List Op} {qs : List Nat} {tab : Tab} {O bits floor : Nat} (st : St) (k m : Nat)
    (h : Bound c l (look qs tab) O) (ok : (put qs tab O 0 bits floor st k m).ok = true) :
    st.ok = true ∧ Phi c l st + unit * (m * W c l k) ≤ Phi c l (put qs tab O 0 bits floor st k m) := by
  obtain ⟨arr, ix, charge, o⟩ := st
  simp only [put, Nat.xor_zero] at ok ⊢
  split at ok <;> rename_i hw
  · rw [ite_eq_left hw]
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    refine ⟨ok.1, ?_⟩
    have := Nat.mul_le_mul_left m (h k ok.2)
    simp only [Phi, look, Nat.shiftLeft_eq] at this ⊢
    grind
  · rw [ite_eq_right hw]
    split at ok <;> rename_i he
    · rw [ite_eq_left he]; exact ⟨ok, by simp only [Phi, add_V]; grind⟩
    · rw [ite_eq_right he]; exact ⟨ok, by simp only [Phi, add_V]; grind⟩

theorem fold_up {c : Nat} {l : List Op} {qs : List Nat} {tab : Tab} {O bits floor : Nat}
    (h : Bound c l (look qs tab) O) (f g : Nat → Nat) : ∀ (L : List (Nat × Nat)) (st : St),
    (L.foldl (fun a s => put qs tab O 0 bits floor a (f s.1) (g s.2)) st).ok = true →
    st.ok = true ∧ Phi c l st + unit * (L.map fun s => g s.2 * W c l (f s.1)).sum ≤
      Phi c l (L.foldl (fun a s => put qs tab O 0 bits floor a (f s.1) (g s.2)) st)
  | [], st, ok => ⟨ok, by simp⟩
  | s :: L, st, ok => by
    obtain ⟨h1, h2⟩ := fold_up h f g L _ ok
    obtain ⟨h3, h4⟩ := put_up st _ _ h h1
    refine ⟨h3, ?_⟩
    simp only [List.map_cons, List.sum_cons, List.foldl_cons, Nat.mul_add] at h2 ⊢
    omega

theorem prune_up {c : Nat} {l : List Op} {qs : List Nat} {tab : Tab} {O bits floor : Nat} (st : St)
    (h : Bound c l (look qs tab) O) (ok : (prune qs tab O 0 bits floor st).ok = true) :
    st.ok = true ∧ Phi c l st ≤ Phi c l (prune qs tab O 0 bits floor st) := by
  unfold prune at ok ⊢
  rw [← Array.foldl_toList] at ok ⊢
  obtain ⟨h1, h2⟩ := fold_up h (fun x => x) (fun x => x) _ _ ok
  refine ⟨h1, Nat.le_trans ?_ h2⟩
  simp [Phi, V]; omega

theorem flip_up {c : Nat} {l : List Op} {qs : List Nat} {tab : Tab} {O bits floor : Nat} (st : St) (m : Mech)
    (hb : 0 < m.b) (h : Bound c l (look qs tab) O) (ok : (fwdFlip true qs tab O 0 bits floor st m).ok = true) :
    st.ok = true ∧ Phi c (.flip m :: l) st ≤ m.b * Phi c l (fwdFlip true qs tab O 0 bits floor st m) := by
  unfold fwdFlip at ok ⊢
  simp only [ite_true] at ok ⊢
  rw [← Array.foldl_toList] at ok ⊢
  obtain ⟨h1, h2⟩ := fold_up h (fun x => x ^^^ m.flip) (fun x => mulUp (oddsUp m) x) _ _ ok
  refine ⟨h1, Nat.le_trans ?_ (Nat.mul_le_mul_left _ h2)⟩
  have key : ∀ L : List (Nat × Nat), V (W c (.flip m :: l)) L ≤
      m.b * (V (W c l) L + (L.map fun s => mulUp (oddsUp m) s.2 * W c l (s.1 ^^^ m.flip)).sum) := by
    intro L
    induction L with
    | nil => simp [V]
    | cons s L ih =>
      have := Nat.mul_le_mul_right (W c l (s.1 ^^^ m.flip)) (up_mul m hb s.2)
      simp only [V, List.map_cons, List.sum_cons, W] at ih ⊢
      grind
  have := Nat.mul_le_mul_left unit (key st.arr.toList)
  simp only [Phi, B]
  grind

/-- Without its first mechanisms, a suffix has a smaller weight, so the table of the block serves inside it. -/
theorem Bound.tail {c : Nat} {m : Mech} {l : List Op} {g : Nat → Nat} {O : Nat} (hb : 0 < m.b)
    (h : Bound c (.flip m :: l) g O) : Bound c l g O := by
  intro x hx
  have h1 := h x hx
  simp only [W, B] at h1
  apply Nat.le_of_mul_le_mul_left _ hb
  have : m.b * (unit * W c l x) ≤ unit * (m.b * W c l x + m.a * W c l (x ^^^ m.flip)) := by grind
  grind

theorem flips_up {c : Nat} {l : List Op} {qs : List Nat} {tab : Tab} {O bits floor : Nat} :
    ∀ (ms : List Mech) (st : St), (∀ m ∈ ms, 0 < m.b) → Bound c (flips ms ++ l) (look qs tab) O →
    (ms.foldl (fwdFlip true qs tab O 0 bits floor) st).ok = true →
    st.ok = true ∧ Phi c (flips ms ++ l) st ≤ B (flips ms) * Phi c l (ms.foldl (fwdFlip true qs tab O 0 bits floor) st)
  | [], st, _, _, ok => ⟨ok, by simp [flips, B]⟩
  | m :: ms, st, hb, h, ok => by
    have hm := hb m List.mem_cons_self
    have h' : Bound c (flips ms ++ l) (look qs tab) O := Bound.tail hm h
    obtain ⟨h1, h2⟩ := flips_up ms _ (fun n hn => hb n (List.mem_cons_of_mem _ hn)) h' ok
    obtain ⟨h3, h4⟩ := flip_up st m hm h' h1
    refine ⟨h3, Nat.le_trans h4 ?_⟩
    have := Nat.mul_le_mul_left m.b h2
    simp only [flips, List.map_cons, B, List.foldl_cons] at this ⊢
    rw [Nat.mul_assoc]; exact this

theorem B_append (l k : List Op) : B (l ++ k) = B l * B k := by
  induction l with
  | nil => simp [B]
  | cons o l ih => cases o <;> simp [B, ih, Nat.mul_assoc]

/-- Product of the `b` in some blocks. -/
def BB : List Block → Nat
  | [] => 1
  | b :: bs => B (flips b.ms) * BB bs

theorem blocks_up {c : Nat} {l : List Op} {qs : List Nat} {O bits floor : Nat} : ∀ (bs : List Block) (st : St),
    GoodB c qs O l bs → (fwdBlocks true qs O 0 bits floor bs st).ok = true →
    st.ok = true ∧ Phi c (opsB bs l) st ≤ BB bs * Phi c l (fwdBlocks true qs O 0 bits floor bs st)
  | [], st, _, ok => ⟨ok, by simp [fwdBlocks, opsB, BB]⟩
  | b :: bs, st, hg, ok => by
    obtain ⟨g1, g2, g3⟩ := hg
    obtain ⟨h1, h2⟩ := blocks_up bs _ g3 ok
    obtain ⟨h3, h4⟩ := flips_up b.ms _ (fun m hm => (g2 m hm).2) g1 h1
    obtain ⟨h5, h6⟩ := prune_up st g1 h3
    refine ⟨h5, Nat.le_trans h6 (Nat.le_trans h4 ?_)⟩
    simp only [BB, fwdBlocks, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h2

theorem close_V (c : Nat) (l : List Op) (s : Bool) (st : St) :
    V (W c l) (closeF s st).arr.toList = V (W c (.close s :: l)) st.arr.toList := by
  unfold closeF
  rw [Array.toList_filterMap]
  induction st.arr.toList with
  | nil => rfl
  | cons a L ih =>
    simp only [V, W] at ih ⊢
    by_cases h : a.1.testBit 1 = s
    · simp only [List.filterMap_cons, h, ite_true, List.map_cons, List.sum_cons, ih]
    · simp only [List.filterMap_cons, h, ite_false, List.map_cons, List.sum_cons, ih, Nat.mul_zero, Nat.zero_add]

def BS : List Step → Nat
  | [] => 1
  | a :: r => BB a.blocks * BS r

theorem fwd_up {c bits : Nat} : ∀ (l : List Step) (fl : List Nat) (st : St), GoodS c l →
    (fwd true 0 bits l fl st).ok = true →
    st.ok = true ∧ Phi c (opsS l) st ≤ BS l * Phi c [] (fwd true 0 bits l fl st)
  | [], _, st, _, ok => ⟨ok, by simp [fwd, opsS, BS]⟩
  | a :: r, fl, st, hg, ok => by
    obtain ⟨g1, g2⟩ := hg
    obtain ⟨h1, h2⟩ := fwd_up r _ _ g2 ok
    obtain ⟨h3, h4⟩ := blocks_up a.blocks st g1 h1
    refine ⟨h3, Nat.le_trans h4 ?_⟩
    simp only [BS, fwd, Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_of_eq ?_) h2)
    simp only [Phi, close_V, B]; rfl

/-! ### Lower bound -/

theorem put_dn {c : Nat} {l : List Op} {qs : List Nat} {tab : Tab} {O tw bits floor : Nat} (st : St) (k m : Nat) :
    V (W c l) (put qs tab O tw bits floor st k m).arr.toList ≤ V (W c l) st.arr.toList + m * W c l k := by
  obtain ⟨arr, ix, charge, o⟩ := st
  simp only [put]
  split
  · exact Nat.le_add_right _ _
  · split <;> exact Nat.le_of_eq (add_V _ _ _ _ _)

theorem fold_dn {c : Nat} {l : List Op} {qs : List Nat} {tab : Tab} {O tw bits floor : Nat} (f g : Nat → Nat) :
    ∀ (L : List (Nat × Nat)) (st : St),
    V (W c l) (L.foldl (fun a s => put qs tab O tw bits floor a (f s.1) (g s.2)) st).arr.toList ≤
      V (W c l) st.arr.toList + (L.map fun s => g s.2 * W c l (f s.1)).sum
  | [], st => by simp
  | s :: L, st => by
    have h1 := fold_dn (c := c) (l := l) (qs := qs) (tab := tab) (O := O) (tw := tw) (bits := bits) (floor := floor) f g L
      (put qs tab O tw bits floor st (f s.1) (g s.2))
    have h2 := put_dn (c := c) (l := l) (qs := qs) (tab := tab) (O := O) (tw := tw) (bits := bits) (floor := floor) st
      (f s.1) (g s.2)
    simp only [List.map_cons, List.sum_cons, List.foldl_cons] at h1 ⊢
    omega

theorem prune_dn {c : Nat} {l : List Op} {qs : List Nat} {tab : Tab} {O tw bits floor : Nat} (st : St) :
    V (W c l) (prune qs tab O tw bits floor st).arr.toList ≤ V (W c l) st.arr.toList := by
  unfold prune
  rw [← Array.foldl_toList]
  refine Nat.le_trans (fold_dn (fun x => x) (fun x => x) _ _) ?_
  simp [V]

theorem flip_dn {c : Nat} {l : List Op} {qs : List Nat} {tab : Tab} {O tw bits floor : Nat} (st : St) (m : Mech) :
    m.b * V (W c l) (fwdFlip false qs tab O tw bits floor st m).arr.toList ≤ V (W c (.flip m :: l)) st.arr.toList := by
  unfold fwdFlip
  simp only [Bool.false_eq_true, ite_false]
  rw [← Array.foldl_toList]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (fold_dn (fun x => x ^^^ m.flip) (fun x => mulDn (oddsDn m) x) _ _)) ?_
  generalize st.arr.toList = L
  induction L with
  | nil => simp [V]
  | cons s L ih =>
    have := Nat.mul_le_mul_right (W c l (s.1 ^^^ m.flip)) (dn_mul m s.2)
    simp only [V, List.map_cons, List.sum_cons, W] at ih ⊢
    grind

theorem flips_dn {c : Nat} {l : List Op} {qs : List Nat} {tab : Tab} {O tw bits floor : Nat} :
    ∀ (ms : List Mech) (st : St),
    B (flips ms) * V (W c l) (ms.foldl (fwdFlip false qs tab O tw bits floor) st).arr.toList ≤
      V (W c (flips ms ++ l)) st.arr.toList
  | [], st => by simp [flips, B]
  | m :: ms, st => by
    have h1 := flips_dn (c := c) (l := l) (qs := qs) (tab := tab) (O := O) (tw := tw) (bits := bits) (floor := floor) ms
      (fwdFlip false qs tab O tw bits floor st m)
    have h2 := flip_dn (c := c) (l := flips ms ++ l) (qs := qs) (tab := tab) (O := O) (tw := tw) (bits := bits)
      (floor := floor) st m
    refine Nat.le_trans ?_ h2
    simp only [flips, List.map_cons, B, List.foldl_cons, Nat.mul_assoc] at h1 ⊢
    exact Nat.mul_le_mul_left _ h1

theorem blocks_dn {c : Nat} {l : List Op} {qs : List Nat} {O tw bits floor : Nat} : ∀ (bs : List Block) (st : St),
    BB bs * V (W c l) (fwdBlocks false qs O tw bits floor bs st).arr.toList ≤ V (W c (opsB bs l)) st.arr.toList
  | [], st => by simp [fwdBlocks, opsB, BB]
  | b :: bs, st => by
    refine Nat.le_trans ?_ (prune_dn (qs := qs) (tab := b.tab) (O := O) (tw := tw) (bits := bits) (floor := floor >>> b.tab.ex) st)
    refine Nat.le_trans ?_ (flips_dn (qs := qs) (tab := b.tab) (O := O) (tw := tw) (bits := bits) (floor := floor >>> b.tab.ex) b.ms _)
    simp only [BB, fwdBlocks, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (blocks_dn bs _)

theorem fwd_dn {c tw bits : Nat} : ∀ (l : List Step) (fl : List Nat) (st : St),
    BS l * V (W c []) (fwd false tw bits l fl st).arr.toList ≤ V (W c (opsS l)) st.arr.toList
  | [], _, st => by simp [fwd, opsS, BS]
  | a :: r, fl, st => by
    refine Nat.le_trans ?_ (blocks_dn (qs := a.qs) (O := a.O) (tw := tw) (bits := bits) (floor := fl.headD 0) a.blocks st)
    simp only [BS, fwd, Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    rw [← close_V]
    exact fwd_dn r _ _

/-! ## The checker -/

theorem kept_eq (c : Nat) (st : St) : V (W c []) st.arr.toList = kept c st := by
  unfold kept V
  congr 1
  apply List.map_congr_left
  intro s _
  simp only [W]; split <;> simp

/-- Untrusted advice: parities to stop tracking before each step, and for both passes the size of the hash index and
the floors below which states are discarded. -/
structure Hint where
  whole : Bool
  cuts : List Nat
  bitsUp : Nat
  floorsUp : List Nat
  bitsDn : Nat
  floorsDn : List Nat

/-- Enclosure numbers for a decision for class `a` against class `1 - a`: kept mass of `a` from below, kept mass and
charge of the other class from above. -/
def numbers (st : List (List Mech × Bool)) (a : Nat) (h : Hint) : Nat × Nat × Nat × Bool :=
  let t := back h.whole (1 - a) st h.cuts 1
  let hi := fwd true 0 h.bitsUp t.steps h.floorsUp start
  let lo := fwd false 1 h.bitsDn t.steps h.floorsDn start
  (kept a lo, kept (1 - a) hi, hi.charge, hi.ok)

/-- Does the advice prove that class `a` is more likely than class `1 - a`? `ms` has to be in processing order. -/
def checkSorted (ms : List Mech) (n s a : Nat) (h : Hint) : Bool :=
  match steps (2 * s) 0 n ms with
  | none => false
  | some st =>
    let r := numbers st a h
    decide (a < 2) && decide (win n (2 * s) = 0) && ms.all (fun m => decide (0 < m.b)) && r.2.2.2 &&
      decide (unit * r.2.1 + r.2.2.1 < unit * r.1)

theorem target_bit (s c q : Nat) (hc : c < 2) : (2 * s + c).testBit (q + 1) = (2 * s).testBit (q + 1) := by
  rw [Nat.testBit_succ, Nat.testBit_succ]; congr 1; omega

theorem steps_target (s c : Nat) (hc : c < 2) : ∀ (k v : Nat) (ms : List Mech),
    steps (2 * s + c) v k ms = steps (2 * s) v k ms
  | 0, _, _ => rfl
  | k + 1, v, ms => by simp only [steps, steps_target s c hc k, target_bit s c v hc]

theorem win_target (n s c : Nat) (hc : c < 2) (h : win n (2 * s) = 0) : win n (2 * s + c) = c := by
  apply Nat.eq_of_testBit_eq; intro q
  have h' := congrArg (·.testBit q) h
  rw [win_bit] at h' ⊢
  cases q with
  | zero => simp
  | succ q =>
    simp only [Nat.zero_testBit] at h' ⊢
    have e : c.testBit (q + 1) = false := by rw [Nat.testBit_succ, show c / 2 = 0 by omega]; simp
    simp only [show ¬ (q + 1 = 0) by omega, ite_false] at h' ⊢
    rw [e, ← h', show n + (q + 1) = n + q + 1 by omega, target_bit s c _ hc]

theorem BS_pos (c : Nat) : ∀ l : List Step, GoodS c l → 0 < BS l
  | [], _ => Nat.one_pos
  | a :: r, h => by
    refine Nat.mul_pos ?_ (BS_pos c r h.2)
    have hb := h.1
    generalize (Op.close a.s :: opsS r) = l at hb
    generalize a.blocks = bs at hb
    induction bs with
    | nil => exact Nat.one_pos
    | cons b bs ih =>
      refine Nat.mul_pos ?_ (ih hb.2.2)
      have := hb.2.1
      generalize b.ms = ms at this
      induction ms with
      | nil => exact Nat.one_pos
      | cons m ms ih' =>
        exact Nat.mul_pos (this m List.mem_cons_self).2 (ih' fun n hn => this n (List.mem_cons_of_mem _ hn))

theorem steps_mem {T : Nat} : ∀ (k v : Nat) (ms : List Mech) (st : List (List Mech × Bool)), steps T v k ms = some st →
    (∀ m ∈ ms, 0 < m.b) → ∀ a ∈ st, ∀ m ∈ a.1, 0 < m.b
  | 0, _, ms, st, h, _ => by
    simp only [steps] at h; split at h
    · cases h; simp
    · cases h
  | k + 1, v, ms, st, h, hb => by
    simp only [steps] at h; split at h
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨st', h', rfl⟩ := h
      intro a ha m hm
      rcases List.mem_cons.1 ha with rfl | ha
      · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
        exact hb m' ((List.takeWhile_sublist _).subset hm')
      · exact steps_mem k (v + 1) _ st' h' (fun m hm => hb m ((List.dropWhile_sublist _).subset hm)) a ha m hm
    · cases h

/-- Upper limits from the advice: `some (u, l)` with `Z(1 - a) / Z(a) ≤ u / l`, see `ratio_sound`. -/
def ratioSorted (ms : List Mech) (n s a : Nat) (h : Hint) : Option (Nat × Nat) :=
  match steps (2 * s) 0 n ms with
  | none => none
  | some st =>
    let r := numbers st a h
    if decide (a < 2) && decide (win n (2 * s) = 0) && ms.all (fun m => decide (0 < m.b)) && r.2.2.2 then
      some (unit * r.2.1 + r.2.2.1, unit * r.1) else none

/-- **Enclosure of the ratio.** Whatever the advice, the weight of the other class is at most `u / l` times that of `a`,
and `l = 0` is allowed (it says nothing). -/
theorem ratioSorted_sound (ms : List Mech) (n s a u l : Nat) (h : Hint) (hc : ratioSorted ms n s a h = some (u, l)) :
    l * classWeight ms s (1 - a) ≤ u * classWeight ms s a := by
  unfold ratioSorted at hc
  split at hc
  · cases hc
  · rename_i st hst
    simp only [] at hc
    split at hc
    case isFalse => cases hc
    rename_i hc'
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨hu, hl⟩ := hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, numbers] at hc'
    simp only [numbers] at hu hl
    obtain ⟨⟨⟨ha, hn⟩, hb⟩, ok⟩ := hc'
    obtain ⟨-, -, good, ops⟩ := back_bound h.whole (1 - a) st h.cuts 1 (steps_mem n 0 ms st hst hb)
    have weights : ∀ c, c < 2 → W c (opsOf st) 0 = classWeight ms s c := by
      intro c hc
      have := steps_weight c (2 * s + c) n 0 ms st (by rw [steps_target s c hc]; exact hst)
        (by rw [Nat.zero_add]; exact win_target n s c hc hn) (fun _ _ u hu => absurd hu (Nat.not_lt_zero _)) 0
        (fun u hu => absurd hu (Nat.not_lt_zero _))
      rw [win_zero] at this; exact this
    obtain ⟨-, up⟩ := fwd_up _ h.floorsUp start good ok
    have dn := fwd_dn (c := a) (tw := 1) (bits := h.bitsDn) (back h.whole (1 - a) st h.cuts 1).steps h.floorsDn start
    have pos := BS_pos _ _ good
    rw [kept_eq] at dn
    simp only [Phi] at up
    rw [kept_eq] at up
    simp only [ B, ops, start, V, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      weights _ ha, weights (1 - a) (by omega), Nat.add_zero, Nat.zero_mul, Nat.mul_one] at up dn
    have upos : 0 < unit := Nat.two_pow_pos _
    simp only [start] at hu hl
    generalize back h.whole (1 - a) st h.cuts 1 = t at *
    rw [hu] at up
    subst hl
    generalize kept a _ = k at *
    apply Nat.le_of_mul_le_mul_left (c := unit * BS t.steps) ?_ (Nat.mul_pos upos pos)
    calc unit * BS t.steps * (unit * k * classWeight ms s (1 - a))
        = (unit * (unit * classWeight ms s (1 - a))) * (BS t.steps * k) := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ (BS t.steps * u) * (unit * classWeight ms s a) := Nat.mul_le_mul up dn
      _ = _ := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- Denominator of the printed risks. -/
def ppt : Nat := 10 ^ 12

/-- Upper limit, in units of `1 / ppt`, on the probability that the more likely decision `a` is wrong. -/
def riskSorted (ms : List Mech) (n s a : Nat) (h : Hint) : Option Nat :=
  match ratioSorted ms n s a h with
  | none => none
  | some (u, l) => if u + l = 0 then none else some ((u * ppt + (u + l) - 1) / (u + l))

theorem riskSorted_sound (ms : List Mech) (n s a r : Nat) (h : Hint) (hc : riskSorted ms n s a h = some r) :
    ppt * classWeight ms s (1 - a) ≤ r * (classWeight ms s a + classWeight ms s (1 - a)) := by
  unfold riskSorted at hc
  split at hc
  · cases hc
  · rename_i u l hul
    have main := ratioSorted_sound ms n s a u l h hul
    split at hc
    · cases hc
    · rename_i h0
      simp only [Option.some.injEq] at hc
      have pos : 0 < u + l := by omega
      have hr : u * ppt ≤ r * (u + l) := by
        have h1 := Nat.div_add_mod (u * ppt + (u + l) - 1) (u + l)
        have h2 := Nat.mod_lt (u * ppt + (u + l) - 1) pos
        rw [hc, Nat.mul_comm] at h1
        omega
      generalize classWeight ms s (1 - a) = y at *
      generalize classWeight ms s a = x at *
      apply Nat.le_of_mul_le_mul_left (c := u + l) ?_ pos
      calc (u + l) * (ppt * y) = ppt * (u * y) + ppt * (l * y) := by rw [← Nat.mul_add, ← Nat.add_mul]; simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
        _ ≤ ppt * (u * y) + ppt * (u * x) := Nat.add_le_add_left (Nat.mul_le_mul_left _ main) _
        _ = (u * ppt) * (x + y) := by rw [← Nat.mul_add, ← Nat.mul_add, Nat.add_comm y x]; simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
        _ ≤ (r * (u + l)) * (x + y) := Nat.mul_le_mul_right _ hr
        _ = _ := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- **Soundness.** If the check succeeds, class `a` has strictly more weight than the other class. -/
theorem checkSorted_sound (ms : List Mech) (n s a : Nat) (h : Hint) (hc : checkSorted ms n s a h = true) :
    classWeight ms s (1 - a) < classWeight ms s a := by
  unfold checkSorted at hc
  split at hc
  · cases hc
  · rename_i st hst
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, numbers] at hc
    obtain ⟨⟨⟨⟨ha, hn⟩, hb⟩, ok⟩, hlt⟩ := hc
    obtain ⟨-, -, good, ops⟩ := back_bound h.whole (1 - a) st h.cuts 1 (steps_mem n 0 ms st hst hb)
    have weights : ∀ c, c < 2 → W c (opsOf st) 0 = classWeight ms s c := by
      intro c hc
      have := steps_weight c (2 * s + c) n 0 ms st (by rw [steps_target s c hc]; exact hst)
        (by rw [Nat.zero_add]; exact win_target n s c hc hn) (fun _ _ u hu => absurd hu (Nat.not_lt_zero _)) 0
        (fun u hu => absurd hu (Nat.not_lt_zero _))
      rw [win_zero] at this; exact this
    obtain ⟨-, up⟩ := fwd_up _ h.floorsUp start good ok
    have dn := fwd_dn (c := a) (tw := 1) (bits := h.bitsDn) (back h.whole (1 - a) st h.cuts 1).steps h.floorsDn start
    have pos := BS_pos _ _ good
    have hlt := of_decide_eq_true hlt
    rw [kept_eq] at dn
    simp only [Phi] at up
    rw [kept_eq] at up
    simp only [ B, ops, start, V, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      weights _ ha, weights (1 - a) (by omega), Nat.add_zero, Nat.zero_mul, Nat.mul_one] at up dn
    have upos : 0 < unit := Nat.two_pow_pos _
    have h1 := Nat.mul_lt_mul_of_pos_left hlt pos
    have h2 := Nat.mul_le_mul_left unit dn
    apply Nat.lt_of_mul_lt_mul_left (a := unit * unit)
    calc unit * unit * classWeight ms s (1 - a) = unit * (unit * classWeight ms s (1 - a)) := Nat.mul_assoc _ _ _
      _ ≤ _ := up
      _ < _ := h1
      _ = _ := Nat.mul_left_comm _ _ _
      _ ≤ _ := h2
      _ = _ := (Nat.mul_assoc _ _ _).symm

/-- First detector of a mechanism (plus one). -/
def low (f : Nat) : Nat := let g := f >>> 1 <<< 1; (g ^^^ (g &&& (g - 1))).log2

/-- Processing order: by first detector, then the likely mechanisms first. -/
def before (m n : Mech) : Bool :=
  low m.flip < low n.flip || (low m.flip == low n.flip && decide (n.a * m.b ≤ m.a * n.b))

def prepare (ms : List Mech) : List Mech := ms.mergeSort before

/-- **The statement for the model as given**, in whatever order its mechanisms are listed. -/
theorem check_sound (ms : List Mech) (n s a : Nat) (h : Hint) (hc : checkSorted (prepare ms) n s a h = true) :
    classWeight ms s (1 - a) < classWeight ms s a := by
  have := checkSorted_sound _ n s a h hc
  unfold classWeight prepare at this
  unfold classWeight
  rwa [weight_perm _ (List.mergeSort_perm ms before), weight_perm _ (List.mergeSort_perm ms before)] at this

/-- **Risk.** Whatever the advice, if the program returns `r`, the class other than `a` has at most the share `r / ppt`
of the total weight: under the model, given the detection events, decision `a` is wrong with probability at most `r / ppt`. -/
theorem risk_sound (ms : List Mech) (n s a r : Nat) (h : Hint) (hc : riskSorted (prepare ms) n s a h = some r) :
    ppt * classWeight ms s (1 - a) ≤ r * (classWeight ms s a + classWeight ms s (1 - a)) := by
  have := riskSorted_sound _ n s a r h hc
  unfold classWeight prepare at this
  unfold classWeight
  rwa [weight_perm _ (List.mergeSort_perm ms before), weight_perm _ (List.mergeSort_perm ms before)] at this

#print axioms check_sound
#print axioms risk_sound

end QecCert.Recheck
