import QecCert.Sound

/-!
# The worked example of §4.5, checked by the Lean kernel

Rotated d = 3 surface code, X errors, code capacity. Detectors A, B, C, D are rows 0, 1, 2, 3 and
the observable is row 4. Mechanism `j` is an error on qubit `j + 1`. Unit weights are stored as 2,
so every number below is twice the one in the text. `decide +kernel` runs the checker inside the
kernel, without the compiler.
-/

namespace QecCert.Example
open Matrix

def d3 : SDem where
  m := 4
  k := 1
  cols := #[⟨[0, 4], 2⟩, ⟨[0, 4], 2⟩, ⟨[2, 4], 2⟩, ⟨[0, 3], 2⟩, ⟨[0, 1], 2⟩, ⟨[1, 2], 2⟩,
    ⟨[3], 2⟩, ⟨[1], 2⟩, ⟨[1], 2⟩]

/-- (a) Distance as the empty shot. -/
def certA : Cert := { opp := some [{ items := [{ y := 2, own := [4] }, { y := 2, own := [4, 0, 2] },
    { y := 2, own := [4, 0, 1, 2, 3] }] }] }

/-- The same sets, which are nested, stored as a tree. -/
def certA' : Cert := { opp := some [{ items := [{ y := 2, own := [4] }, { arity := 1, y := 2, own := [0, 2] },
    { arity := 1, y := 2, own := [1, 3] }] }] }

theorem verdictA' : verdict d3 [] [] certA' = .radiusOnly 6 := by decide +kernel

/-- The same sets as a chain. -/
def certA'' : Cert := { opp := some [{ chain := [⟨2, [4]⟩, ⟨2, [0, 2]⟩, ⟨2, [1, 3]⟩] }] }

theorem verdictA'' : verdict d3 [] [] certA'' = .radiusOnly 6 := by decide +kernel

theorem verdictA : verdict d3 [] [] certA = .radiusOnly 6 := by decide +kernel

/-- Every undetected logical fault has (doubled) weight at least 6, that is, three errors. -/
theorem distance_three {f : Fin d3.cols.size → ZMod 2} (hf : d3.toDEM.H *ᵥ f = 0)
    (hL : d3.toDEM.L *ᵥ f ≠ 0) : 6 ≤ weight d3.toDEM.w f := distance_sound verdictA hf hL

/-- (b) An error on qubit 5; the decoder answers `{5}`, observable not flipped. -/
def certB : Cert :=
  { opp := some [{ items := [{ y := 2, own := [4] }, { y := 2, own := [1] }] }], witness := some [4],
    synd := some { items := [{ y := 2, own := [0] }] } }

theorem verdictB : verdict d3 [0, 1] [] certB = .correct 4 2 1 true := by decide +kernel

/-- (c) Syndrome `{A}`, and a faulty decoder that reports "not flipped". -/
def certC : Cert :=
  { counter := some [0], same := some { items := [{ y := 2, own := [0, 4] },
      { y := 2, own := [0, 1, 2, 3, 4] }] } }

theorem verdictC : verdict d3 [0] [] certC = .wrong 2 4 1 := by decide +kernel

/-- A capacity violation by one unit is rejected. -/
theorem overfull : verdict d3 [] [] { opp := some [{ items := [{ y := 3, own := [4] }] }] } = .rejected := by decide +kernel

/-- An even-parity item is rejected. -/
theorem evenParity : verdict d3 [] [] { opp := some [{ items := [{ y := 2, own := [0] }] }] } = .rejected := by decide +kernel

end QecCert.Example
