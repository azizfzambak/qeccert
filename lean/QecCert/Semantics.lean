import QecCert.Spec
import QecCert.Exec

/-!
# Meaning of the executable data

Together with `Spec`, this is the part of the soundness statement that a human has to read.
-/

namespace QecCert

/-- Multiplicity of `r` in a list of indices, modulo 2. -/
def cnt (l : List ℕ) (r : ℕ) : ZMod 2 := (l.count r : ZMod 2)

/-- The matrix-level model denoted by a sparse one. -/
def SDem.toDEM (D : SDem) : DEM D.m D.cols.size D.k where
  H := fun i j => cnt (D.col j).rows i
  L := fun i j => cnt (D.col j).rows (D.m + i)
  w := fun j => (D.col j).w

/-- The 0/1 vector denoted by a list of indices. -/
def vec (n : ℕ) (l : List ℕ) : Fin n → ZMod 2 := fun i => cnt l i

end QecCert
