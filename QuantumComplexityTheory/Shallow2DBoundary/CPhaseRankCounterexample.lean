/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!

# shallow-2d: a counterexample to the literal rank formula of `P9.93`

Source: the research draft,
proposition P9.93, which states that for a diagonal two-qubit circuit the cut
matrix has rank `2 ^ rk_{F₂} Γ_E[S,S^c]`, independent of the phases.

That literal statement fails for arbitrary `CPhase` angles.  Take the
`K_{2,2}` cut: left side `{u₀,u₁}`, right side `{v₀,v₁}`, all four crossing
edges carrying `CPhase(π/2)`.  With the nonzero row and column diagonals removed
(they do not change the rank), the phase matrix on `x ∈ {0,1}^2`, `y ∈ {0,1}^2` is

`i^{(x₀+x₁)(y₀+y₁)}`,

i.e. the explicit matrix

```
!![1,  1,  1,  1;
   1,  I,  I, -1;
   1,  I,  I, -1;
   1, -1, -1,  1]
```

(rows ordered `00, 10, 01, 11`, columns the same).  Its `3 × 3` submatrix on
rows and columns `0, 1, 3` has determinant `-4`, so the rank is at least three,
while the `F₂` rank of the `K_{2,2}` adjacency matrix is one and the formula
predicts `2 ^ 1 = 2`.

The counterexample only refutes the *literal, angle-independent* rank formula.
The `CZ` case (phases `±1`) is proved by `T9.64` (`FieldPhaseInvariance`), the
rank-one criterion of `P9.107` is unaffected, and no other part of `P9.93` is
claimed false.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open Matrix

/-- **The `K_{2,2}` phase matrix at `CPhase(π/2)`.**  Rows and columns are the
four bit strings `00, 10, 01, 11`; the entry is `i^{(x₀+x₁)(y₀+y₁)}`. -/
def phaseK22 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 1, 1, 1;
     1, Complex.I, Complex.I, -1;
     1, Complex.I, Complex.I, -1;
     1, -1, -1, 1]

/-- The `3 × 3` submatrix on rows and columns `0, 1, 3`. -/
theorem submatrix_phaseK22 :
    phaseK22.submatrix ![0, 1, 3] ![0, 1, 3] =
      !![1, 1, 1; 1, Complex.I, -1; 1, -1, 1] := by
  ext i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- The `3 × 3` minor has determinant `-4`, hence is invertible. -/
theorem det_submatrix_phaseK22 :
    (phaseK22.submatrix ![0, 1, 3] ![0, 1, 3]).det ≠ 0 := by
  rw [submatrix_phaseK22, Matrix.det_fin_three]
  norm_num [Complex.ext_iff]

/-- **The phase matrix has rank at least three.** -/
theorem rank_phaseK22_ge_three : 3 ≤ phaseK22.rank := by
  have hle := Matrix.rank_submatrix_le phaseK22 (fun i : Fin 3 => ![0, 1, 3] i)
    (fun j : Fin 3 => ![0, 1, 3] j)
  have hrank : (phaseK22.submatrix ![0, 1, 3] ![0, 1, 3]).rank = 3 := by
    rw [Matrix.rank_of_det_ne_zero det_submatrix_phaseK22]
    rfl
  rw [hrank] at hle
  exact hle

/-- **P9.93's literal rank formula fails.**  The phase matrix has rank at least
three, while the formula's prediction for the `K_{2,2}` cut is `2 ^ 1 = 2`. -/
theorem p9_93_rank_formula_fails : phaseK22.rank ≠ 2 ^ 1 := by
  intro h
  have h3 := rank_phaseK22_ge_three
  omega

/-- The same failure in subtraction form, for readability. -/
theorem p9_93_rank_ne_prediction : phaseK22.rank ≠ 2 := by
  intro h
  have h3 := rank_phaseK22_ge_three
  omega

end QuantumComplexityTheory.Shallow2DBoundary
