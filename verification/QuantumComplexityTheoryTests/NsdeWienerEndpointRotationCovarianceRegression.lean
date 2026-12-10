module

public import QuantumComplexityTheory.Foundations.Analysis.OrthogonalBranchCovariance

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Exact covariance loss for two cells with opposite physical area rotations
-/

public section

namespace QuantumComplexityTheoryTests.NsdeWienerEndpointRotationCovarianceRegression

open QuantumComplexityTheory.NsdeWiener
open scoped BigOperators Matrix

/-- Two opposite rotations in the plane of the hidden area commutator. -/
@[expose]
noncomputable def areaRotation (i : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  if i = 0 then
    !![3 / 5, 0, -4 / 5; 0, 1, 0; 4 / 5, 0, 3 / 5]
  else
    !![3 / 5, 0, 4 / 5; 0, 1, 0; -4 / 5, 0, 3 / 5]

/-- The conditional mean when the two hidden area signs are equiprobable. -/
@[expose]
noncomputable def meanRotation : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3 / 5, 0, 0; 0, 1, 0; 0, 0, 3 / 5]

private theorem areaRotation_orthogonal (i : Fin 2) :
    star (areaRotation i) * areaRotation i = 1 := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [areaRotation, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply]

private theorem areaRotation_mean :
    (∑ i : Fin 2, (1 / 2 : ℝ) • areaRotation i) = meanRotation := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [areaRotation, meanRotation, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply]

/-- Two independent hidden area signs in the physical first and third
coordinate plane lose a total conditional covariance of 544/625
in the first input coordinate. Each term uses the propagated mean
from all preceding cells. -/
theorem two_cells_area_covariance :
    (∑ j ∈ Finset.range 2, star (meanRotation ^ j) *
      (∑ i : Fin 2, (1 / 2 : ℝ) •
        (star (areaRotation i - meanRotation) * (areaRotation i - meanRotation))) *
      (meanRotation ^ j)) 0 0 = 544 / 625 := by
  have hTotal (_j : ℕ) : (∑ _i : Fin 2, (1 / 2 : ℝ)) = 1 := by
    norm_num [Fin.sum_univ_two]
  have hStep (j : ℕ) :
      meanRotation ^ (j + 1) =
        (∑ i : Fin 2, (1 / 2 : ℝ) • areaRotation i) * meanRotation ^ j := by
    rw [areaRotation_mean, pow_succ']
  have h := orthogonal_product_covariance
    (fun _ => areaRotation) (fun _ _ => (1 / 2 : ℝ)) (fun j => meanRotation ^ j)
    hTotal (fun _ => areaRotation_orthogonal) (pow_zero meanRotation) hStep 2
  have hCov :
      (∑ j ∈ Finset.range 2, star (meanRotation ^ j) *
        (∑ i : Fin 2, (1 / 2 : ℝ) •
          (star (areaRotation i - meanRotation) * (areaRotation i - meanRotation))) *
        (meanRotation ^ j)) = 1 - star (meanRotation ^ 2) * meanRotation ^ 2 := by
    simpa only [areaRotation_mean] using h
  rw [hCov]
  norm_num [meanRotation, pow_two, Matrix.star_apply, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_three]

end QuantumComplexityTheoryTests.NsdeWienerEndpointRotationCovarianceRegression
