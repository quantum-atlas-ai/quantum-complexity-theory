module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

import Mathlib.Tactic.Abel

public section

/-!

# Local positivity from a gap and a pair-flip cross term
-/

set_option autoImplicit false

namespace QuantumComplexityTheory.LCHSCommutatorScaling.GraphRemainderLocalPairShift

/-- A cross term with left support in a gapped projection needs only a
quadratic scalar correction. Completing the square gives a nonnegative
operator after adding the correction. -/
theorem nonneg_gap_add_cross_of_projection {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A]
    (P W : A) (r : ℝ) (hr : 0 < r)
    (hPstar : star P = P) (hP : P * P = P) (hW : P * W = W) :
    0 ≤ r ^ 2 • P + W + star W + algebraMap ℝ A ((‖W‖ / r) ^ 2) := by
  let Z : A := r • P
  let Y : A := r⁻¹ • W
  have hZstar : star Z = Z := by simp only [Z, star_smul, star_trivial, hPstar]
  have hZZ : star Z * Z = r ^ 2 • P := by
    rw [hZstar]
    dsimp only [Z]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hP, pow_two]
  have hZY : star Z * Y = W := by
    rw [hZstar]
    dsimp only [Z, Y]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hW, mul_inv_cancel₀ hr.ne', one_smul]
  have hYZ : star Y * Z = star W := by
    simpa only [star_mul, star_star] using congrArg star hZY
  have hsquare : star (Z + Y) * (Z + Y) =
      r ^ 2 • P + W + star W + star Y * Y := by
    simp only [star_add, add_mul, mul_add, hZZ, hZY, hYZ]
    abel
  have hnorm : ‖Y‖ = ‖W‖ / r := by
    dsimp only [Y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_eq_mul_inv, mul_comm]
  have hle : star Y * Y ≤ algebraMap ℝ A ((‖W‖ / r) ^ 2) := by
    rw [← hnorm]
    exact CStarAlgebra.star_mul_le_algebraMap_norm_sq Y
  calc
    0 ≤ star (Z + Y) * (Z + Y) := star_mul_self_nonneg _
    _ = r ^ 2 • P + W + star W + star Y * Y := hsquare
    _ ≤ _ := add_le_add le_rfl hle

end QuantumComplexityTheory.LCHSCommutatorScaling.GraphRemainderLocalPairShift
