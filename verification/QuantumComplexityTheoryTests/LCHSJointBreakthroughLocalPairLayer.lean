module

public import QuantumComplexityTheory.Foundations.Analysis.ProjectionQuadraticShift
public import Qatlib.Concepts.LchsSimulation.LchsRep.ImaginaryTimeProduct

import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Qatlib.Concepts.LchsSimulation.LchsRep
open QuantumComplexityTheory.LCHSCommutatorScaling.GraphRemainderLocalPairShift

namespace QuantumComplexityTheoryTests.LCHSJointBreakthrough

/-- Allocating the positive gap of the defect projection gives an actual
local loss exponential with norm at most one after a fourth-order
correction. The two pair-flip directions comprise the supplied cross term. -/
theorem actual_fourth_order_shifted_pair_contraction {I : Type}
    [Fintype I] [DecidableEq I]
    (P B : Matrix I I ℂ) (r ω t : ℝ) (hr : 0 < r) (ht : 0 ≤ t)
    (hPherm : P.IsHermitian) (hP : P * P = P)
    (hcross : P * B + (P * B)ᴴ = B) :
    let shift := ω ^ 4 * (‖P * B‖ / r) ^ 2
    let A := r ^ 2 • P + ω ^ 2 • B + algebraMap ℝ (Matrix I I ℂ) shift
    A.PosSemidef ∧ ‖NormedSpace.exp (-t • A)‖ ≤ 1 := by
  intro shift A
  let W := ω ^ 2 • (P * B)
  have hW : P * W = W := by
    dsimp only [W]
    rw [mul_smul_comm, ← mul_assoc P P B, hP]
  have hsum : W + star W = ω ^ 2 • B := by
    simp only [W, star_smul, star_trivial, Matrix.star_eq_conjTranspose, ← smul_add, hcross]
  have hnorm : (‖W‖ / r) ^ 2 = shift := by
    dsimp only [W, shift]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ω)]
    ring
  have hpos : 0 ≤ A := by
    have h := nonneg_gap_add_cross_of_projection P W r hr
      (by simpa only [Matrix.star_eq_conjTranspose] using hPherm.eq) hP hW
    rw [add_assoc (r ^ 2 • P) W (star W), hsum, hnorm] at h
    exact h
  exact ⟨Matrix.nonneg_iff_posSemidef.mp hpos,
    imaginary_exp_psd_contraction A (Matrix.nonneg_iff_posSemidef.mp hpos) t ht⟩

end QuantumComplexityTheoryTests.LCHSJointBreakthrough
