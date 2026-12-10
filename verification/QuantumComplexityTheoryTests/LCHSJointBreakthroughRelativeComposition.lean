module

public import QuantumComplexityTheory.Foundations.Analysis.RelativeProductError
public import Qatlib.Concepts.BlockEncoding.Postselection
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Tactic.Linarith

public section

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.Postselection
open QuantumComplexityTheory.LCHSCommutatorScaling.GraphRemainderRelativeComposition
open scoped Matrix.Norms.L2Operator

namespace QuantumComplexityTheoryTests.LCHSJointBreakthrough

/-- The opposite-time matrix exponential cancels on the left. -/
private theorem exp_neg_mul_exp_matrix {I : Type*} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]

/-- The heat-weighted factor estimates control survival and normalized output
for the actual dissipative exponential. The comparison is proportional to
the norm of the exact output on the supplied input. -/
theorem actual_heat_weighted_compiler_output {I : Type*} [Fintype I] [DecidableEq I]
    (L V A G F' S' D' : Matrix I I ℂ) (T ω : ℝ) (ψ : QState I) :
    let X := (-T) • (L + ω • (Complex.I • V))
    let K := NormedSpace.exp X
    let H := NormedSpace.exp (-(T • L))
    let Hi := NormedSpace.exp (T • L)
    let S := NormedSpace.exp (-A)
    let Si := NormedSpace.exp A
    let D := NormedSpace.exp (-G)
    let Di := NormedSpace.exp G
    let F := K * Di * Si
    let Fi := S * D * NormedSpace.exp (-X)
    let δ := ‖F' - F‖ * ‖Fi‖ +
      ‖F'‖ * ((‖(S' - S) * Hi‖ + ‖S' * Hi‖ * ‖H * (D' * Di - 1) * Hi‖) *
        ‖H * Si‖) * ‖Fi‖
    let x := stateVector (K *ᵥ ψ)
    let y := stateVector ((F' * S' * D') *ᵥ ψ)
    δ < 1 → x ≠ 0 →
      (1 - δ) * ‖x‖ ≤ ‖y‖ ∧
        ‖NormedSpace.normalize y - NormedSpace.normalize x‖ ≤ 2 * δ := by
  intro X K H Hi S Si D Di F Fi δ x y hδ hx
  have hS : S * Si = 1 := exp_neg_mul_exp_matrix A
  have hD : D * Di = 1 := exp_neg_mul_exp_matrix G
  have hSi : Si * S = 1 := by simpa [S, Si] using exp_neg_mul_exp_matrix (-A)
  have hDi : Di * D = 1 := by simpa [D, Di] using exp_neg_mul_exp_matrix (-G)
  have hHeat : Hi * H = 1 := by simpa [H, Hi] using exp_neg_mul_exp_matrix (-(T • L))
  have hprod : F * S * D = K := by
    change (K * Di * Si) * S * D = K
    rw [mul_assoc (K * Di) Si S, hSi, mul_one, mul_assoc K Di D, hDi, mul_one]
  have hKi : (Di * (Si * Fi)) * K = 1 := by
    have hX : NormedSpace.exp (-X) * K = 1 := exp_neg_mul_exp_matrix X
    have hcancel : Si * (S * D) = D := by rw [← mul_assoc, hSi, one_mul]
    change (Di * (Si * (S * D * NormedSpace.exp (-X)))) * K = 1
    simp only [mul_assoc, hX, mul_one, hcancel, hDi]
  let E := (F' * S' * D' - K) * (Di * (Si * Fi))
  have hE : ‖E‖ ≤ δ := by
    have hcomp := norm_leftRelative_mul_three_le F S D Fi Si Di H Hi F' S' D' hS hD hHeat
    rw [hprod] at hcomp
    simpa only [E, δ, mul_assoc] using hcomp
  have heq : E * K = F' * S' * D' - K := by
    change (F' * S' * D' - K) * (Di * (Si * Fi)) * K = _
    rw [mul_assoc (F' * S' * D' - K), hKi, mul_one]
  have hvec : y - x = stateVector (E *ᵥ (K *ᵥ ψ)) := by
    have h : (F' * S' * D') *ᵥ ψ - K *ᵥ ψ = E *ᵥ (K *ᵥ ψ) := by
      simp only [Matrix.mulVec_mulVec, heq, Matrix.sub_mulVec]
    simpa only [x, y, stateVector, WithLp.toLp_sub] using congrArg (WithLp.toLp 2) h
  have hclose : ‖y - x‖ ≤ δ * ‖x‖ := by
    rw [hvec]
    exact (stateVector_mulVec_norm_le _ _).trans
      (mul_le_mul_of_nonneg_right hE (norm_nonneg x))
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  constructor
  · have ht := (norm_sub_norm_le x y).trans (by simpa only [norm_sub_rev] using hclose)
    linarith [sub_mul (1 : ℝ) δ ‖x‖]
  · have hn := (normalize_error_of_gap hclose (mul_lt_of_lt_one_left hp hδ)).2
    simpa only [← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] using hn

end QuantumComplexityTheoryTests.LCHSJointBreakthrough
