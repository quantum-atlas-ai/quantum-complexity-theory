module

public import QuantumComplexityTheory.Foundations.Analysis.RelativeGramLogBound
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Positivity

public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open QuantumComplexityTheory.LCHSCommutatorScaling.GraphRemainder

namespace QuantumComplexityTheoryTests.LCHSJointBreakthrough

/-- The relative Gram estimate for a rotated propagator controls its actual
matrix logarithm relative to the quadratic reference with a cubic error. -/
theorem cubic_logarithmic_remainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K H₀ Q₂ : Matrix ι ι ℂ) (hH₀ : IsSelfAdjoint H₀) (hQ₂ : IsSelfAdjoint Q₂)
    (C ω : ℝ) (N : ℕ) (hC : 0 ≤ C)
    (hl : let P := H₀ + ω ^ 2 • Q₂
          let F := K * NormedSpace.exp ((2 : ℝ)⁻¹ • P)
          algebraMap ℝ (Matrix ι ι ℂ) (Real.exp (-(C * N * |ω| ^ 3))) ≤ Fᴴ * F)
    (hu : let P := H₀ + ω ^ 2 • Q₂
          let F := K * NormedSpace.exp ((2 : ℝ)⁻¹ • P)
          Fᴴ * F ≤ algebraMap ℝ (Matrix ι ι ℂ) (Real.exp (C * N * |ω| ^ 3))) :
    ‖-CFC.log (Kᴴ * K) - (H₀ + ω ^ 2 • Q₂)‖ ≤ C * N * |ω| ^ 3 := by
  have hP : IsSelfAdjoint (H₀ + ω ^ 2 • Q₂) := hH₀.add ((IsSelfAdjoint.all (ω ^ 2)).smul hQ₂)
  exact negative_log_gram_sub_norm_le hP (by positivity) hl hu

end QuantumComplexityTheoryTests.LCHSJointBreakthrough
