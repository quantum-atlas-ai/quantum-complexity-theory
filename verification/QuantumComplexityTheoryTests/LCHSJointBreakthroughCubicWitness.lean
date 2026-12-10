module

public import QuantumComplexityTheory.Foundations.Analysis.CubicRemainderNorm
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.Complex.Norm

public section

set_option autoImplicit false

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open QuantumComplexityTheory.LCHSCommutatorScaling.GraphRemainder

namespace QuantumComplexityTheoryTests.LCHSJointBreakthrough

variable {I J : Type*} [Fintype I] [DecidableEq I]

/-- The real part of a unit-vector witness is bounded by the Euclidean
matrix operator norm. -/
private theorem cubic_witness_re_le_norm (Q : Matrix I I ℂ)
    (x : EuclideanSpace ℂ I) (hx : ‖x‖ = 1) :
    (inner ℂ x ((Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) Q) x)).re ≤ ‖Q‖ := by
  let A := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) Q
  change (inner ℂ x (A x)).re ≤ ‖Q‖
  calc
    _ ≤ ‖inner ℂ x (A x)‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)
    _ = ‖Q‖ := by
      change ‖x‖ * (‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) Q‖ * ‖x‖) = ‖Q‖
      rw [hx, Matrix.l2_opNorm_toEuclideanCLM, mul_one, one_mul]

/-- The oriented expectation of the cubic matrix jet under a probability
ensemble of unit vectors bounds the actual log-Gram remainder from below,
up to the error of the cubic approximation. -/
theorem actual_cubic_gram_ensemble_lower
    (K P₂ Q : Matrix I I ℂ) (ω err : ℝ) (s : Finset J) (p : J → ℝ)
    (x : J → EuclideanSpace ℂ I)
    (hp : ∀ j ∈ s, 0 ≤ p j) (hp_sum : (∑ j ∈ s, p j) = 1)
    (hx : ∀ j ∈ s, ‖x j‖ = 1)
    (hjet : ‖(-CFC.log (Kᴴ * K) - P₂) - ((ω ^ 3 : ℝ) : ℂ) • Q‖ ≤ err) :
    let mass := ∑ j ∈ s, p j *
      (inner ℂ (x j) ((Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) Q) (x j))).re
    mass * |ω| ^ 3 - err ≤ ‖-CFC.log (Kᴴ * K) - P₂‖ := by
  let mass := ∑ j ∈ s, p j *
    (inner ℂ (x j) ((Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) Q) (x j))).re
  have hmass : mass ≤ ‖Q‖ := by
    calc
      mass ≤ ∑ j ∈ s, p j * ‖Q‖ := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact mul_le_mul_of_nonneg_left (cubic_witness_re_le_norm Q (x j) (hx j hj)) (hp j hj)
      _ = ‖Q‖ := by rw [← Finset.sum_mul, hp_sum, one_mul]
  exact cubic_norm_lower_of_jet (-CFC.log (Kᴴ * K) - P₂) Q ω mass err hmass hjet

/-- A normalized packing state whose real expectation equals the sum of the
absolute imaginary cubic witness entries transfers that signed witness
mass to the actual log-Gram remainder. -/
theorem actual_cubic_gram_packed_witness_lower
    (K P₂ Q : Matrix I I ℂ) (ω err : ℝ) (s : Finset J)
    (base target : J → I) (x : EuclideanSpace ℂ I) (hx : ‖x‖ = 1)
    (hpack : (inner ℂ x ((Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) Q) x)).re =
      ∑ j ∈ s, |(Q (target j) (base j)).im|)
    (hjet : ‖(-CFC.log (Kᴴ * K) - P₂) - ((ω ^ 3 : ℝ) : ℂ) • Q‖ ≤ err) :
    (∑ j ∈ s, |(Q (target j) (base j)).im|) * |ω| ^ 3 - err ≤
      ‖-CFC.log (Kᴴ * K) - P₂‖ := by
  have hmass : (∑ j ∈ s, |(Q (target j) (base j)).im|) ≤ ‖Q‖ := by
    rw [← hpack]
    exact cubic_witness_re_le_norm Q x hx
  exact cubic_norm_lower_of_jet (-CFC.log (Kᴴ * K) - P₂) Q ω _ err hmass hjet

end QuantumComplexityTheoryTests.LCHSJointBreakthrough
