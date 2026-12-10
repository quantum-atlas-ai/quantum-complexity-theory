module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-!

# Relative Gram comparison for the graph logarithmic remainder
-/

open scoped ComplexOrder

namespace QuantumComplexityTheory.LCHSCommutatorScaling.GraphRemainder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A multiplicative order comparison bounds the difference of the two operator
logarithms by the additive logarithmic scale. -/
theorem log_sub_log_norm_le_of_smul_le {G G₀ : A} {a : ℝ} (ha : 0 ≤ a)
    (hG₀ : IsStrictlyPositive G₀)
    (hl : Real.exp (-a) • G₀ ≤ G) (hu : G ≤ Real.exp a • G₀) :
    ‖CFC.log G - CFC.log G₀‖ ≤ a := by
  have hscalar : 0 ≤ algebraMap ℝ A (Real.exp (-a)) := by
    have heq : Real.exp (-(a / 2)) * Real.exp (-(a / 2)) = Real.exp (-a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← heq, map_mul]
    exact (IsSelfAdjoint.algebraMap A (.all (Real.exp (-(a / 2))))).mul_self_nonneg
  have hunit : IsUnit (Real.exp (-a)) := isUnit_iff_ne_zero.mpr (Real.exp_ne_zero _)
  have hscaled : IsStrictlyPositive (Real.exp (-a) • G₀) := by
    rw [Algebra.smul_def]
    exact ⟨Commute.mul_nonneg hscalar hG₀.nonneg (Algebra.commute_algebraMap_left _ _),
      (hunit.map (algebraMap ℝ A)).mul hG₀.isUnit⟩
  have hlow : algebraMap ℝ A (-a) ≤ CFC.log G - CFC.log G₀ := by
    apply le_sub_iff_add_le.mpr
    simpa only [CFC.log_smul' G₀ (Real.exp_pos (-a)) hG₀, Real.log_exp] using
      CFC.log_le_log hl hscaled
  have hupp : CFC.log G - CFC.log G₀ ≤ algebraMap ℝ A a := by
    apply sub_le_iff_le_add.mpr
    simpa only [CFC.log_smul' G₀ (Real.exp_pos a) hG₀, Real.log_exp] using
      CFC.log_le_log hu (hscaled.of_le hl)
  obtain (hsub | _) := subsingleton_or_nontrivial A
  · simpa [Subsingleton.elim (CFC.log G) (CFC.log G₀)] using ha
  let D := CFC.log G - CFC.log G₀
  have hD : IsSelfAdjoint D := (IsSelfAdjoint.log (a := G)).sub (IsSelfAdjoint.log (a := G₀))
  change ‖D‖ ≤ a
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum D hD with h | h
  · exact (le_algebraMap_iff_spectrum_le hD).mp hupp _ h
  · have hneg := (algebraMap_le_iff_le_spectrum hD).mp hlow _ h
    linarith

/-- A relative Gram bound transfers through the reference factor and controls
the distance between the resulting operator logarithms. -/
theorem log_gram_sub_norm_le {F W : A} {a : ℝ} (ha : 0 ≤ a) (hW : IsUnit W)
    (hl : algebraMap ℝ A (Real.exp (-a)) ≤ star F * F)
    (hu : star F * F ≤ algebraMap ℝ A (Real.exp a)) :
    ‖CFC.log (star (F * W) * (F * W)) - CFC.log (star W * W)‖ ≤ a := by
  have hs (b : ℝ) : star W * algebraMap ℝ A b * W = b • (star W * W) := by
    rw [← Algebra.commutes b (star W), mul_assoc, ← Algebra.smul_def]
  apply log_sub_log_norm_le_of_smul_le ha
    (G := star (F * W) * (F * W)) (G₀ := star W * W)
    ⟨star_mul_self_nonneg W, hW.star.mul hW⟩
  · have h := star_left_conjugate_le_conjugate hl W
    rw [hs] at h
    simpa only [star_mul, mul_assoc] using h
  · have h := star_left_conjugate_le_conjugate hu W
    rw [hs] at h
    simpa only [star_mul, mul_assoc] using h

/-- A multiplicative bound on the Gram matrix of the relative propagator
controls the error of a self-adjoint logarithmic reference. -/
theorem negative_log_gram_sub_norm_le {K P : A} (hP : IsSelfAdjoint P) {a : ℝ}
    (ha : 0 ≤ a)
    (hl : algebraMap ℝ A (Real.exp (-a)) ≤
      star (K * NormedSpace.exp ((2 : ℝ)⁻¹ • P)) * (K * NormedSpace.exp ((2 : ℝ)⁻¹ • P)))
    (hu : star (K * NormedSpace.exp ((2 : ℝ)⁻¹ • P)) * (K * NormedSpace.exp ((2 : ℝ)⁻¹ • P)) ≤
      algebraMap ℝ A (Real.exp a)) :
    ‖-CFC.log (star K * K) - P‖ ≤ a := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let X : A := (2 : ℝ)⁻¹ • P
  let W : A := NormedSpace.exp (-X)
  have hX : IsSelfAdjoint X := (IsSelfAdjoint.all ((2 : ℝ)⁻¹)).smul hP
  have hW : IsSelfAdjoint W := by
    show star (NormedSpace.exp (-X)) = NormedSpace.exp (-X)
    rw [NormedSpace.star_exp, hX.neg.star_eq]
  have hsum : -X + -X = -P := by
    have hhalf : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by norm_num
    dsimp only [X]
    rw [← neg_add, ← add_smul, hhalf, one_smul]
  have hprod : star W * W = NormedSpace.exp (-P) := by
    rw [hW.star_eq]
    change NormedSpace.exp (-X) * NormedSpace.exp (-X) = _
    rw [← NormedSpace.exp_add_of_commute (Commute.refl (-X)), hsum]
  have hcancel : (K * NormedSpace.exp X) * W = K := by
    change (K * NormedSpace.exp X) * NormedSpace.exp (-X) = K
    rw [mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right,
      add_neg_cancel, NormedSpace.exp_zero, mul_one]
  have hb := log_gram_sub_norm_le (F := K * NormedSpace.exp X) (W := W) ha
    (NormedSpace.isUnit_exp (-X)) hl hu
  rw [hcancel, hprod, CFC.log_exp _ hP.neg] at hb
  rw [show -CFC.log (star K * K) - P = -(CFC.log (star K * K) - -P) by
    rw [sub_neg_eq_add, neg_add, sub_eq_add_neg], norm_neg]
  exact hb

end QuantumComplexityTheory.LCHSCommutatorScaling.GraphRemainder
