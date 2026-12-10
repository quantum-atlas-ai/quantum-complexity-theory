module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Basic.Real.Star

import Mathlib.Tactic.Abel

/-!

# Covariance lost by conditioning an orthogonal product
-/

namespace QuantumComplexityTheory.NsdeWiener

open scoped BigOperators

/-- The covariance of a finite set of orthogonal branches equals the
Gram deficit of its conditional mean. The weights sum to one. -/
public theorem orthogonal_branch_covariance {R I : Type*} [Ring R] [StarRing R]
    [Algebra ℝ R] [StarModule ℝ R] [Fintype I]
    (U : I → R) (weight : I → ℝ)
    (hTotal : ∑ i, weight i = 1) (hOrth : ∀ i, star (U i) * U i = 1) :
    let M := ∑ i, weight i • U i
    (∑ i, weight i • (star (U i - M) * (U i - M))) = 1 - star M * M := by
  let M := ∑ i, weight i • U i
  change (∑ i, weight i • (star (U i - M) * (U i - M))) = 1 - star M * M
  have hStar : (∑ i, weight i • star (U i)) = star M := by
    simp only [M, star_sum, star_smul, star_trivial]
  have hConst (A : R) : (∑ i, weight i • A) = A := by
    rw [← Finset.sum_smul, hTotal, one_smul]
  have hRight : (∑ i, weight i • (star (U i) * M)) = star M * M := by
    calc
      _ = (∑ i, weight i • star (U i)) * M := by
        simp only [Finset.sum_mul, smul_mul_assoc]
      _ = _ := by rw [hStar]
  have hLeft : (∑ i, weight i • (star M * U i)) = star M * M := by
    change (∑ i, weight i • (star M * U i)) = star M * (∑ i, weight i • U i)
    simp only [Finset.mul_sum, mul_smul_comm]
  calc
    _ = ∑ i, (weight i • (1 : R) - weight i • (star (U i) * M) -
          weight i • (star M * U i) + weight i • (star M * M)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [star_sub, sub_mul, mul_sub, hOrth, smul_sub]
      abel
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hConst, hRight, hLeft]
      abel

/-- The lost covariance in an orthogonal product adds across cells when
transported by the preceding conditional mean products. -/
public theorem orthogonal_product_covariance {R I : Type*} [Ring R] [StarRing R]
    [Algebra ℝ R] [StarModule ℝ R] [Fintype I]
    (U : ℕ → I → R) (weight : ℕ → I → ℝ) (X : ℕ → R)
    (hTotal : ∀ j, ∑ i, weight j i = 1)
    (hOrth : ∀ j i, star (U j i) * U j i = 1)
    (hInitial : X 0 = 1)
    (hStep : ∀ j, X (j + 1) = (∑ i, weight j i • U j i) * X j)
    (m : ℕ) :
    let M (j : ℕ) := ∑ i, weight j i • U j i
    (∑ j ∈ Finset.range m, star (X j) *
      (∑ i, weight j i • (star (U j i - M j) * (U j i - M j))) * X j) =
        1 - star (X m) * X m := by
  let M (j : ℕ) := ∑ i, weight j i • U j i
  change (∑ j ∈ Finset.range m, star (X j) *
      (∑ i, weight j i • (star (U j i - M j) * (U j i - M j))) * X j) = _
  have hLocal (j : ℕ) :
      star (X j) * (∑ i, weight j i • (star (U j i - M j) * (U j i - M j))) * X j =
        star (X j) * X j - star (X (j + 1)) * X (j + 1) := by
    have hCov : (∑ i, weight j i • (star (U j i - M j) * (U j i - M j))) =
        1 - star (M j) * M j :=
      orthogonal_branch_covariance (U j) (weight j) (hTotal j) (hOrth j)
    have hNext : X (j + 1) = M j * X j := hStep j
    calc
      _ = star (X j) * (1 - star (M j) * M j) * X j := by rw [hCov]
      _ = star (X j) * X j - (star (X j) * (star (M j) * M j)) * X j := by
        rw [mul_sub, sub_mul, mul_one]
      _ = _ := by
        rw [hNext, star_mul]
        simp only [mul_assoc]
  induction m with
  | zero => simp [hInitial]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, hLocal]
      abel

end QuantumComplexityTheory.NsdeWiener
