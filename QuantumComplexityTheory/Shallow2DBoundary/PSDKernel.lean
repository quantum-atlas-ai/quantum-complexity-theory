import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.PSDPartialTrace

set_option autoImplicit false

/-!

# shallow-2d formalization: a vanishing partial trace forces tensor slices into the kernel

This module proves the next step after `PSDPartialTrace.lean` towards the support
inequality behind the rank-product statement tracked as `P9.143`: for a positive
semidefinite two-factor matrix `ρ`, if the partial trace over the second factor
kills `v`, then every tensor vector `v ⊗ w` lies in the kernel of `ρ`.

It is confined to finite complex matrices and reuses `partialTraceRight`,
`kronVec`, `basisVec` and `dotProduct_partialTraceRight` from the earlier modules.
There is no `ρ` (density operator), no bond cut `t_×`, no subspace inclusion
`ker (partialTraceRight ρ) ⊆ …`, no rank inequality, and no claim that `P9.143`
is complete.

* `posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero`: for a positive semidefinite
  matrix, a vanishing quadratic form `star z ⬝ᵥ (ρ *ᵥ z) = 0` forces `ρ *ᵥ z = 0`.
  This is Mathlib's `Matrix.PosSemidef.dotProduct_mulVec_zero_iff`.
* `kronVec_eq_sum_smul_basisVec`: the tensor vector `v ⊗ w` is the finite linear
  combination `∑ k, w k • (v ⊗ e_k)` of the basis slices.
* `partialTraceRight_mulVec_eq_zero_imp_kronVec`: if `partialTraceRight ρ *ᵥ v = 0`
  and `ρ` is positive semidefinite, then `ρ *ᵥ (v ⊗ w) = 0` for every `w`.

The proof route is the one sketched in the task: the partial-trace quadratic form
is a sum of nonnegative quadratic forms on the basis slices `v ⊗ e_k`, hence every
summand vanishes, hence every basis slice is killed by `ρ`; an arbitrary `v ⊗ w`
is a linear combination of those basis slices.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators Matrix ComplexOrder
open Classical

/-- **A vanishing quadratic form of a positive semidefinite matrix forces a zero
matrix-vector product.** This is the direction `→` of
`Matrix.PosSemidef.dotProduct_mulVec_zero_iff`. -/
theorem posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero
    {ι : Type*} [Fintype ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    {z : ι → ℂ} (h : (star z) ⬝ᵥ (ρ *ᵥ z) = 0) : ρ *ᵥ z = 0 :=
  (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hρ).mp h

/-- **A tensor vector is a linear combination of basis slices.** For fixed `v`, the
vector `v ⊗ w` is `∑ k, w k • (v ⊗ e_k)`. -/
theorem kronVec_eq_sum_smul_basisVec {ι κ : Type*} [Fintype κ]
    (v : ι → ℂ) (w : κ → ℂ) :
    kronVec v w = ∑ k, (w k) • kronVec v (basisVec k) := by
  funext z
  simp only [kronVec, basisVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ c, w c * (v z.1 * if z.2 = c then (1 : ℂ) else 0))
      = v z.1 * ∑ c, w c * (if z.2 = c then (1 : ℂ) else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hsum]
  congr 1
  rw [show (∑ c, w c * (if z.2 = c then (1 : ℂ) else 0))
        = ∑ c, (if z.2 = c then w c else 0) from
      Finset.sum_congr rfl fun c _ => by by_cases h : z.2 = c <;> simp [h],
    Finset.sum_ite_eq]
  simp

/-- **A vanishing partial trace puts every tensor slice in the kernel.**

If `ρ` is positive semidefinite and `partialTraceRight ρ *ᵥ v = 0`, then for every
`w` the tensor vector `v ⊗ w` is annihilated by `ρ`. -/
theorem partialTraceRight_mulVec_eq_zero_imp_kronVec
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef)
    {v : ι → ℂ} (hv : partialTraceRight ρ *ᵥ v = 0) (w : κ → ℂ) :
    ρ *ᵥ (kronVec v w) = 0 := by
  -- The quadratic form of the partial trace on `v` vanishes.
  have hquad : (star v) ⬝ᵥ (partialTraceRight ρ *ᵥ v) = 0 := by simp [hv]
  -- By `dotProduct_partialTraceRight` it is the sum of the quadratic forms on `v ⊗ e_k`.
  have hsum : ∑ k : κ,
      (star (kronVec v (basisVec k))) ⬝ᵥ (ρ *ᵥ kronVec v (basisVec k)) = 0 := by
    rw [← dotProduct_partialTraceRight]
    exact hquad
  -- Each summand is nonnegative, and the sum is zero, so every summand vanishes.
  have hterm (k : κ) :
      (star (kronVec v (basisVec k))) ⬝ᵥ (ρ *ᵥ kronVec v (basisVec k)) = 0 := by
    have hnonneg := hρ.dotProduct_mulVec_nonneg (kronVec v (basisVec k))
    have hle : (star (kronVec v (basisVec k))) ⬝ᵥ (ρ *ᵥ kronVec v (basisVec k)) ≤ 0 := by
      rw [← hsum]
      exact Finset.single_le_sum
        (f := fun k : κ =>
          (star (kronVec v (basisVec k))) ⬝ᵥ (ρ *ᵥ kronVec v (basisVec k)))
        (fun i _ => hρ.dotProduct_mulVec_nonneg (kronVec v (basisVec i))) (Finset.mem_univ k)
    exact le_antisymm hle hnonneg
  -- Hence every basis slice is killed by `ρ`, by the zero-quadratic-form criterion.
  have hbasis (k : κ) : ρ *ᵥ (kronVec v (basisVec k)) = 0 :=
    posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hρ (hterm k)
  -- An arbitrary tensor vector is a linear combination of the basis slices.
  rw [kronVec_eq_sum_smul_basisVec v w, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.mulVec_smul, hbasis k, smul_zero]

end QuantumComplexityTheory.Shallow2DBoundary
