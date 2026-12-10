import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.KronPartialTrace

set_option autoImplicit false

/-!

# shallow-2d formalization: the partial trace of a positive semidefinite matrix

This module proves the first step towards the support inequality behind the
rank-product statement tracked as `P9.143`: **the partial trace over the second
factor of a positive semidefinite matrix is again positive semidefinite**, and
the quadratic form of the partial trace is a sum of quadratic forms of `ρ` on
tensor vectors.

It is confined to finite complex matrices and reuses `partialTraceRight` from
`KronPartialTrace.lean`. There is no `ρ` (density operator), no bond cut `t_×`,
no rank or kernel statement, and no claim about `P9.143` beyond this step.

* `kronVec`: the tensor vector `z ↦ v z.1 * w z.2` on `ι × κ`.
* `basisVec`: the standard basis vector of the second factor, `j ↦ if j = k then 1 else 0`.
* `kronSlice`: the `k`-th `ι × ι` diagonal slice `(i, j) ↦ ρ (i, k) (j, k)`.
* `partialTraceRight_eq_sum_kronSlice`: `partialTraceRight ρ = ∑ k, kronSlice ρ k`.
* `dotProduct_kron_basis`: the quadratic form of `ρ` on `v ⊗ e_k` is the quadratic
  form of the `k`-th slice, `∑ i, ∑ j, star (v i) * (ρ (i, k) (j, k) * v j)`.
* `dotProduct_partialTraceRight`: the quadratic form of `partialTraceRight ρ` on `v`
  is the sum over `k` of the quadratic forms of `ρ` on `v ⊗ e_k`.
* `partialTraceRight_isHermitian`: the partial trace of a Hermitian matrix is Hermitian.
* `posSemidef_partialTraceRight`: the partial trace of a positive semidefinite matrix
  is positive semidefinite.

The quadratic form criterion for positive semidefiniteness of a finite complex matrix
is `Matrix.posSemidef_iff_dotProduct_mulVec`, with the two directions exposed as
`Matrix.PosSemidef.dotProduct_mulVec_nonneg` and
`Matrix.PosSemidef.of_dotProduct_mulVec_nonneg`. Complex numbers are ordered through
the scoped instance `ComplexOrder`, as in the rest of the repository.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators Matrix ComplexOrder
open Classical

/-! ## Tensor vectors and the standard basis of the second factor -/

/-- The **tensor vector** `v ⊗ w` on the product index type `ι × κ`. -/
noncomputable def kronVec {ι κ : Type*} (v : ι → ℂ) (w : κ → ℂ) : (ι × κ) → ℂ :=
  fun z => v z.1 * w z.2

/-- The `k`-th **standard basis vector** of the second factor. -/
noncomputable def basisVec {κ : Type*} (k : κ) : κ → ℂ := fun j => if j = k then 1 else 0

/-- The `k`-th **slice** of a two-factor matrix: fix the second factor index to `k` on
both sides and keep the first factor indices. -/
noncomputable def kronSlice {ι κ : Type*} (ρ : Matrix (ι × κ) (ι × κ) ℂ) (k : κ) :
    Matrix ι ι ℂ := fun i j => ρ (i, k) (j, k)

lemma star_kronVec {ι κ : Type*} (v : ι → ℂ) (w : κ → ℂ) :
    star (kronVec v w) = kronVec (star v) (star w) := by
  funext z
  simp [kronVec]

lemma star_basisVec {κ : Type*} (k : κ) : star (basisVec k) = basisVec k := by
  funext j
  by_cases h : j = k <;> simp [basisVec, h]

/-- The partial trace is the sum of the diagonal slices over the second factor. -/
theorem partialTraceRight_eq_sum_kronSlice {ι κ : Type*} [Fintype κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight ρ = ∑ k, kronSlice ρ k := by
  ext i j
  simp [partialTraceRight, kronSlice, Matrix.sum_apply]

/-! ## Quadratic forms of slices and of tensor vectors -/

/-- The quadratic form of the `k`-th slice, written as a full double sum. -/
theorem dotProduct_kronSlice {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (v : ι → ℂ) (k : κ) :
    star v ⬝ᵥ (kronSlice ρ k *ᵥ v)
      = ∑ i, ∑ j, star (v i) * (ρ (i, k) (j, k) * v j) := by
  simp only [dotProduct, Matrix.mulVec, kronSlice]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  rfl

/-- The quadratic form of `ρ` on the tensor vector `v ⊗ e_k` is the quadratic form of
the `k`-th slice. -/
theorem dotProduct_kron_basis {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (v : ι → ℂ) (k : κ) :
    (star (kronVec v (basisVec k))) ⬝ᵥ (ρ *ᵥ kronVec v (basisVec k))
      = ∑ i, ∑ j, star (v i) * (ρ (i, k) (j, k) * v j) := by
  rw [star_kronVec, star_basisVec]
  simp [dotProduct, Matrix.mulVec, kronVec, basisVec, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]

/-- **Quadratic form identity for the partial trace.** The quadratic form of
`partialTraceRight ρ` on `v` is the sum over the standard basis vector `e_k` of the
second factor of the quadratic forms of `ρ` on `v ⊗ e_k`. -/
theorem dotProduct_partialTraceRight {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (v : ι → ℂ) :
    (star v) ⬝ᵥ (partialTraceRight ρ *ᵥ v)
      = ∑ k : κ, (star (kronVec v (basisVec k))) ⬝ᵥ (ρ *ᵥ kronVec v (basisVec k)) := by
  rw [partialTraceRight_eq_sum_kronSlice, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [dotProduct_kronSlice, dotProduct_kron_basis]

/-! ## Heredity of Hermitian-ness and positive semidefiniteness -/

/-- The partial trace of a Hermitian matrix is Hermitian. -/
theorem partialTraceRight_isHermitian {ι κ : Type*} [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.IsHermitian) :
    (partialTraceRight ρ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [partialTraceRight, star_sum]
  exact Finset.sum_congr rfl fun k _ => hρ.apply (i, k) (j, k)

/-- **The partial trace of a positive semidefinite matrix is positive semidefinite.**

Each term of the sum in `dotProduct_partialTraceRight` is the quadratic form of `ρ` on
the tensor vector `v ⊗ e_k`, hence nonnegative by `hρ`; the sum is therefore
nonnegative, and `partialTraceRight ρ` is Hermitian by `partialTraceRight_isHermitian`.
The quadratic form criterion is `Matrix.PosSemidef.of_dotProduct_mulVec_nonneg`. -/
theorem posSemidef_partialTraceRight {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) :
    (partialTraceRight ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (partialTraceRight_isHermitian hρ.isHermitian) fun v => ?_
  rw [dotProduct_partialTraceRight]
  exact Finset.sum_nonneg fun k _ => hρ.dotProduct_mulVec_nonneg (kronVec v (basisVec k))

end QuantumComplexityTheory.Shallow2DBoundary
