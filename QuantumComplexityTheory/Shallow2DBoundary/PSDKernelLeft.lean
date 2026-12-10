import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.PSDKernel

set_option autoImplicit false

/-!

# shallow-2d formalization: the left partial trace and its kernel

This module supplies the mirror image of `PSDPartialTrace.lean` and
`PSDKernel.lean` for the partial trace over the **first** factor of a
two-factor matrix. It continues the second step towards the support inequality
behind the rank-product statement tracked as `P9.143`.

The two factors are not interchangeable in the existing definitions: the right
partial trace `partialTraceRight` of `KronPartialTrace.lean` sums over the second
index. Here we define the left partial trace directly by summing over the first
index, and reprove the chain for it:

* `partialTraceLeft`: `ρ ↦ fun j j' => ∑ i, ρ (i, j) (i, j')`.
* `kronSliceLeft`: the `i`-th `κ × κ` slice `(j, j') ↦ ρ (i, j) (i, j')`.
* `partialTraceLeft_eq_sum_kronSliceLeft`: `partialTraceLeft ρ = ∑ i, kronSliceLeft ρ i`.
* `dotProduct_kronSliceLeft`: the quadratic form of the `i`-th slice.
* `dotProduct_kron_basis_left`: the quadratic form of `ρ` on `e_i ⊗ w` is the
  quadratic form of the `i`-th slice.
* `dotProduct_partialTraceLeft`: the quadratic form of `partialTraceLeft ρ` on `w`
  is the sum over `i` of the quadratic forms of `ρ` on `e_i ⊗ w`.
* `partialTraceLeft_isHermitian`: the left partial trace of a Hermitian matrix is
  Hermitian.
* `posSemidef_partialTraceLeft`: the left partial trace of a positive
  semidefinite matrix is positive semidefinite.
* `kronVec_eq_sum_smul_basisVec_left`: `v ⊗ w = ∑ i, v i • (e_i ⊗ w)`.
* `partialTraceLeft_mulVec_eq_zero_imp_kronVec`: if `ρ` is positive semidefinite
  and `partialTraceLeft ρ *ᵥ w = 0`, then `ρ *ᵥ (v ⊗ w) = 0` for every `v`.

The route is the exact mirror of the right-hand chain: the partial-trace
quadratic form is a sum of nonnegative quadratic forms on the basis slices
`e_i ⊗ w`, so every summand vanishes, so every basis slice is killed by `ρ`; an
arbitrary `v ⊗ w` is a linear combination of those slices.

This module is confined to finite complex matrices. It stops at the left kernel
statement: there is no orthogonal-complement statement, no rank inequality, no
density operator `ρ`, no bond cut `t_×`, and no claim that `P9.143` is complete.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators Matrix ComplexOrder
open Classical

/-! ## Left partial trace and its slices -/

/-- **Partial trace over the first factor** of a matrix indexed by `ι × κ`: keep
the column index over `κ` and sum the diagonal over `ι`. -/
def partialTraceLeft {ι κ : Type*} [Fintype ι]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Matrix κ κ ℂ :=
  fun j j' => ∑ i, ρ (i, j) (i, j')

@[simp]
lemma partialTraceLeft_apply {ι κ : Type*} [Fintype ι]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (j j' : κ) :
    partialTraceLeft ρ j j' = ∑ i, ρ (i, j) (i, j') :=
  rfl

/-- The `i`-th **slice** of a two-factor matrix for the left partial trace: fix
the first factor index to `i` on both sides and keep the second factor indices. -/
noncomputable def kronSliceLeft {ι κ : Type*} (ρ : Matrix (ι × κ) (ι × κ) ℂ) (i : ι) :
    Matrix κ κ ℂ := fun j j' => ρ (i, j) (i, j')

/-- The left partial trace is the sum of the slices over the first factor. -/
theorem partialTraceLeft_eq_sum_kronSliceLeft {ι κ : Type*} [Fintype ι]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeft ρ = ∑ i, kronSliceLeft ρ i := by
  ext j j'
  simp [partialTraceLeft, kronSliceLeft, Matrix.sum_apply]

/-! ## Quadratic forms of the left slices and of basis-slice tensors -/

/-- The quadratic form of the `i`-th left slice, written as a full double sum. -/
theorem dotProduct_kronSliceLeft {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (w : κ → ℂ) (i : ι) :
    star w ⬝ᵥ (kronSliceLeft ρ i *ᵥ w)
      = ∑ j, ∑ j', star (w j) * (ρ (i, j) (i, j') * w j') := by
  simp only [dotProduct, Matrix.mulVec, kronSliceLeft]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  rfl

/-- The quadratic form of `ρ` on the tensor vector `e_i ⊗ w` is the quadratic
form of the `i`-th left slice. -/
theorem dotProduct_kron_basis_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (w : κ → ℂ) (i : ι) :
    (star (kronVec (basisVec i) w)) ⬝ᵥ (ρ *ᵥ kronVec (basisVec i) w)
      = ∑ j, ∑ j', star (w j) * (ρ (i, j) (i, j') * w j') := by
  rw [star_kronVec, star_basisVec]
  simp [dotProduct, Matrix.mulVec, kronVec, basisVec, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]

/-- **Quadratic form identity for the left partial trace.** The quadratic form of
`partialTraceLeft ρ` on `w` is the sum over the standard basis vectors `e_i` of
the first factor of the quadratic forms of `ρ` on `e_i ⊗ w`. -/
theorem dotProduct_partialTraceLeft {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (w : κ → ℂ) :
    (star w) ⬝ᵥ (partialTraceLeft ρ *ᵥ w)
      = ∑ i : ι, (star (kronVec (basisVec i) w)) ⬝ᵥ (ρ *ᵥ kronVec (basisVec i) w) := by
  rw [partialTraceLeft_eq_sum_kronSliceLeft, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [dotProduct_kronSliceLeft, dotProduct_kron_basis_left]

/-! ## Heredity of Hermitian-ness and positive semidefiniteness -/

/-- The left partial trace of a Hermitian matrix is Hermitian. -/
theorem partialTraceLeft_isHermitian {ι κ : Type*} [Fintype ι]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.IsHermitian) :
    (partialTraceLeft ρ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun j j' => ?_
  simp only [partialTraceLeft, star_sum]
  exact Finset.sum_congr rfl fun i _ => hρ.apply (i, j) (i, j')

/-- **The left partial trace of a positive semidefinite matrix is positive
semidefinite.**

This is the mirror of `posSemidef_partialTraceRight`: each term of the sum in
`dotProduct_partialTraceLeft` is the quadratic form of `ρ` on `e_i ⊗ w`, hence
nonnegative by `hρ`; the sum is therefore nonnegative, and `partialTraceLeft ρ`
is Hermitian by `partialTraceLeft_isHermitian`. -/
theorem posSemidef_partialTraceLeft {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) :
    (partialTraceLeft ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (partialTraceLeft_isHermitian hρ.isHermitian) fun w => ?_
  rw [dotProduct_partialTraceLeft]
  exact Finset.sum_nonneg fun i _ => hρ.dotProduct_mulVec_nonneg (kronVec (basisVec i) w)

/-! ## A vanishing left partial trace forces tensor slices into the kernel -/

/-- **A tensor vector is a linear combination of left basis slices.** For fixed
`w`, the vector `v ⊗ w` is `∑ i, v i • (e_i ⊗ w)`. -/
theorem kronVec_eq_sum_smul_basisVec_left {ι κ : Type*} [Fintype ι]
    (v : ι → ℂ) (w : κ → ℂ) :
    kronVec v w = ∑ i, (v i) • kronVec (basisVec i) w := by
  funext z
  simp only [kronVec, basisVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single z.1]
  · simp
  · intro i _ hi
    rw [ite_eq_right (Ne.symm hi)]
    ring
  · intro h
    exact absurd (Finset.mem_univ z.1) h

/-- **A vanishing left partial trace puts every tensor slice in the kernel.**

If `ρ` is positive semidefinite and `partialTraceLeft ρ *ᵥ w = 0`, then for every
`v` the tensor vector `v ⊗ w` is annihilated by `ρ`. This is the mirror of
`partialTraceRight_mulVec_eq_zero_imp_kronVec`. -/
theorem partialTraceLeft_mulVec_eq_zero_imp_kronVec
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef)
    {w : κ → ℂ} (hw : partialTraceLeft ρ *ᵥ w = 0) (v : ι → ℂ) :
    ρ *ᵥ (kronVec v w) = 0 := by
  -- The quadratic form of the left partial trace on `w` vanishes.
  have hquad : (star w) ⬝ᵥ (partialTraceLeft ρ *ᵥ w) = 0 := by simp [hw]
  -- By `dotProduct_partialTraceLeft` it is the sum of the quadratic forms on `e_i ⊗ w`.
  have hsum : ∑ i : ι,
      (star (kronVec (basisVec i) w)) ⬝ᵥ (ρ *ᵥ kronVec (basisVec i) w) = 0 := by
    rw [← dotProduct_partialTraceLeft]
    exact hquad
  -- Each summand is nonnegative, and the sum is zero, so every summand vanishes.
  have hterm (i : ι) :
      (star (kronVec (basisVec i) w)) ⬝ᵥ (ρ *ᵥ kronVec (basisVec i) w) = 0 := by
    have hnonneg := hρ.dotProduct_mulVec_nonneg (kronVec (basisVec i) w)
    have hle : (star (kronVec (basisVec i) w)) ⬝ᵥ (ρ *ᵥ kronVec (basisVec i) w) ≤ 0 := by
      rw [← hsum]
      exact Finset.single_le_sum
        (f := fun i : ι =>
          (star (kronVec (basisVec i) w)) ⬝ᵥ (ρ *ᵥ kronVec (basisVec i) w))
        (fun j _ => hρ.dotProduct_mulVec_nonneg (kronVec (basisVec j) w)) (Finset.mem_univ i)
    exact le_antisymm hle hnonneg
  -- Hence every basis slice is killed by `ρ`, by the zero-quadratic-form criterion.
  have hbasis (i : ι) : ρ *ᵥ (kronVec (basisVec i) w) = 0 :=
    posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hρ (hterm i)
  -- An arbitrary tensor vector is a linear combination of the basis slices.
  rw [kronVec_eq_sum_smul_basisVec_left v w, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.mulVec_smul, hbasis i, smul_zero]

end QuantumComplexityTheory.Shallow2DBoundary
