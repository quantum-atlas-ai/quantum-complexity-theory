import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.InnerProductFunctions
import QuantumComplexityTheory.Shallow2DBoundary.PSDKernelBoth

set_option autoImplicit false

/-!

# shallow-2d formalization: the range is contained in the orthogonal complement

This module takes the next step after `PSDKernelBoth.lean` towards the support
inequality behind the rank-product statement tracked as `P9.143`.

`PSDKernelBoth.lean` shows that the sum

`K = span ℂ (kernelSlices ρA) ⊔ span ℂ (kernelSlicesLeft ρB)`

of the two kernel spans is annihilated by `ρ`. Since `K` is contained in the
kernel of `mulVecLin ρ`, and `ρ` is Hermitian, every vector in the range of
`mulVecLin ρ` is orthogonal to `K` with respect to the function inner product
`fInner` of `InnerProductFunctions.lean`:

* `range_subset_orthogonal_of_le_ker`: a general statement, for a Hermitian
  matrix `M` and any submodule `K ≤ ker (mulVecLin M)`, the range of
  `mulVecLin M` is contained in `orthogonalSubmodule K`;
* `range_mulVecLin_subset_orthogonalSup`: the specialization to the sum of the
  two kernel spans, using `mulVec_eq_zero_of_mem_sup`.

The proof uses only `fInner_conj_symm`, `fInner_mulVec` and the vanishing of
`ρ` on `K`; no dimension count is involved.

This module is confined to the inclusion
`range (mulVecLin ρ) ≤ orthogonalSubmodule K`. It proves no equality, no
dimension formula, no rank or dimension inequality, contains no density
operator normalization, no bond cut `t_×`, and makes no claim that `P9.143` is
complete.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators Matrix ComplexOrder

/-- **A range is contained in the orthogonal complement of any submodule of the
kernel.** Let `M` be a Hermitian matrix on `ι → ℂ` and `K` a complex submodule of
`ι → ℂ` killed by `mulVecLin M`. Then every vector of the form `M *ᵥ x` is
`fInner`-orthogonal to every vector of `K`.

For `y ∈ K` and `z = M *ᵥ x`, conjugate symmetry and the adjoint identity
`fInner_mulVec` give
`fInner y (M *ᵥ x) = star (fInner (M *ᵥ x) y) = star (fInner x (M *ᵥ y)) = 0`. -/
theorem range_subset_orthogonal_of_le_ker
    {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    {K : Submodule ℂ (ι → ℂ)}
    (h : K ≤ LinearMap.ker (Matrix.mulVecLin M)) :
    LinearMap.range (Matrix.mulVecLin M) ≤ orthogonalSubmodule K := by
  rintro z ⟨x, rfl⟩
  rw [mem_orthogonalSubmodule]
  intro y hy
  have hy0 : M *ᵥ y = 0 := by
    simpa [LinearMap.mem_ker] using h hy
  calc fInner y (M *ᵥ x) = star (fInner (M *ᵥ x) y) := fInner_conj_symm y (M *ᵥ x)
    _ = star (fInner x (M *ᵥ y)) := by rw [fInner_mulVec M hM x y]
    _ = 0 := by simp [hy0]

/-- **The range of `mulVecLin ρ` is contained in the orthogonal complement of
the sum of the two kernel spans.** For a positive semidefinite `ρ` whose partial
traces are `ρA` and `ρB`, set

`K = span ℂ (kernelSlices ρA) ⊔ span ℂ (kernelSlicesLeft ρB)`.

Since `mulVec_eq_zero_of_mem_sup` shows `K ≤ ker (mulVecLin ρ)` and `ρ` is
Hermitian (`hρ.isHermitian`), the general statement
`range_subset_orthogonal_of_le_ker` yields
`range (mulVecLin ρ) ≤ orthogonalSubmodule K`.

The Hermitian hypothesis is derived from `hρ : ρ.PosSemidef` rather than taken
as a separate argument. -/
theorem range_mulVecLin_subset_orthogonalSup
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef)
    {ρA : Matrix ι ι ℂ} {ρB : Matrix κ κ ℂ}
    (hA : partialTraceRight ρ = ρA) (hB : partialTraceLeft ρ = ρB) :
    LinearMap.range (Matrix.mulVecLin ρ) ≤
      orthogonalSubmodule (Submodule.span ℂ (kernelSlices ρA) ⊔
        Submodule.span ℂ (kernelSlicesLeft ρB)) := by
  refine range_subset_orthogonal_of_le_ker hρ.isHermitian ?_
  intro z hz
  simpa [LinearMap.mem_ker] using mulVec_eq_zero_of_mem_sup hρ hA.symm hB.symm hz

end QuantumComplexityTheory.Shallow2DBoundary
