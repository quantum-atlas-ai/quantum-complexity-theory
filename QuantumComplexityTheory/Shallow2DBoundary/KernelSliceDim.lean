import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.KronLinearIndependent
import QuantumComplexityTheory.Shallow2DBoundary.PSDKernelSpan

/-!

# shallow-2d formalization: the dimension of the span of the kernel slices

This module computes the dimension of the complex span of the tensor slices
`v ⊗ w` whose first factor `v` is killed by a matrix `ρA`. It is the first
quantitative step of the kernel-dimension route recorded for the rank-product
statement tracked as `P9.143`.

The construction is the bilinear map

`(v, w) ↦ kronVec (v : ι → ℂ) w`

from the kernel of `Matrix.mulVecLin ρA` and `κ → ℂ` to `(ι × κ) → ℂ`. Its
tensor-product lift `kronTensorMap` has range exactly the span of `kernelSlices`
(introduced in `PSDKernelSpan.lean`), and it is injective; consequently that
span has dimension

`finrank (ker (mulVecLin ρA)) * card κ`.

The module records:

* `kronVec_sum_smul_sum`: `kronVec` is bilinear in its two arguments, in the
  pointwise form that expands a slice in two finite families.
* `kronBilin`: the bilinear map `ker (mulVecLin ρA) →ₗ (κ → ℂ) →ₗ (ι × κ) → ℂ`.
* `kronTensorMap`: its lift `ker (mulVecLin ρA) ⊗[ℂ] (κ → ℂ) →ₗ (ι × κ) → ℂ`.
* `kronTensorMap_tmul`: the lift sends `v ⊗ₜ w` to `kronVec v w`.
* `range_kronTensorMap_eq_span`: the range of the lift is the span of
  `kernelSlices ρA`.
* `kronTensorMap_injective`: the lift is injective, by expanding in the product
  basis of a basis of `ker (mulVecLin ρA)` and the standard basis of `κ → ℂ`
  and using `linearIndependent_kronVec`.
* `finrank_span_kernelSlices`: the dimension formula, from the range equality,
  injectivity and `Module.finrank_tensorProduct`.

It is confined to finite complex matrices and their kernel slices. It proves no
rank inequality, no statement about `P9.143` itself, no relation to a partial
trace beyond the choice of `ρA`, no density operator and no bond cut.
-/

set_option autoImplicit false

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators TensorProduct
open Classical Module

/-! ## Bilinearity of `kronVec` in both arguments -/

/-- **`kronVec` is bilinear in its two arguments.** Expanding both arguments in
finite families gives the double sum of scalar multiples of the elementary
tensor vectors. -/
lemma kronVec_sum_smul_sum {ι κ α β : Type*} [Fintype α] [Fintype β]
    (c : α → ℂ) (u : α → (ι → ℂ)) (d : β → ℂ) (v : β → (κ → ℂ)) :
    kronVec (∑ i, c i • u i) (∑ j, d j • v j) =
      ∑ i, ∑ j, (c i * d j) • kronVec (u i) (v j) := by
  funext z
  simp only [kronVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

/-! ## The bilinear map and its tensor-product lift -/

/-- **The Kronecker bilinear map.** It sends a vector `v` in the kernel of
`Matrix.mulVecLin ρA` and a vector `w` to the tensor slice `v ⊗ w`. -/
noncomputable def kronBilin {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρA : Matrix ι ι ℂ) :
    LinearMap.ker (Matrix.mulVecLin ρA) →ₗ[ℂ] (κ → ℂ) →ₗ[ℂ] ((ι × κ) → ℂ) where
  toFun v :=
    { toFun := fun w => kronVec (v : ι → ℂ) w
      map_add' := by
        intro w w'
        funext z
        simp only [kronVec, Pi.add_apply]
        ring
      map_smul' := by
        intro c w
        funext z
        simp only [kronVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' v v' := by
    refine LinearMap.ext fun w => ?_
    funext z
    change kronVec ((v + v' : LinearMap.ker (Matrix.mulVecLin ρA)) : ι → ℂ) w z =
      kronVec (v : ι → ℂ) w z + kronVec (v' : ι → ℂ) w z
    simp only [kronVec, Pi.add_apply, Submodule.coe_add]
    ring
  map_smul' c v := by
    refine LinearMap.ext fun w => ?_
    funext z
    change kronVec ((c • v : LinearMap.ker (Matrix.mulVecLin ρA)) : ι → ℂ) w z =
      c * kronVec (v : ι → ℂ) w z
    simp only [kronVec, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul]
    ring

/-- **The tensor-product lift of the Kronecker map.** It is the linear map
`ker (mulVecLin ρA) ⊗[ℂ] (κ → ℂ) →ₗ (ι × κ) → ℂ` induced by `kronBilin ρA`. -/
noncomputable def kronTensorMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρA : Matrix ι ι ℂ) :
    (LinearMap.ker (Matrix.mulVecLin ρA) ⊗[ℂ] (κ → ℂ)) →ₗ[ℂ] ((ι × κ) → ℂ) :=
  TensorProduct.lift (kronBilin ρA)

/-- **The lift on elementary tensors.** A pure tensor `v ⊗ₜ w` is sent to the
Kronecker vector `kronVec v w`. -/
@[simp]
lemma kronTensorMap_tmul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρA : Matrix ι ι ℂ) (v : LinearMap.ker (Matrix.mulVecLin ρA)) (w : κ → ℂ) :
    kronTensorMap ρA (v ⊗ₜ[ℂ] w) = kronVec (v : ι → ℂ) w := by
  simp [kronTensorMap, kronBilin]

/-! ## The range is the span of the kernel slices -/

/-- **The range of the lift is the span of the kernel slices.** A pure tensor
`v ⊗ₜ w` with `v` in the kernel of `ρA` is a kernel slice, and conversely every
kernel slice is such a pure tensor. Taking spans on both sides gives the
equality. -/
theorem range_kronTensorMap_eq_span {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρA : Matrix ι ι ℂ) :
    LinearMap.range (kronTensorMap (κ := κ) ρA) =
      Submodule.span ℂ (kernelSlices (κ := κ) ρA) := by
  refine le_antisymm ?_ ?_
  · rintro z ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
        rw [kronTensorMap_tmul]
        exact Submodule.subset_span
          ⟨(v : ι → ℂ), w, LinearMap.mem_ker.mp v.2, rfl⟩
    | add x y hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy
  · rw [Submodule.span_le]
    rintro z ⟨v, w, hv, rfl⟩
    exact ⟨⟨v, hv⟩ ⊗ₜ[ℂ] w, by rw [kronTensorMap_tmul]⟩

/-! ## Injectivity of the lift -/

/-- **The lift is injective.** Expand `x` in the product basis obtained from a
basis `v_i` of the kernel and the standard basis `e_j` of `κ → ℂ`. If the lift
of `x` vanishes, then the coefficients in the basis `i, j ↦ v_i ⊗ e_j` of the
vanishing combination `∑ c (i, j) • kronVec v_i e_j` all vanish by
`linearIndependent_kronVec`, so `x = 0`. -/
theorem kronTensorMap_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρA : Matrix ι ι ℂ) : Function.Injective (kronTensorMap (κ := κ) ρA) := by
  classical
  have hzero : ∀ x, kronTensorMap (κ := κ) ρA x = 0 → x = 0 := by
    intro x hx
    let bK := Module.finBasis ℂ (LinearMap.ker (Matrix.mulVecLin ρA))
    let bκ := Pi.basisFun ℂ κ
    let basis := bK.tensorProduct bκ
    let c : Fin (Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin ρA))) × κ → ℂ :=
      fun p => basis.repr x p
    have hxsum : x = ∑ p, c p • basis p := (basis.sum_repr x).symm
    have hu : LinearIndependent ℂ
        (fun i : Fin (Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin ρA))) =>
          ((bK i : LinearMap.ker (Matrix.mulVecLin ρA)) : ι → ℂ)) :=
      bK.linearIndependent.map' (Submodule.subtype _) (by simp)
    have hv : LinearIndependent ℂ (fun j : κ => bκ j) := bκ.linearIndependent
    have hli : LinearIndependent ℂ
        (fun p : Fin (Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin ρA))) × κ =>
          kronVec ((bK p.1 : LinearMap.ker (Matrix.mulVecLin ρA)) : ι → ℂ) (bκ p.2)) :=
      linearIndependent_kronVec
        (u := fun i : Fin (Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin ρA))) =>
          ((bK i : LinearMap.ker (Matrix.mulVecLin ρA)) : ι → ℂ))
        (v := fun j : κ => bκ j) hu hv
    have hmap : ∑ p, c p •
        kronVec ((bK p.1 : LinearMap.ker (Matrix.mulVecLin ρA)) : ι → ℂ) (bκ p.2) = 0 := by
      have key := congrArg (kronTensorMap (κ := κ) ρA) hxsum
      rw [hx, map_sum] at key
      dsimp only [basis] at key
      simp only [map_smul, kronTensorMap_tmul, Module.Basis.tensorProduct_apply'] at key
      exact key.symm
    have hc0 : ∀ p, c p = 0 := (Fintype.linearIndependent_iff.mp hli) c hmap
    calc x = ∑ p, c p • basis p := hxsum
      _ = 0 := by simp [hc0]
  intro x y hxy
  exact sub_eq_zero.mp (hzero (x - y) (by rw [map_sub, hxy, sub_self]))

/-! ## The dimension formula -/

/-- **The span of the kernel slices has dimension
`finrank (ker (mulVecLin ρA)) * card κ`.** The range of `kronTensorMap` is the
span of the kernel slices, the map is injective, and the dimension of the
tensor-product domain is the product of the dimensions of its factors. -/
theorem finrank_span_kernelSlices {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρA : Matrix ι ι ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (kernelSlices (κ := κ) ρA)) =
      Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin ρA)) * Fintype.card κ := by
  rw [← range_kronTensorMap_eq_span (κ := κ) ρA,
    LinearMap.finrank_range_of_inj (kronTensorMap_injective (κ := κ) ρA),
    Module.finrank_tensorProduct, Module.finrank_fintype_fun_eq_card]

end QuantumComplexityTheory.Shallow2DBoundary
