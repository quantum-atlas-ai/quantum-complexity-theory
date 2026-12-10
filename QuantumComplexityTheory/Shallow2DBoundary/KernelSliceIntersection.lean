/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.KernelSliceDimLeft
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic

set_option autoImplicit false

/-!

# The intersection of the two tensor kernel-slice spans

The bound from the fixed source applies to arbitrary complex matrices.
It is the dimension bound used by the alternative kernel-slice proof of the
positive-semidefinite rank-product inequality.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators Matrix TensorProduct
open Classical

/-- **The `i`-th row slice** of a vector on `ι × κ`: the vector `j ↦ z (i, j)` on `κ`. -/
noncomputable def rowSlice {ι κ : Type*} (i : ι) : ((ι × κ) → ℂ) →ₗ[ℂ] (κ → ℂ) where
  toFun z := fun j => z (i, j)
  map_add' z z' := by funext j; rfl
  map_smul' c z := by funext j; rfl

@[simp]
lemma rowSlice_apply {ι κ : Type*} (i : ι) (z : (ι × κ) → ℂ) (j : κ) :
    rowSlice i z j = z (i, j) := rfl

/-- The row slice of a pure tensor is the second factor scaled by the value of the
first factor. -/
lemma rowSlice_kronVec {ι κ : Type*} (i : ι) (v : ι → ℂ) (w : κ → ℂ) :
    rowSlice i (kronVec v w) = v i • w := by
  funext j
  simp [kronVec]

/-- **Every row slice of an element of the left kernel span lies in the kernel of
`ρB`.** The generating slices of `kernelSlicesLeft ρB` are the vectors `v ⊗ w` with
`ρB *ᵥ w = 0`; their row slice at `i` is `v i • w`, which still lies in the kernel,
and the row-slice map is linear, so the property passes to the whole span. -/
theorem rowSlice_mem_ker_of_mem_span_kernelSlicesLeft
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρB : Matrix κ κ ℂ} {z : (ι × κ) → ℂ}
    (hz : z ∈ Submodule.span ℂ (kernelSlicesLeft (ι := ι) ρB)) (i : ι) :
    rowSlice i z ∈ LinearMap.ker (Matrix.mulVecLin ρB) := by
  refine Submodule.span_induction
    (p := fun z _ => rowSlice i z ∈ LinearMap.ker (Matrix.mulVecLin ρB))
    ?_ ?_ ?_ ?_ hz
  · rintro z ⟨v, w, hw, rfl⟩
    rw [rowSlice_kronVec]
    exact Submodule.smul_mem _ _ (by simpa [LinearMap.mem_ker] using hw)
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-! ## Separation from a submodule and the extraction step -/

/-- **An element outside a submodule is separated from it by a linear functional.**
If `y ∉ W`, the class of `y` in `K ⧸ W` is nonzero, so by projectivity of the
quotient there is a linear functional on the quotient that does not vanish on it;
composing with the quotient map gives a functional on `K` that kills `W` but not `y`. -/
theorem exists_dual_of_not_mem {κ : Type*}
    {W : Submodule ℂ (κ → ℂ)} {y : κ → ℂ} (hy : y ∉ W) :
    ∃ ψ : (κ → ℂ) →ₗ[ℂ] ℂ, (∀ w ∈ W, ψ w = 0) ∧ ψ y ≠ 0 := by
  have hqy : W.mkQ y ≠ 0 := by
    intro h
    apply hy
    have := (Submodule.Quotient.mk_eq_zero (p := W)).mp h
    simpa [Submodule.mkQ_apply] using this
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero ℂ hqy
  refine ⟨ψ.comp W.mkQ, ?_, ?_⟩
  · intro w hw
    have h0 : W.mkQ w = 0 := by
      rw [Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero (p := W)).mpr hw
    simp [LinearMap.comp_apply, h0]
  · simpa [LinearMap.comp_apply] using hψ

/-- **The extraction step.** Let `u : Fin s → (ι → ℂ)` be a linearly independent
family of vectors and let `r : Fin s → κ → ℂ`. If for every `i : ι` the combination
`∑ a, u a i • r a` lies in a submodule `W ≤ κ → ℂ`, then every coefficient `r a`
already lies in `W`.

The proof separates a hypothetical `r a ∉ W` by a functional `ψ` killing `W`; applying
`ψ` to the hypothesis gives the vanishing of the vector `∑ a, ψ (r a) • u a`, and
linear independence forces `ψ (r a) = 0`, a contradiction. -/
theorem sum_smul_mem_of_linearIndependent {ι κ : Type*} {s : ℕ}
    {u : Fin s → (ι → ℂ)} (hu : LinearIndependent ℂ u)
    {r : Fin s → (κ → ℂ)} {W : Submodule ℂ (κ → ℂ)}
    (h : ∀ i, (∑ a, u a i • r a) ∈ W) : ∀ a, r a ∈ W := by
  intro a₀
  by_contra hmem
  obtain ⟨ψ, hψW, hψ⟩ := exists_dual_of_not_mem hmem
  have hzero : (∑ a, ψ (r a) • u a) = 0 := by
    funext i
    have hmem' : ψ (∑ a, u a i • r a) = 0 := hψW _ (h i)
    rw [map_sum] at hmem'
    have hsum : ∑ a, u a i • ψ (r a) = 0 := by
      rw [← hmem']
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
    calc (∑ a, ψ (r a) • u a) i = ∑ a, ψ (r a) • u a i := by simp
      _ = ∑ a, u a i • ψ (r a) :=
        Finset.sum_congr rfl fun a _ => by rw [smul_eq_mul, smul_eq_mul, mul_comm]
      _ = 0 := hsum
  exact hψ (Fintype.linearIndependent_iff.mp hu (fun a => ψ (r a)) hzero a₀)

/-! ## The dimension of the intersection -/

/-- **The intersection of the two kernel spans has dimension at most `kA * kB`.**

Write `U = ker (mulVecLin ρA)`, `W = ker (mulVecLin ρB)`, `SA = span (kernelSlices ρA)`
and `SB = span (kernelSlicesLeft ρB)`. The tensor lift `f = kronTensorMap ρA` is an
injective map from `U ⊗ (κ → ℂ)` onto `SA`, so the inverse image `P = f⁻¹ SB` of `SB`
has the same dimension as `SA ⊓ SB`.

An element `x ∈ P` is expanded in a basis `bU` of `U` as `x = ∑ a, bU a ⊗ r a`; then
`f x = ∑ a, kronVec (bU a) (r a)`. Since `f x ∈ SB`, every row slice
`∑ a, bU a i • r a` lies in `W`, and the extraction step
`sum_smul_mem_of_linearIndependent` gives `r a ∈ W`. Hence `P` is contained in the
range of `U ⊗ W → U ⊗ (κ → ℂ)`, whose dimension is at most `kA * kB`.

The statement is pure linear algebra: neither positive semidefiniteness nor a partial
trace enters. -/
theorem finrank_inf_span_kernelSlices_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρA : Matrix ι ι ℂ) (ρB : Matrix κ κ ℂ) :
    Module.finrank ℂ ↥(Submodule.span ℂ (kernelSlices (κ := κ) ρA) ⊓
        Submodule.span ℂ (kernelSlicesLeft (ι := ι) ρB)) ≤
      Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin ρA)) *
        Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin ρB)) := by
  classical
  set U : Submodule ℂ (ι → ℂ) := LinearMap.ker (Matrix.mulVecLin ρA) with hU
  set W : Submodule ℂ (κ → ℂ) := LinearMap.ker (Matrix.mulVecLin ρB) with hW
  set SA : Submodule ℂ ((ι × κ) → ℂ) := Submodule.span ℂ (kernelSlices (κ := κ) ρA) with hSA
  set SB : Submodule ℂ ((ι × κ) → ℂ) :=
    Submodule.span ℂ (kernelSlicesLeft (ι := ι) ρB) with hSB
  set f : (U ⊗[ℂ] (κ → ℂ)) →ₗ[ℂ] ((ι × κ) → ℂ) := kronTensorMap (κ := κ) ρA with hf
  have hfr : LinearMap.range f = SA := by
    rw [hf, hSA]
    exact range_kronTensorMap_eq_span (κ := κ) ρA
  have hfi : Function.Injective f := by
    rw [hf]
    exact kronTensorMap_injective (κ := κ) ρA
  -- pull the intersection back to `U ⊗ (κ → ℂ)`
  set P : Submodule ℂ (U ⊗[ℂ] (κ → ℂ)) := Submodule.comap f SB with hP
  have hdim : Module.finrank ℂ P = Module.finrank ℂ ↥(SA ⊓ SB) := by
    have hrange : LinearMap.range (f.comp P.subtype) = SA ⊓ SB := by
      rw [LinearMap.range_comp, Submodule.range_subtype, hP, Submodule.map_comap_eq, hfr]
    have hinj : Function.Injective (f.comp P.subtype) := fun a b hab => Subtype.ext (hfi hab)
    rw [← hrange, LinearMap.finrank_range_of_inj hinj]
  -- every element of `P` lies in the range of `U ⊗ W → U ⊗ (κ → ℂ)`
  have hPle : P ≤ LinearMap.range (TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) W.subtype) := by
    intro x hx
    have hxSB : f x ∈ SB := hx
    set bU : Module.Basis (Fin (Module.finrank ℂ U)) ℂ U := Module.finBasis ℂ U with hbU
    obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left (ℬ := bU) (x := x)
    have hxsum : x = ∑ a, bU a ⊗ₜ[ℂ] (c a) := by
      rw [← hc, Finsupp.sum_fintype (f := c) (g := fun a r => bU a ⊗ₜ[ℂ] r)]
      intro a
      simp
    have hrow : ∀ i : ι, (∑ a, ((bU a : U) : ι → ℂ) i • c a) ∈ W := by
      intro i
      have hz : rowSlice i (f x) ∈ LinearMap.ker (Matrix.mulVecLin ρB) := by
        rw [hSB] at hxSB
        exact rowSlice_mem_ker_of_mem_span_kernelSlicesLeft hxSB i
      have hfx : f x = ∑ a, kronVec ((bU a : U) : ι → ℂ) (c a) := by
        rw [hxsum, map_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [hf, kronTensorMap_tmul]
      rw [hfx, map_sum] at hz
      rw [hW, LinearMap.mem_ker]
      simpa [rowSlice_kronVec] using hz
    have hcW : ∀ a, c a ∈ W :=
      sum_smul_mem_of_linearIndependent
        (u := fun a => ((bU a : U) : ι → ℂ)) (r := c) (W := W)
        ((Module.Basis.linearIndependent bU).map' U.subtype (by simp)) hrow
    rw [hxsum]
    refine Submodule.sum_mem _ fun a _ => ?_
    refine LinearMap.mem_range.mpr ⟨bU a ⊗ₜ[ℂ] ⟨c a, hcW a⟩, ?_⟩
    rw [TensorProduct.map_tmul]
    rfl
  have hbound : Module.finrank ℂ P ≤ Module.finrank ℂ U * Module.finrank ℂ W := by
    calc Module.finrank ℂ P
        ≤ Module.finrank ℂ (LinearMap.range
            (TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) W.subtype)) :=
          Submodule.finrank_mono hPle
      _ ≤ Module.finrank ℂ (U ⊗[ℂ] W) := LinearMap.finrank_range_le _
      _ = Module.finrank ℂ U * Module.finrank ℂ W := Module.finrank_tensorProduct
  calc Module.finrank ℂ ↥(SA ⊓ SB) = Module.finrank ℂ P := hdim.symm
    _ ≤ Module.finrank ℂ U * Module.finrank ℂ W := hbound

end QuantumComplexityTheory.Shallow2DBoundary
