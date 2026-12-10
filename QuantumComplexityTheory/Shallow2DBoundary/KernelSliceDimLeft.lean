/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.KernelSliceDim
import QuantumComplexityTheory.Shallow2DBoundary.PSDKernelBoth

set_option autoImplicit false

/-!

# The dimension of the span of the left kernel slices

`KernelSliceDim.finrank_span_kernelSlices` computes the dimension of the span of
the right kernel slices
`kernelSlices ρA = { v ⊗ w | ρA v = 0 }`:

`finrank (span (kernelSlices ρA)) = finrank (ker ρA) * card κ`.

This file derives the **left** version, for
`kernelSlicesLeft ρB = { v ⊗ w | ρB w = 0 }`, by swapping the two tensor
factors:

`finrank (span (kernelSlicesLeft ρB)) = card ι * finrank (ker ρB)`.

The swap is the linear equivalence `swapFun` induced by `Equiv.prodComm`; it
maps `kernelSlicesLeft ρB` onto `kernelSlices (κ := ι) ρB` (with the roles of
`ι` and `κ` exchanged), so the two spans have the same dimension and the right
formula applies.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped BigOperators Matrix

/-- Swap the two tensor factors of a two-variable function. -/
def swapFun {ι κ : Type*} : ((ι × κ) → ℂ) ≃ₗ[ℂ] ((κ × ι) → ℂ) where
  toFun z := fun p => z (p.2, p.1)
  invFun z := fun p => z (p.2, p.1)
  left_inv z := by funext p; rfl
  right_inv z := by funext p; rfl
  map_add' z z' := by funext p; rfl
  map_smul' c z := by funext p; rfl

/-- `swapFun` sends `kronVec v w` to `kronVec w v` (with the factors exchanged). -/
lemma swapFun_kronVec {ι κ : Type*} (v : ι → ℂ) (w : κ → ℂ) :
    swapFun (kronVec v w) = (kronVec w v : (κ × ι) → ℂ) := by
  funext p
  rcases p with ⟨a, b⟩
  simp [swapFun, kronVec, mul_comm]

@[simp] lemma swapFun_swapFun {ι κ : Type*} (z : (ι × κ) → ℂ) :
    swapFun (swapFun z) = z := by
  funext p
  rfl

/-- Membership in the left kernel slices is membership of the swapped vector in
the right kernel slices (with the two index types exchanged). -/
lemma mem_kernelSlices_swap_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρB : Matrix κ κ ℂ) (z : (ι × κ) → ℂ) :
    swapFun z ∈ kernelSlices (κ := ι) ρB ↔ z ∈ kernelSlicesLeft (ι := ι) ρB := by
  constructor
  · rintro ⟨v, w, hw, hzw⟩
    refine ⟨w, v, hw, ?_⟩
    simpa [swapFun_kronVec] using congrArg swapFun hzw
  · rintro ⟨v, w, hw, rfl⟩
    exact ⟨w, v, hw, by rw [swapFun_kronVec]⟩

/-- The image of the left kernel slices under `swapFun` is the right kernel
slices. -/
lemma image_kernelSlicesLeft_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρB : Matrix κ κ ℂ) :
    swapFun '' kernelSlicesLeft (ι := ι) ρB = kernelSlices (κ := ι) ρB := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_kernelSlices_swap_iff ρB y).mpr hy
  · intro hz
    refine ⟨swapFun.symm z, ?_, by simp⟩
    exact (mem_kernelSlices_swap_iff ρB (swapFun.symm z)).mp (by simpa using hz)

/-- **The span of the left kernel slices, mapped by the swap.** -/
lemma map_span_kernelSlicesLeft {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρB : Matrix κ κ ℂ) :
    Submodule.map (swapFun (ι := ι) (κ := κ)).toLinearMap
        (Submodule.span ℂ (kernelSlicesLeft (ι := ι) ρB)) =
      Submodule.span ℂ (kernelSlices (κ := ι) ρB) := by
  rw [Submodule.map_span]
  change Submodule.span ℂ (swapFun '' kernelSlicesLeft (ι := ι) ρB) = _
  rw [image_kernelSlicesLeft_eq]

/-- **The dimension of the span of the left kernel slices.** -/
theorem finrank_span_kernelSlicesLeft {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρB : Matrix κ κ ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (kernelSlicesLeft (ι := ι) ρB)) =
      Fintype.card ι * Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin ρB)) := by
  let e : ((ι × κ) → ℂ) ≃ₗ[ℂ] ((κ × ι) → ℂ) := swapFun (ι := ι) (κ := κ)
  let S := Submodule.span ℂ (kernelSlicesLeft (ι := ι) ρB)
  have h1 : Module.finrank ℂ S = Module.finrank ℂ (Submodule.map e.toLinearMap S) :=
    (Submodule.equivMapOfInjective e.toLinearMap e.injective S).finrank_eq
  have h2 : Submodule.map e.toLinearMap S = Submodule.span ℂ (kernelSlices (κ := ι) ρB) :=
    map_span_kernelSlicesLeft (ι := ι) (κ := κ) ρB
  rw [h1, h2, finrank_span_kernelSlices (κ := ι) ρB]
  ring
end

end QuantumComplexityTheory.Shallow2DBoundary
