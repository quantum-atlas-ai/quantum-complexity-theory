/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.KernelSliceIntersection
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

/-! Rectangular consumer of the kernel-slice intersection bound. -/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-- The dimension estimate applies to arbitrary, even non-Hermitian, factors. -/
theorem rectangular_kernel_slice_intersection
    (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) :
    Module.finrank ℂ ↥(Submodule.span ℂ (kernelSlices (κ := Fin 3) A) ⊓
        Submodule.span ℂ (kernelSlicesLeft (ι := Fin 2) B)) ≤
      Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin A)) *
        Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin B)) :=
  finrank_inf_span_kernelSlices_le A B

open Lean in
run_cmd do
  for decl in [``rectangular_kernel_slice_intersection, ``finrank_inf_span_kernelSlices_le,
      ``rowSlice_mem_ker_of_mem_span_kernelSlicesLeft] do
    for axiomName in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom in {decl}: {axiomName}"

end QuantumComplexityTheory.Shallow2DBoundary
