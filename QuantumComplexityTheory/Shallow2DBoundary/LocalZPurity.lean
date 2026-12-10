/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.C1Sufficient

set_option autoImplicit false

/-!

# Local product-state inputs for the Z-purity criterion

The original C1 sufficient-condition construction starts with a one-qubit
condition on a factor of a physical product input. These two bridges preserve
that condition in the full-register amplitudes.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-- A locally product state whose local factor at `v` is `Z`-pure is `Z`-pure at
`v`. This links `IsZPureAt` back to the source's product input. -/
lemma isZPureAt_localProductState {n : ℕ} (u : Fin n → Bool → ℂ) (v : Fin n)
    (h : IsZPureVec (u v)) : IsZPureAt (localProductState u) v := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun x hx => ?_⟩
  unfold localProductState
  exact Finset.prod_eq_zero (Finset.mem_univ v) (hb (x v) hx)

/-- The right factor of a tensor product being a `Z`-pure local product state
gives `Z`-purity of the pure bit in the full register. -/
lemma isZPureAt_tensorState_localProductState {m n : ℕ} (φL : State m)
    (u : Fin n → Bool → ℂ) (jR : Fin n) (h : IsZPureVec (u jR)) :
    IsZPureAt (tensorState φL (localProductState u)) (Fin.natAdd m jR) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun x hx => ?_⟩
  unfold tensorState localProductState leftPart rightPart
  rw [Finset.prod_eq_zero (Finset.mem_univ jR)
    (hb (x (Fin.natAdd m jR)) hx), mul_zero]

end QuantumComplexityTheory.Shallow2DBoundary
