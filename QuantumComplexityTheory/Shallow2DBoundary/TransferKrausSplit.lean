/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.TransferPerronOne
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.121, the Kraus tensor decomposition `T_w = T_w^(0) · T_w^(1)`

Source: `DELTA2D3-P32.md` §2.3 (inventory label P9.121; `P32-3`). The column channel is a composition
of two row channels: the Kraus family of the column is `comp M₁ M₀` (all products `M₁ x₁ * M₀ x₀`),
and its channel is the composition of the two row channels (`channel_comp`, `P9.119`). At the level of
the **transfer matrix** (the matrix of the channel in the basis of matrix units, `P9.119`) this reads

`T_w = T_w^(0) · T_w^(1)`,

i.e. `transfer (comp M₁ M₀) = transfer M₁ * transfer M₀`. This explains why the spectrum is complex:
the product of two non-commuting maps need not be self-adjoint.

**What is formalised.** The matrix identity `transfer_comp` (and its entrywise form), together with the
two supporting facts: `vec` is injective/surjective (`vec_injective`, `vec_surjective`) and the
`E q` basis coordinates (`vec_E`).

**Not formalised.** The physical reading — that the two factors are the two rows of the grid and that
`H = 2` makes a column the composition of two adjacent sites — is the source's model description; the
module proves the algebraic identity for an arbitrary pair of Kraus families.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.TransferKrausSplit

open QuantumComplexityTheory.Shallow2DBoundary.TransferPerronOne
open scoped Matrix

variable {n : ℕ} {X : Type*} [Fintype X]

/-- The coordinate map `vec` is injective. -/
lemma vec_injective : Function.Injective (vec (n := n)) := by
  intro Z W h
  ext a b
  have := congrFun h (a, b)
  simpa [vec] using this

/-- The coordinate map `vec` is surjective. -/
lemma vec_surjective : Function.Surjective (vec (n := n)) := by
  intro f
  exact ⟨Matrix.of fun a b => f (a, b), rfl⟩

/-- Any matrix acting on the coordinate of the matrix unit `E q` picks out the column `q`. -/
lemma mulVec_vec_E (T : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (p q : Fin n × Fin n) :
    (T *ᵥ vec (E q)) p = T p q := by
  rw [Matrix.mulVec, dotProduct]
  simp_rw [vec_E]
  simp

/-- **The coordinate form** of the Kraus tensor decomposition: on every coordinate vector the composed
transfer matrix acts as the product of the two row transfer matrices. -/
theorem transfer_comp_mulVec (M₁ M₀ : X → Matrix (Fin n) (Fin n) ℂ)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    transfer (comp M₁ M₀) *ᵥ vec Z = (transfer M₁ * transfer M₀) *ᵥ vec Z := by
  rw [← Matrix.mulVec_mulVec]
  rw [show transfer M₀ *ᵥ vec Z = vec (channel M₀ Z) from
    funext fun q => transfer_mulVec M₀ Z q]
  rw [show transfer M₁ *ᵥ vec (channel M₀ Z) = vec (channel M₁ (channel M₀ Z)) from
    funext fun q => transfer_mulVec M₁ (channel M₀ Z) q]
  rw [show transfer (comp M₁ M₀) *ᵥ vec Z = vec (channel (comp M₁ M₀) Z) from
    funext fun q => transfer_mulVec (comp M₁ M₀) Z q]
  rw [channel_comp]

/-- **P9.121, the Kraus tensor decomposition**: the transfer matrix of the composed Kraus family is the
product of the two transfer matrices, `T(comp M₁ M₀) = T(M₁) · T(M₀)`. -/
theorem transfer_comp (M₁ M₀ : X → Matrix (Fin n) (Fin n) ℂ) :
    transfer (comp M₁ M₀) = transfer M₁ * transfer M₀ := by
  ext p q
  have h := congrFun (transfer_comp_mulVec M₁ M₀ (E q)) p
  rw [mulVec_vec_E (transfer (comp M₁ M₀)) p q,
    mulVec_vec_E (transfer M₁ * transfer M₀) p q] at h
  exact h

/-- **The entrywise form** of `T_w = T_w^(0) T_w^(1)`. -/
theorem transfer_comp_apply (M₁ M₀ : X → Matrix (Fin n) (Fin n) ℂ) (p q : Fin n × Fin n) :
    transfer (comp M₁ M₀) p q = ∑ r, transfer M₁ p r * transfer M₀ r q := by
  rw [transfer_comp, Matrix.mul_apply]

/-- **P9.121, the summary**: the column transfer matrix factors as the product of the two row
transfer matrices (`transfer_comp`), and its entries are given by the matrix product
(`transfer_comp_apply`); composing trace-preserving rows stays trace-preserving (`comp_traceId`). -/
theorem transfer_kraus_split_summary (M₁ M₀ : X → Matrix (Fin n) (Fin n) ℂ)
    (h₁ : TraceId M₁) (h₀ : TraceId M₀) :
    transfer (comp M₁ M₀) = transfer M₁ * transfer M₀ ∧
      (∀ p q, transfer (comp M₁ M₀) p q = ∑ r, transfer M₁ p r * transfer M₀ r q) ∧
      TraceId (comp M₁ M₀) :=
  ⟨transfer_comp M₁ M₀, transfer_comp_apply M₁ M₀, comp_traceId M₁ M₀ h₁ h₀⟩

end QuantumComplexityTheory.Shallow2DBoundary.TransferKrausSplit
