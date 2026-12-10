/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactorNormalized
import QuantumComplexityTheory.Shallow2DBoundary.CMI
import QuantumComplexityTheory.Shallow2DBoundary.TensorWitness

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P9.114, maximality of local witnesses (conditional form)

Source: `RANK1-VERIFY2-P31.md` §2.3, proposition P31-4 (inventory: P9.114). A predicate `P(A,B)` that
reads only the reduced state `ρ_{A∪B}` and is *sound for all pure states* (i.e. `P` true implies the
cut rank is at least two) cannot be true on a marginal that a rank-one cut realises.

**What is formalised.** `sound_local_predicate_false_of_rankOne_realization`: if a predicate `P` on
`ρ_{A∪B}` satisfies the soundness condition, then for any *normalised* product state `u ⊗ v` across
the cut `S` whose marginal on `A ∪ B` equals the marginal of `ψ`, the predicate `P` must be **false**
on that marginal. Equivalently `no_rankOne_realization_of_sound_accept`: a sound local predicate
cannot accept a marginal that is realised by a rank-one-cut state.

This is exactly the "unsoundness" step of the source proof. The remaining step of P31-4 — producing,
for an arbitrary product marginal `ρ_A ⊗ ρ_B`, a normalised rank-one-cut state with that marginal
(the source's "purification, two cases") — is **not** formalised: it needs the purification to fit
inside `S ∖ A` (a dimension condition that the source's sketch glosses over). Hence the item is
recorded as **partial**.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.LocalWitnessMaximality

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-- **P9.114 (conditional core)**: a sound local predicate is false on every normalised marginal that
a rank-one-cut product state realises. -/
theorem sound_local_predicate_false_of_rankOne_realization {n : ℕ} {S A B : Finset (Fin n)}
    (P : Matrix (↥(A ∪ B) → Bool) (↥(A ∪ B) → Bool) ℂ → Prop)
    (hsound : ∀ (ψ : State n), (∑ x : BitString n, Complex.normSq (ψ x)) = 1 →
      P (rho ψ (A ∪ B)) → 2 ≤ cutRank ψ S)
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hnorm : ∑ x : BitString n, Complex.normSq (productState S u v x) = 1)
    {ψ : State n}
    (hreal : rho (productState S u v) (A ∪ B) = rho ψ (A ∪ B)) :
    ¬ P (rho ψ (A ∪ B)) := by
  intro hP
  have hP₀ : P (rho (productState S u v) (A ∪ B)) := by
    rw [hreal]
    exact hP
  have h2 := hsound (productState S u v) hnorm hP₀
  have h1 : cutRank (productState S u v) S = 1 := cutRank_productState S u v hu hv
  omega

/-- **P9.114 (conditional core, existence form)**: a sound local predicate cannot accept a marginal
that is realised by a normalised rank-one-cut state. -/
theorem no_rankOne_realization_of_sound_accept {n : ℕ} {S A B : Finset (Fin n)}
    (P : Matrix (↥(A ∪ B) → Bool) (↥(A ∪ B) → Bool) ℂ → Prop)
    (hsound : ∀ (ψ : State n), (∑ x : BitString n, Complex.normSq (ψ x)) = 1 →
      P (rho ψ (A ∪ B)) → 2 ≤ cutRank ψ S)
    {ψ : State n} (hP : P (rho ψ (A ∪ B))) :
    ¬ ∃ (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ),
        u ≠ 0 ∧ v ≠ 0 ∧
          (∑ x : BitString n, Complex.normSq (productState S u v x)) = 1 ∧
            rho (productState S u v) (A ∪ B) = rho ψ (A ∪ B) := by
  rintro ⟨u, v, hu, hv, hnorm, hreal⟩
  exact sound_local_predicate_false_of_rankOne_realization P hsound u v hu hv hnorm hreal hP

end

end QuantumComplexityTheory.Shallow2DBoundary.LocalWitnessMaximality
