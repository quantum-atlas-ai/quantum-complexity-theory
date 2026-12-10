/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.LocalWitnessMaximality
import QuantumComplexityTheory.Shallow2DBoundary.RankUpperBound
import QuantumComplexityTheory.Shallow2DBoundary.AllCutExactness

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P9.144, a local tensor identity gives the YES side only

Source: `RANK1-LOWER-P35.md` §4.4, proposition P35-6 (inventory `P9.144`). A "local tensor identity"
is a polynomial relation `I = 0` among finitely many local tensors, or among the entries of the reduced
state `ρ_{A∪B}`. If it holds on a class of states, it proves only the `rank1` / multiplicative side
(the YES side) of that class. To serve as a NO-side witness one must produce `I ≠ 0`; and a polynomial
that vanishes on product states and is nonzero on the instance is an instance of a connected
correlation, implied by `corr` through P31-4. So the identity route cannot beat `t_×`.

**Minimal model.** A local identity is a function `I` of the entries of `ρ_{A∪B}`
(`LocalIdentity`); "polynomial" plays no role in the argument, which is one of pure logic, so `I` is
an arbitrary function. A class of states is a set `𝒞`. A product state across the cut `S` is a state
whose cut matrix has rank one; `corr ψ S` (`AllCutExactness.lean`) says that the full state is not the
product of its two reduced states, and for a normalised nonzero state `cutRank ψ S = 1 ↔ ¬ corr ψ S`.

**What is proved.**
* `identity_failure_absent_in_class`: an identity that holds on a class never fails inside the class.
  So inside the class the identity can only be used for what it states (the YES side); its failure
  says nothing about a member.
* `sound_of_vanishing_on_rank_one`: the failure predicate `ρ ↦ I ρ ≠ 0` is a sound NO-side predicate
  (true only when the cut rank is at least two) exactly when `I` vanishes on every rank-one-cut
  state.
* `corr_of_failure`: for such an `I`, a failure at a normalised instance is a connected correlation.
  This is the formal content of "a polynomial vanishing on product states and nonzero on the instance
  is an instance of `corr`".
* `failure_false_on_rank_one_realization`: through `P9.114`, such a failure predicate is false on
  every marginal realised by a normalised rank-one-cut product state.
* `identity_route_bounded_by_corr`: the summary: the predicate derived from `I` is either not sound,
  or accepts only states with `corr` — it cannot distinguish more than `corr` does.

**Not formalised.** The passage from `corr` to the threshold `t_×` (P31-4, P31-2(ii): a sound local
predicate cannot exceed `t_×`), which is the content of other items; and the converse of the source
("a polynomial identically zero on product states vanishes on product reduced states"), which needs
the purification step that `P9.114` keeps as a hypothesis. The numbers of E1 quoted in the source
(18 of 18 instances with `w_cross = 0` are `rank1`) are not rechecked here.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.TensorIdentityOneSided

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

variable {n : ℕ} {S A B : Finset (Fin n)}

/-- **A local tensor identity**: a function of the entries of the reduced state `ρ_{A∪B}`. -/
abbrev LocalIdentity (A B : Finset (Fin n)) : Type :=
  Matrix (↥(A ∪ B) → Bool) (↥(A ∪ B) → Bool) ℂ → ℂ

/-- The identity holds on a state. -/
def HoldsOn (I : LocalIdentity A B) (ψ : State n) : Prop := I (rho ψ (A ∪ B)) = 0

/-- The identity fails on a state. -/
def FailsOn (I : LocalIdentity A B) (ψ : State n) : Prop := I (rho ψ (A ∪ B)) ≠ 0

/-- **The YES side.** An identity that holds on a class of states never fails inside the class: on a
member, the identity can only be used for what it states. -/
theorem identity_failure_absent_in_class (I : LocalIdentity A B) (𝒞 : Set (State n))
    (hI : ∀ ψ ∈ 𝒞, HoldsOn I ψ) : ∀ ψ ∈ 𝒞, ¬ FailsOn I ψ := by
  intro ψ hψ hfail
  exact hfail (hI ψ hψ)

/-- **The NO side is sound exactly when the identity vanishes on every rank-one-cut state.** The
failure predicate is then a sound local predicate in the sense of `P9.114`: true only when the cut
rank is at least two. -/
theorem sound_of_vanishing_on_rank_one (I : LocalIdentity A B)
    (hI : ∀ ψ : State n, cutRank ψ S = 1 → I (rho ψ (A ∪ B)) = 0) :
    ∀ ψ : State n, (∑ x : BitString n, Complex.normSq (ψ x)) = 1 →
      FailsOn I ψ → 2 ≤ cutRank ψ S := by
  intro ψ hnorm hfail
  by_contra hcon
  have hpos : ψ ≠ 0 := by
    intro h0
    rw [h0] at hnorm
    simp at hnorm
  have h1 : 1 ≤ cutRank ψ S := one_le_cutRank_of_ne_zero hpos S
  have hone : cutRank ψ S = 1 := by omega
  exact hfail (hI ψ hone)

/-- **P35-6, the NO side.** If the identity vanishes on every rank-one-cut state and fails at a
normalised instance, the instance carries a connected correlation: the failure is an instance of
`corr`. -/
theorem corr_of_failure (I : LocalIdentity A B)
    (hI : ∀ ψ : State n, cutRank ψ S = 1 → I (rho ψ (A ∪ B)) = 0)
    (ψ : State n) (hnorm : (∑ x : BitString n, Complex.normSq (ψ x)) = 1)
    (hfail : FailsOn I ψ) : corr ψ S := by
  have h2 := sound_of_vanishing_on_rank_one I hI ψ hnorm hfail
  have hpos : ψ ≠ 0 := by
    intro h0
    rw [h0] at hnorm
    simp at hnorm
  by_contra hnc
  have hone : cutRank ψ S = 1 := (cutRank_eq_one_iff_not_corr ψ hpos S hnorm).mpr hnc
  omega

/-- Through `P9.114`: such a failure predicate is false on every marginal that a normalised
rank-one-cut product state realises. -/
theorem failure_false_on_rank_one_realization (I : LocalIdentity A B)
    (hI : ∀ ψ : State n, cutRank ψ S = 1 → I (rho ψ (A ∪ B)) = 0)
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hnorm : ∑ x : BitString n, Complex.normSq (productState S u v x) = 1)
    {ψ : State n} (hreal : rho (productState S u v) (A ∪ B) = rho ψ (A ∪ B)) :
    ¬ FailsOn I ψ :=
  LocalWitnessMaximality.sound_local_predicate_false_of_rankOne_realization
    (fun ρ => I ρ ≠ 0) (sound_of_vanishing_on_rank_one I hI) u v hu hv hnorm hreal

/-- **P35-6, summary.** The predicate read off from an identity either is not sound, or accepts only
states with a connected correlation: the identity route cannot distinguish more than `corr` does. -/
theorem identity_route_bounded_by_corr (I : LocalIdentity A B) :
    (∃ ψ : State n, cutRank ψ S = 1 ∧ I (rho ψ (A ∪ B)) ≠ 0) ∨
      (∀ ψ : State n, (∑ x : BitString n, Complex.normSq (ψ x)) = 1 →
        FailsOn I ψ → corr ψ S) := by
  by_cases hI : ∀ ψ : State n, cutRank ψ S = 1 → I (rho ψ (A ∪ B)) = 0
  · exact Or.inr fun ψ hnorm hfail => corr_of_failure I hI ψ hnorm hfail
  · rw [not_forall] at hI
    obtain ⟨ψ, hne⟩ := hI
    rw [not_imp] at hne
    obtain ⟨hψ, hne⟩ := hne
    exact Or.inl ⟨ψ, hψ, hne⟩

end
