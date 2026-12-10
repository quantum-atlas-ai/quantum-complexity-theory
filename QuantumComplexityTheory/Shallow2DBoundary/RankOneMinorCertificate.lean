/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.MinorCriterion
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P9.25, `rank1 ∈ coNP` (the short certificate half)

Source: `DECIDE-COMPLEXITY-P18.md` proposition P12-5 (inventory: P9.25), in the form left after the
R398 retraction: for the `V_even` subclass (polynomial-size amplitudes) `rank1` lies in `coNP`/`coRP`
via a short certificate and constant-light-cone amplitude checks.

**What is formalised.** The **certificate** layer, which works for arbitrary pure states:
`MinorWitness ψ S` is a non-vanishing `2×2` minor of the cut matrix `B_S` (four amplitudes
`B_S i j`, `B_S k l`, `B_S i l`, `B_S k j`). Then

* `minorWitness_iff_cutRank_ge_two`: the certificate exists exactly when the cut rank is at least
  two, i.e. exactly when the `rank1` answer is NO (soundness + completeness of the certificate,
  direct from the repo's `rank_le_one_iff_minors`);
* `minorWitness_exists_of_cutRank_ge_two`: the existence form;
* `minorWitness_search_space`: the certificate is a tuple of two row and two column assignments, so
  the search space has size at most `2 ^ (4 * n)` — the "short witness" count.

**Not formalised.** The complexity-theoretic packaging (`coNP`/`coRP` machine model) and the
constant-light-cone amplitude computation cost; the `V_even` polynomial-amplitude subclass is not
used here. Hence the item is recorded as **partial**.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.RankOneMinorCertificate

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-- The column type of the cut matrix: assignments outside `S`. -/
abbrev ComplAssign {n : ℕ} (S : Finset (Fin n)) : Type :=
  (Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool

/-- **A `2×2` minor certificate** for the cut rank being at least two: two row assignments and two
column assignments whose `2×2` minor of the cut matrix does not vanish. -/
def MinorWitness {n : ℕ} (ψ : State n) (S : Finset (Fin n)) : Prop :=
  ∃ (i k : S → Bool) (j l : ComplAssign S),
    cutMatrix ψ S i j * cutMatrix ψ S k l ≠ cutMatrix ψ S i l * cutMatrix ψ S k j

/-- **The `2×2` minor certificate exists exactly when the cut rank is at least two.** -/
theorem minorWitness_iff_cutRank_ge_two {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    MinorWitness ψ S ↔ 2 ≤ cutRank ψ S := by
  classical
  have h := rank_le_one_iff_minors (cutMatrix ψ S)
  unfold MinorWitness
  constructor
  · rintro ⟨i, k, j, l, hne⟩
    by_contra hle
    push Not at hle
    have hle' : (cutMatrix ψ S).rank ≤ 1 := by
      unfold cutRank at hle
      omega
    exact hne (h.mp hle' i j k l)
  · intro hge
    by_contra hcon
    push Not at hcon
    have hall : AllTwoByTwoMinorsVanish (cutMatrix ψ S) := fun i j k l => hcon i k j l
    have hle := h.mpr hall
    unfold cutRank at hge
    omega

/-- The existence form of the certificate. -/
theorem minorWitness_exists_of_cutRank_ge_two {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (h : 2 ≤ cutRank ψ S) : MinorWitness ψ S :=
  (minorWitness_iff_cutRank_ge_two ψ S).mpr h

/-- **The search space of the certificate is at most `2 ^ (4 * n)`**: two row assignments (each a bit
string on `S`) and two column assignments (each a bit string on `Sᶜ`). -/
theorem minorWitness_search_space {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card (S → Bool) * Fintype.card (ComplAssign S) *
        (Fintype.card (S → Bool) * Fintype.card (ComplAssign S)) ≤ 2 ^ (4 * n) := by
  classical
  have hS : Fintype.card (S → Bool) = 2 ^ S.card := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hC : Fintype.card (ComplAssign S) = 2 ^ (Finset.univ.filter (fun q : Fin n => q ∉ S)).card := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hScard : S.card ≤ n := by
    simpa using Finset.card_le_univ S
  have hCcard : (Finset.univ.filter (fun q : Fin n => q ∉ S)).card ≤ n := by
    simpa using Finset.card_le_univ (Finset.univ.filter (fun q : Fin n => q ∉ S))
  have hSle : Fintype.card (S → Bool) ≤ 2 ^ n := by
    rw [hS]
    exact Nat.pow_le_pow_right (by norm_num) hScard
  have hCle : Fintype.card (ComplAssign S) ≤ 2 ^ n := by
    rw [hC]
    exact Nat.pow_le_pow_right (by norm_num) hCcard
  calc Fintype.card (S → Bool) * Fintype.card (ComplAssign S) *
        (Fintype.card (S → Bool) * Fintype.card (ComplAssign S))
      ≤ 2 ^ n * 2 ^ n * (2 ^ n * 2 ^ n) := by gcongr
    _ = 2 ^ (4 * n) := by
        have h4 : (2 : ℕ) ^ n * 2 ^ n * (2 ^ n * 2 ^ n) = (2 ^ n) ^ 4 := by ring
        rw [h4, ← pow_mul]
        rw [show n * 4 = 4 * n by omega]

end

end QuantumComplexityTheory.Shallow2DBoundary.RankOneMinorCertificate
