/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.FieldPhaseInvariance
import QuantumComplexityTheory.Shallow2DBoundary.CutRankBasic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P23-C2, the `F_IQP` summary: amplitude hardness does not imply `rank1` hardness

Source: `RANK1-VERIFY-P23.md` §corollary 2. The `IQP` subfamily is
`F_IQP = {H^⊗n D_θ CZ_E H^⊗n |0⟩}`. Its amplitudes are Ising partition functions on the same grid,
and the known hardness of those amplitudes is external (planar Ising with field is NP-hard,
Barahona 1982; planar bounded-degree imaginary-coupling multiplicative approximation is #P-hard,
Fujii–Morimae 2017 — these are cited, **not formalised**). But:

* **(i)** a fixed 2D grid at constant depth with that hard family is not embedded in this workspace;
* **(ii)** even if it were, `T9.64` (`P9.116`-adjacent field-phase invariance) shows the field
  phases are **invisible** to `rank1`: the cut rank of any `IQP`-shaped state is `2^{graphCutRank E S}`,
  so `rank1 ⟺` no edge crosses the cut — a **support check**, independent of every angle.

Hence the same family has hard amplitudes and a trivial (`P`) `rank1` decision: an explicit case of
"amplitude-hard ⇏ rank1-hard".

**What is formalised.** For an oriented `CZ` graph `E`, a product input with nonzero amplitudes and
unit-determinant single-qubit layers (the `IQP`/`H^⊗n` shape): the cut rank is `2^{graphCutRank E S}`
(from `T9.64`), hence `rank1 ⟺ NoCrossing E S`; the verdict is invariant under changing the field
phases and the single-qubit layers; and the support check reads at most `|E| ≤ n²` edges.

**Not formalised.** The external hardness results (Barahona 1982, Fujii–Morimae 2017) and the
statement that the hard family embeds on the fixed grid; those are cited references, not theorems
of this development.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.IQPSubclassSummary

open QuantumComplexityTheory.Shallow2DBoundary

/-- `2^r = 1` iff `r = 0`. -/
theorem two_pow_eq_one_iff {r : ℕ} : 2 ^ r = 1 ↔ r = 0 := by
  constructor
  · intro h
    by_contra hr
    have hle : 2 ≤ 2 ^ r := by
      have hstep := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.pos_of_ne_zero hr)
      simpa using hstep
    omega
  · intro h
    rw [h]
    simp

/-- **`rank1` on the `IQP`-shaped subfamily is a support condition**: the cut is rank one iff no edge
of `E` crosses the cut. -/
theorem iqp_rank1_iff_noCrossing {n : ℕ} (E : Finset (Fin n × Fin n))
    (hE : ∀ i j, (i, j) ∈ E → (j, i) ∉ E) (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0)
    (L : List (Fin n × Matrix2)) (hL : ∀ p ∈ L, IsUnit p.2.det) (S : Finset (Fin n)) :
    cutRank (apply1qList L (czState E (productAmplitude f))) S = 1 ↔ NoCrossing E S := by
  rw [cutRank_fieldPhase_invariant E hE f hf L hL S, f2Rank_eq_graphCutRank,
    two_pow_eq_one_iff, graphCutRank_eq_zero_iff]

/-- **The verdict is independent of the field phases and of the single-qubit layers**: two
`IQP`-shaped states on the same graph `E` have the same cut rank (hence the same `rank1` verdict). -/
theorem iqp_rank1_phase_invariant {n : ℕ} (E : Finset (Fin n × Fin n))
    (hE : ∀ i j, (i, j) ∈ E → (j, i) ∉ E) (f f' : Fin n → Bool → ℂ)
    (hf : ∀ i b, f i b ≠ 0) (hf' : ∀ i b, f' i b ≠ 0)
    (L L' : List (Fin n × Matrix2)) (hL : ∀ p ∈ L, IsUnit p.2.det)
    (hL' : ∀ p ∈ L', IsUnit p.2.det) (S : Finset (Fin n)) :
    cutRank (apply1qList L (czState E (productAmplitude f))) S =
      cutRank (apply1qList L' (czState E (productAmplitude f'))) S := by
  rw [cutRank_fieldPhase_invariant E hE f hf L hL S,
    cutRank_fieldPhase_invariant E hE f' hf' L' hL' S]

/-- **The support check costs at most `n²` edge probes**: `E` is a set of pairs of sites. -/
theorem iqp_check_le_sq {n : ℕ} (E : Finset (Fin n × Fin n)) : E.card ≤ n * n := by
  have h := Finset.card_le_univ E
  simpa [Fintype.card_prod] using h

/-- **P23-C2, the summary**: on the `IQP`-shaped subfamily the `rank1` decision is a support check
(`iqp_rank1_iff_noCrossing`), its verdict does not depend on the field phases (`iqp_rank1_phase_invariant`),
and the check reads at most `n²` edges (`iqp_check_le_sq`) — so `rank1` is `P` while the amplitudes
are (externally cited) hard. -/
theorem iqp_summary {n : ℕ} (E : Finset (Fin n × Fin n))
    (hE : ∀ i j, (i, j) ∈ E → (j, i) ∉ E) (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0)
    (L : List (Fin n × Matrix2)) (hL : ∀ p ∈ L, IsUnit p.2.det) (S : Finset (Fin n)) :
    (cutRank (apply1qList L (czState E (productAmplitude f))) S = 1 ↔ NoCrossing E S) ∧
      E.card ≤ n * n :=
  ⟨iqp_rank1_iff_noCrossing E hE f hf L hL S, iqp_check_le_sq E⟩

end QuantumComplexityTheory.Shallow2DBoundary.IQPSubclassSummary
