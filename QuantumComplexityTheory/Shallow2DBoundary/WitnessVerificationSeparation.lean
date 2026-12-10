/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.MinorCriterion
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.62, the witness–verification separation for the rank-1 problem

Source: `RANK1-VERIFY-P23.md` (proposition P23-3). The no-side witness for `rank(B_S) ≥ 2` is a
**2 × 2 minor** that does not vanish (`P9.60`):
`∃ i j k l, M i j · M k l ≠ M i l · M k j`, where `M = B_S` is the cut matrix.

* The witness is **short**: a pair of two-site subsets `A ⊆ S`, `B ⊆ S^c`, i.e. two `n`-bit masks —
  `2n` bits in total (no amplitudes are part of the description).
* Its **verification** is not local: checking the minor means reading **4 entries of `B_S`**, and
  each of these entries is a **global amplitude** of the final state, not a marginal datum. This is
  the cost separation recorded in the source: short witness, but the four global amplitudes are
  exactly what the local-witness model cannot supply.

**What is formalised.** The witness criterion itself (from `P9.60`: rank at most one iff every
`2 × 2` minor vanishes, contrapositive to "a nonvanishing minor exists"), the description size
`2n` bits, and the verification cost: the witness is checked on exactly **4 matrix entries**, so
`4` amplitude queries (`minorEntries` has at most `4` elements).

**Not formalised.** The assertion that these four entries are not computable from local marginals
(the "global" part of the cost statement) is a modelling claim about the local-witness model, not an
inequality proved here; the cut matrix `B_S` itself comes from the circuit (`P9.60`'s setup).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.WitnessVerificationSeparation

open QuantumComplexityTheory.Shallow2DBoundary

/-- The `2 × 2` determinant at rows `i, k` and columns `j, l`. -/
def det2 {m n : Type*} (M : Matrix m n ℂ) (i k : m) (j l : n) : ℂ :=
  M i j * M k l - M i l * M k j

/-- The four matrix entries used to check the `(i, j), (k, l)` minor. -/
def minorEntries {m n : Type*} (M : Matrix m n ℂ) (i k : m) (j l : n) : List ℂ :=
  [M i j, M i l, M k j, M k l]

/-- The witness description: two `n`-bit masks, one for each side of the cut. -/
def witnessBits (n : ℕ) : ℕ := 2 * n

/-- **The witness exists iff the rank is at least 2**: the contrapositive of `P9.60`'s minor
criterion, so the no-side witness is exactly a nonvanishing `2 × 2` minor. -/
theorem exists_nonvanishing_minor_iff {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) :
    ¬ M.rank ≤ 1 ↔ ∃ i j k l, M i j * M k l ≠ M i l * M k j := by
  rw [rank_le_one_iff_minors]
  unfold AllTwoByTwoMinorsVanish
  push Not
  rfl

/-- **The witness is checked on exactly 4 matrix entries** — the four amplitudes of the minor. -/
theorem minorEntries_card_le {m n : Type*} (M : Matrix m n ℂ) (i k : m) (j l : n) :
    (minorEntries M i k j l).toFinset.card ≤ 4 := by
  have h := List.toFinset_card_le (minorEntries M i k j l)
  simpa [minorEntries] using h

/-- **A nonvanishing minor is a `4`-amplitude query**: the determinant is nonzero iff the four
entries do not satisfy the minor equation, so verification reads exactly the four amplitudes. -/
theorem det2_ne_zero_iff {m n : Type*} (M : Matrix m n ℂ) (i k : m) (j l : n) :
    det2 M i k j l ≠ 0 ↔ M i j * M k l ≠ M i l * M k j := by
  unfold det2
  constructor
  · intro h hEq
    exact h (sub_eq_zero.mpr hEq)
  · intro h hzero
    exact h (sub_eq_zero.mp hzero)

/-- **The description size is `2n` bits** (one `n`-bit mask per side). -/
theorem witnessBits_eq (n : ℕ) : witnessBits n = 2 * n := rfl

/-- **P9.62, the separation statement**: a rank-`≥ 2` instance has a `2n`-bit witness (a pair of
subsets), verified by querying exactly `4` global amplitudes (the matrix entries of a nonvanishing
`2 × 2` minor). -/
theorem witness_verification_separation {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (h : ¬ M.rank ≤ 1) :
    ∃ i j k l, det2 M i k j l ≠ 0 ∧ (minorEntries M i k j l).toFinset.card ≤ 4 := by
  obtain ⟨i, j, k, l, hne⟩ := (exists_nonvanishing_minor_iff M).mp h
  exact ⟨i, j, k, l, (det2_ne_zero_iff M i k j l).mpr hne, minorEntries_card_le M i k j l⟩

end QuantumComplexityTheory.Shallow2DBoundary.WitnessVerificationSeparation
