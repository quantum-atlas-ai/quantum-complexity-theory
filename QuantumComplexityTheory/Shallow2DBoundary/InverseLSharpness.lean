/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.WidthAccounting

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.100, `1/l` is a counting identity and the constant cannot be improved

Source: `DELTA2D-P25.md` §9.35.4 (proposition P9.100, source label P29-2a). Take `C` in the columns
`0, 2l, 4l, …` (one column each) and `A` in the columns `l, 3l, 5l, …` (one column each), for `l ≥ 2`.
Then every gap containing an `A` column has width exactly `2l - 1`, and (9.67) is an equality:

  `W = 2 l K + 1`,  `k_C = K + 1`,  `g_int = K`,  `g_end = 0`,
  `(2 l - 1) g_int + l g_end + k_C = 2 l K + 1 = W`,

so also `2 g_int + g_end = (W - 1)/l = 2K`: the conclusion of `P9.98` is attained, not just
approximately. Consequently no bound of the shape `2 g_int + g_end ≤ c (W - 1)/l` with `c < 1` can
hold for this geometry — a proof that only uses the bond `D` and the Chebyshev distance cannot improve
the `1/l` in `δ_* = O(n/l)`.

The arithmetic is formalised on the abstract gap/segment data of `WidthAccounting`; the identification
with the actual columns is the checker's job.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.InverseLSharpness

open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.WidthAccounting
open scoped BigOperators
noncomputable section

/-! ## 1. The block-alternation data -/

/-- The internal gaps of the block alternation: `K` gaps, each containing an `A` column, each of width
`2 l - 1`. -/
def altGaps (l K : ℕ) : List GapInfo := List.replicate K ⟨1, 2 * l - 1⟩

/-- The segment lengths of the block alternation: `K + 1` segments of width `1`. -/
def altSegLen (K : ℕ) : List ℕ := List.replicate (K + 1) 1

/-- **The number of `A`-gaps of the construction is `K`.** -/
theorem altGaps_intCount (l K : ℕ) : intCount (altGaps l K) = K := by
  simp [altGaps, intCount]

/-- **The total width of the internal gaps is `K (2 l - 1)`.** -/
theorem altGaps_widthSum (l K : ℕ) : gapWidthSum (altGaps l K) = K * (2 * l - 1) := by
  simp [altGaps, gapWidthSum]

/-- **The total segment width is `K + 1`.** -/
theorem altSegLen_sum (K : ℕ) : (altSegLen K).sum = K + 1 := by
  simp [altSegLen]

/-- **The length of the segment list is `K + 1`.** -/
theorem altSegLen_length (K : ℕ) : (altSegLen K).length = K + 1 := by
  simp [altSegLen]

/-- **The length of the internal gap list is `K`.** -/
theorem altGaps_length (l K : ℕ) : (altGaps l K).length = K := by
  simp [altGaps]

/-! ## 2. The width accounting is an equality -/

/-- **P9.100, the counting identity**: with `W = 2 l K + 1` and the block-alternation data, the width
accounting (9.67) is an equality. -/
theorem alternation_accounting_eq (l K : ℕ) (hl : 2 ≤ l) :
    (2 * l - 1) * intCount (altGaps l K) + l * (0 + 0) + (K + 1) = 2 * l * K + 1 := by
  rw [altGaps_intCount]
  have h1 : 1 ≤ 2 * l := by omega
  have h2 : (2 * l - 1) * K + K = 2 * l * K := by
    rw [show (2 * l - 1) * K + K = (2 * l - 1) * K + 1 * K by ring,
      ← Nat.add_mul, Nat.sub_add_cancel h1]
  simp only [Nat.mul_zero, Nat.add_zero]
  omega

/-- **P9.100, the final bound is attained**: `2 g_int + g_end = (W - 1)/l` for `W = 2 l K + 1`, i.e.
`2 K = (2 l K)/l`. -/
theorem alternation_bound_eq {l K : ℕ} (hl : 0 < l) :
    2 * intCount (altGaps l K) + 0 + 0 = (2 * l * K + 1 - 1) / l := by
  rw [altGaps_intCount]
  have hW : 2 * l * K + 1 - 1 = 2 * l * K := by omega
  have hdiv : 2 * l * K / l = 2 * K := by
    rw [show 2 * l * K = l * (2 * K) by ring]
    exact Nat.mul_div_cancel_left _ hl
  rw [hW, hdiv]
  ring

/-- **P9.100, sharpness**: no bound of the shape `2 g_int + g_end ≤ c (W - 1)/l` with `c < 1` holds for
the block alternation, for `K ≥ 1`. Any proof that only uses the bond and the Chebyshev distance cannot
improve the `1/l`. -/
theorem no_sharpening {l K : ℕ} (hl : 0 < l) (hK : 1 ≤ K) {c : ℚ} (hc : c < 1) :
    ¬ (2 * (intCount (altGaps l K) : ℚ)
        ≤ c * (((2 * l * K + 1 - 1) / l : ℕ) : ℚ)) := by
  intro h
  have hW : 2 * l * K + 1 - 1 = 2 * l * K := by omega
  have hdiv : 2 * l * K / l = 2 * K := by
    rw [show 2 * l * K = l * (2 * K) by ring]
    exact Nat.mul_div_cancel_left _ hl
  rw [hW, hdiv] at h
  have hcount : (intCount (altGaps l K) : ℚ) = (K : ℚ) := by
    rw [altGaps_intCount]
  rw [hcount] at h
  push_cast at h
  have hKpos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : 0 < K)
  have hlt : c * (2 * (K : ℚ)) < 2 * (K : ℚ) := by nlinarith
  linarith

end

end QuantumComplexityTheory.Shallow2DBoundary.InverseLSharpness
