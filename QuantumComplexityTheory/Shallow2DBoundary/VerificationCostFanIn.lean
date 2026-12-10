/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.WitnessVerificationSeparation
import QuantumComplexityTheory.Shallow2DBoundary.ShortDescription
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P38-10, verification cost and fan-in

Source: `VALT-CLOSURE-P38.md` proposition P38-10 (with the R428-M3 correction). The `2 × 2`-minor
witness for `rank ≥ 2` (`P9.62`) has

* **verification cost**: it is checked on exactly `4` matrix entries, and each entry is a **global
  amplitude** — so a verifier needs four global amplitudes, not local data;
* **fan-in**: in a depth-3 circuit a site's backward cone grows at most by a factor `2` per layer
  (`P9.88`), so a witness of size `|A|` only involves at most `2^3 |A| = 8|A|` input sites; the
  four amplitudes are therefore evaluated from `O(|A|)` qubits, not from the whole register.

**What is formalised.** The two quantitative halves: the minor is checked on at most `4` entries
(`minorEntries_card_le`, from `P9.62`), the `CZ` layer count is `3` so the cone bound is
`8·|A|` (`card_coneFrom_le_pow`, from `P9.88`), and their conjunction.

**Not formalised.** The `coNP` attribution is **not** established (R428-M3 correction); the
global-amplitude claim is the modelling statement of `P9.62` (that the four entries are amplitudes of
the final state), and the `P38-9` empty-interior statement (a separate item) is not needed here.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.VerificationCostFanIn

open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.ShortDescription
open QuantumComplexityTheory.Shallow2DBoundary.WitnessVerificationSeparation

/-- **The fan-in bound**: in a depth-`d` circuit (matching layers), the backward cone of a witness of
size `|A|` has at most `2^d |A|` sites; for the depth-3 class this is `8|A|`. -/
theorem cone_le_eight_mul {N : ℕ} (ls : List (Finset (Fin N × Fin N))) (S : Finset (Fin N))
    (hm : ∀ E ∈ ls, ∀ s : Fin N, (E.filter (fun e => e.1 = s ∨ e.2 = s)).card ≤ 1)
    (hlen : ls.length = 3) :
    (coneFrom S ls).card ≤ 8 * S.card := by
  have h := card_coneFrom_le_pow ls hm S
  rw [hlen] at h
  norm_num at h
  exact h

/-- **The verification cost**: the `2 × 2`-minor witness is checked on **4** matrix entries (the
global amplitudes), from `P9.62`. -/
theorem verify_cost_four {m n : Type*} (M : Matrix m n ℂ) (i k : m) (j l : n) :
    (minorEntries M i k j l).toFinset.card ≤ 4 :=
  minorEntries_card_le M i k j l

/-- **P38-10, the summary**: a `rank ≥ 2` instance has a `2 × 2`-minor witness checked on at most
`4` global amplitudes (`verify_cost_four`), and in the depth-3 class the witness only involves at
most `8|A|` input sites (`cone_le_eight_mul`) — polynomial fan-in, but a constant number of global
amplitudes. The `coNP` attribution is **not** established. -/
theorem p38_10_summary {N : ℕ} (ls : List (Finset (Fin N × Fin N))) (S : Finset (Fin N))
    (hm : ∀ E ∈ ls, ∀ s : Fin N, (E.filter (fun e => e.1 = s ∨ e.2 = s)).card ≤ 1)
    (hlen : ls.length = 3) {m n : Type*} (M : Matrix m n ℂ) (i k : m) (j l : n) :
    (coneFrom S ls).card ≤ 8 * S.card ∧ (minorEntries M i k j l).toFinset.card ≤ 4 :=
  ⟨cone_le_eight_mul ls S hm hlen, verify_cost_four M i k j l⟩

end QuantumComplexityTheory.Shallow2DBoundary.VerificationCostFanIn
