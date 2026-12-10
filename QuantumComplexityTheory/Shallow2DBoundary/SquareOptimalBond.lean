/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ClassLevelLowerBound
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.85, the square optimal bond `2^{Θ(√n)}`: the arithmetic of the two bounds

Source: `P26` §3.5 (inventory label P9.85). On an `s × s` square (`n = s²`) the cutwidth window
(`P9.59`, still open in this repository) reads `s/2 ≤ w ≤ s/2 + 2`. Chaining with the class-level
bound (`P9.84`):

* **lower bound** `χ_ε ≥ (1 − ε²)·2^{s/24}` — since `w ≥ s/2` gives `s/24 ≤ w/12`, and
  `P9.84` gives `χ_ε ≥ (1 − ε²)·2^{w/12}`;
* **upper bound** `χ_ε ≤ 2^{s/2 + 2}` — the bond dimension of the column MPS is `2^{O(w)} = 2^{s/2+2}`
  (cited: `P9.82`/`P9.56`'s cutwidth bound plus the graph-state rank formula).

So the optimal bond is `2^{Θ(s)} = 2^{Θ(√n)}`.

**What is formalised.** The arithmetic chain: `s ≤ 2w` ⇒ `s/24 ≤ w/12` (`div_le_pow_bound`),
the lower bound `square_lower` (from `P9.84`), and the sandwich form `square_sandwich` taking the
upper bound as a hypothesis.

**Not formalised.** The cutwidth window `s/2 ≤ w ≤ s/2+2` (`P9.59`, still not done) and the bond
upper bound `χ_ε ≤ 2^{s/2+2}` (the column-MPS/graph-state rank fact) are cited or taken as
hypotheses; only the arithmetic is formalised here.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.SquareOptimalBond

open QuantumComplexityTheory.Shallow2DBoundary.BellPairMember
open QuantumComplexityTheory.Shallow2DBoundary.ClassLevelLowerBound

/-- `s ≤ 2w` implies `s/24 ≤ w/12` (the exponent comparison behind the lower bound). -/
lemma div_le_div_of_two_mul {s w : ℕ} (h : s ≤ 2 * w) : s / 24 ≤ w / 12 := by
  omega

/-- **The exponent comparison**: `2^{s/24} ≤ 2^{w/12}` for `s ≤ 2w`. -/
lemma pow_div_le {s w : ℕ} (h : s ≤ 2 * w) : (2 : ℝ) ^ (s / 24) ≤ (2 : ℝ) ^ (w / 12) :=
  pow_le_pow_right₀ (by norm_num) (div_le_div_of_two_mul h)

/-- **The square lower bound**: for `s ≤ 2w` and `w ≤ 12t` (the cutwidth window and the induced
matching), `χ_ε ≥ (1 − ε²)·2^{s/24}` — the `2^{√n/24}` lower bound of the source. -/
theorem square_lower (s w t : ℕ) (ε : ℝ) (hs : s ≤ 2 * w) (hw : w ≤ 12 * t) (hε : ε ^ 2 ≤ 1) :
    (1 - ε ^ 2) * (2 : ℝ) ^ (s / 24) ≤ (ChiEps t ε : ℝ) := by
  have hpow : (2 : ℝ) ^ (s / 24) ≤ (2 : ℝ) ^ (w / 12) := pow_div_le hs
  have hnonneg : (0 : ℝ) ≤ 1 - ε ^ 2 := by linarith
  calc (1 - ε ^ 2) * (2 : ℝ) ^ (s / 24) ≤ (1 - ε ^ 2) * (2 : ℝ) ^ (w / 12) :=
        mul_le_mul_of_nonneg_left hpow hnonneg
    _ ≤ (ChiEps t ε : ℝ) := class_level_bound w t ε hw hε

/-- **The sandwich**: with the cutwidth window (`s ≤ 2w`, `w ≤ 12t`) giving the lower bound and the
column-MPS bond bound `χ_ε ≤ 2^{s/2+2}` (taken as a hypothesis, cited from `P9.59`/`P9.56` and the
graph-state rank formula), the square's `ε`-truncated rank is sandwiched:
`(1 − ε²)·2^{s/24} ≤ χ_ε ≤ 2^{s/2+2}` — i.e. the optimal bond is `2^{Θ(s)} = 2^{Θ(√n)}`. -/
theorem square_sandwich (s w t : ℕ) (ε : ℝ) (hs : s ≤ 2 * w) (hw : w ≤ 12 * t) (hε : ε ^ 2 ≤ 1)
    (hup : (ChiEps t ε : ℝ) ≤ (2 : ℝ) ^ (s / 2 + 2)) :
    (1 - ε ^ 2) * (2 : ℝ) ^ (s / 24) ≤ (ChiEps t ε : ℝ) ∧
      (ChiEps t ε : ℝ) ≤ (2 : ℝ) ^ (s / 2 + 2) :=
  ⟨square_lower s w t ε hs hw hε, hup⟩

/-- **P9.85, the summary**: the square's class-level bond is `2^{Θ(s)}` — the lower side
`(1 − ε²)·2^{s/24} ≤ χ_ε` is proved from `P9.84` + the cutwidth window exponent comparison
(`square_lower`), and the upper side `χ_ε ≤ 2^{s/2+2}` is cited (column MPS). -/
theorem square_optimal_bond_summary (s w t : ℕ) (ε : ℝ) (hs : s ≤ 2 * w) (hw : w ≤ 12 * t)
    (hε : ε ^ 2 ≤ 1) (hup : (ChiEps t ε : ℝ) ≤ (2 : ℝ) ^ (s / 2 + 2)) :
    (1 - ε ^ 2) * (2 : ℝ) ^ (s / 24) ≤ (ChiEps t ε : ℝ) ∧
      (ChiEps t ε : ℝ) ≤ (2 : ℝ) ^ (s / 2 + 2) :=
  square_sandwich s w t ε hs hw hε hup

end QuantumComplexityTheory.Shallow2DBoundary.SquareOptimalBond
