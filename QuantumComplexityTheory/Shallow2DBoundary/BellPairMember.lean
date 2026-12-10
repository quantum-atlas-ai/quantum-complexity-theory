/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.83, Bell-pair members: the truncated-rank lower bound `χ_ε ≥ (1−ε²)2^t`

Source: `VALT-CLASS-P34.md` / `P26` §3.2 (inventory label P9.83). For a Bell-pair member
(`G_alt[X] = M`, `t` Bell pairs across the cut) the Schmidt coefficients across the cut are all
equal: `λ_i² = 2^{-t}` for `2^t` indices. The `ε`-truncated Schmidt rank `χ_ε` keeps the first `χ`
coefficients, and the discarded weight is

`Σ_{i>χ} λ_i² = (2^t − χ)·2^{-t}`

(the number of discarded indices times the common weight `2^{-t}`). Hence `χ_ε` is the least `χ` with
`(2^t − χ)·2^{-t} ≤ ε²`, and therefore

`χ_ε ≥ (1 − ε²)·2^t`.

**What is formalised.** The truncation arithmetic: `discardWeight`, the least `χ` (`ChiEps`), and the
lower bound `chiEps_bound`; also `chiEps_spec` (the defining inequality) and `chiEps_le`
(`χ_ε ≤ 2^t`).

**Not formalised.** That a Bell-pair member has all `2^t` Schmidt coefficients equal: this is the
graph-state/matching identification (`G_alt[X] = M`, `P9.82`'s induced matching), cited from the
source, not re-derived here. Only the truncation arithmetic is formalised.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.BellPairMember

/-- The discarded weight of the `ε`-truncated Schmidt rank `χ` for `2^t` equal Schmidt coefficients
`λ_i² = 2^{-t}`: `(2^t − χ)·2^{-t}`. -/
noncomputable def discardWeight (t χ : ℕ) : ℝ :=
  ((2 ^ t - χ : ℕ) : ℝ) * (1 / (2 ^ t : ℝ))

/-- The truncation criterion is satisfiable: `χ = 2^t` discards nothing. -/
theorem discardWeight_satisfiable (t : ℕ) (ε : ℝ) : ∃ χ : ℕ, discardWeight t χ ≤ ε ^ 2 :=
  ⟨2 ^ t, by simp [discardWeight]; positivity⟩

/-- The `ε`-truncated Schmidt rank: the least `χ` whose discarded weight is at most `ε²`. -/
noncomputable def ChiEps (t : ℕ) (ε : ℝ) : ℕ :=
  Nat.find (discardWeight_satisfiable t ε)

/-- The defining inequality: the discarded weight at `χ_ε` is at most `ε²`. -/
theorem chiEps_spec (t : ℕ) (ε : ℝ) : discardWeight t (ChiEps t ε) ≤ ε ^ 2 :=
  Nat.find_spec (discardWeight_satisfiable t ε)

/-- **`χ_ε ≤ 2^t`**: the full rank already discards nothing. -/
theorem chiEps_le (t : ℕ) (ε : ℝ) : ChiEps t ε ≤ 2 ^ t := by
  unfold ChiEps
  exact Nat.find_min' (discardWeight_satisfiable t ε) (by simp [discardWeight]; positivity)

/-- **P9.83, the truncated-rank bound**: for `ε² ≤ 1`,
`χ_ε ≥ (1 − ε²)·2^t` — the Bell-pair member needs at least that large a bond dimension. -/
theorem chiEps_bound (t : ℕ) (ε : ℝ) :
    (1 - ε ^ 2) * (2 ^ t : ℝ) ≤ (ChiEps t ε : ℝ) := by
  have hspec : discardWeight t (ChiEps t ε) ≤ ε ^ 2 := chiEps_spec t ε
  have hle : ChiEps t ε ≤ 2 ^ t := chiEps_le t ε
  have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hspec' : ((2 : ℝ) ^ t - (ChiEps t ε : ℝ)) * (1 / (2 : ℝ) ^ t) ≤ ε ^ 2 := by
    have hcast : (2 ^ t : ℝ) = (2 : ℝ) ^ t := by rfl
    simpa [discardWeight, Nat.cast_sub hle, hcast] using hspec
  have hmul : (2 : ℝ) ^ t - (ChiEps t ε : ℝ) ≤ ε ^ 2 * (2 : ℝ) ^ t := by
    have h := mul_le_mul_of_nonneg_right hspec' hpos.le
    have h2 : ((2 : ℝ) ^ t - (ChiEps t ε : ℝ)) * ((2 : ℝ) ^ t)⁻¹ * (2 : ℝ) ^ t
        = (2 : ℝ) ^ t - (ChiEps t ε : ℝ) := by
      rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
    rw [div_eq_mul_inv] at h
    simp only [one_mul] at h
    rwa [h2] at h
  have hgoal : (1 - ε ^ 2) * (2 : ℝ) ^ t ≤ (ChiEps t ε : ℝ) := by nlinarith [hmul]
  have hcast : (2 ^ t : ℝ) = (2 : ℝ) ^ t := by rfl
  rwa [hcast]

/-- **P9.83, the summary**: the `ε`-truncated rank of a Bell-pair member (all `2^t` Schmidt weights
equal to `2^{-t}`) satisfies `(1 − ε²)·2^t ≤ χ_ε ≤ 2^t` (`chiEps_bound`, `chiEps_le`), and `χ_ε` is
characterised by the truncated weight criterion (`chiEps_spec`). -/
theorem bell_pair_summary (t : ℕ) (ε : ℝ) :
    discardWeight t (ChiEps t ε) ≤ ε ^ 2 ∧
      (1 - ε ^ 2) * (2 ^ t : ℝ) ≤ (ChiEps t ε : ℝ) :=
  ⟨chiEps_spec t ε, chiEps_bound t ε⟩

end QuantumComplexityTheory.Shallow2DBoundary.BellPairMember
