/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# C9.38, polynomial strong simulation of `V_even` (per-site conditional sampling)

Source: `DECIDE-COMPLEXITY-P18.md` §2.2 (corollary 2.2). By the constant-bond MPS of `V_even`
(`L9.12`, `ColumnMPS.lean`: `χ ≤ 4`, the strip boundary bond stays `4` across the whole grid),
the final state is classically strongly simulable:

* any amplitude by contracting the MPS: `O(n)` time;
* one sample by per-site conditional sampling: `O(n)` time;
* the full distribution by sampling `n` times (the strips are independent): `O(n²)` time.

**What is formalised.** The cost bookkeeping: with bond `χ` one contraction step costs `χ²`
operations, there are `n` steps, so an amplitude/sample costs `n·χ²` — for the constant `χ = 4` this
is `16n = O(n)`; `n` samples give `O(n²)`; and for general bond `χ` the cost is `poly(χ)·n`.

**Not formalised.** The MPS representation itself (`L9.12`, already complete) and the contraction /
sampling algorithms are not implemented (no algorithm model); this module verifies the arithmetic of
the cost statement.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.EvenPolySimulation

/-- The `V_even` bond (`L9.12`): the strip MPS has `χ ≤ 4`. -/
def bondD : ℕ := 4

/-- The cost of one contraction step: `χ²` operations. -/
def stepCost (χ : ℕ) : ℕ := χ ^ 2

/-- The cost of computing one amplitude (or one sample) by an `n`-step contraction. -/
def amplitudeCost (χ n : ℕ) : ℕ := (n + 1) * stepCost χ

/-- The cost of sampling the full distribution: `n` independent samples. -/
def fullSampleCost (χ n : ℕ) : ℕ := (n + 1) * amplitudeCost χ n

/-- **One amplitude costs `(n+1)·χ²`**, i.e. `poly(χ)·n`. -/
theorem amplitudeCost_eq (χ n : ℕ) : amplitudeCost χ n = (n + 1) * χ ^ 2 := rfl

/-- **`V_even` amplitudes cost at most `16(n+1) = O(n)`.** -/
theorem amplitudeCost_even (n : ℕ) : amplitudeCost bondD n ≤ 16 * (n + 1) := by
  unfold amplitudeCost stepCost bondD
  exact le_of_eq (by ring)

/-- **One sample of `V_even` costs `O(n)`.** -/
theorem sampleCost_even (n : ℕ) : amplitudeCost bondD n ≤ 16 * (n + 1) := amplitudeCost_even n

/-- **The full distribution of `V_even` costs `O(n²)`**: `16(n+1)²`. -/
theorem fullSampleCost_even (n : ℕ) : fullSampleCost bondD n = 16 * (n + 1) ^ 2 := by
  unfold fullSampleCost amplitudeCost stepCost bondD
  ring

/-- **The full distribution is at most `16(n+1)²`.** -/
theorem fullSampleCost_even_le (n : ℕ) : fullSampleCost bondD n ≤ 16 * (n + 1) ^ 2 :=
  le_of_eq (fullSampleCost_even n)

/-- **General bond**: the cost is `poly(χ)·n`; with `χ² ≤ C` it is at most `C(n+1)`. -/
theorem amplitudeCost_le_of_bound {χ n C : ℕ} (h : stepCost χ ≤ C) :
    amplitudeCost χ n ≤ C * (n + 1) := by
  unfold amplitudeCost
  calc (n + 1) * stepCost χ ≤ (n + 1) * C := Nat.mul_le_mul_left _ h
    _ = C * (n + 1) := by ring

end QuantumComplexityTheory.Shallow2DBoundary.EvenPolySimulation
