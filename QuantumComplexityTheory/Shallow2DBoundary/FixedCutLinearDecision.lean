/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# T9.3, a linear-time fixed-cut `rank1` decision

Source: `DECISION-COMPLEXITY-P5.md` (theorem 2, algorithm A9.3; v20 §5). For the standard `κ = 1`
fixed cut the `rank1` decision replays the circuit block by block (`C9.2`, the per-block rank-1
criterion; `L9.3`/`L9.4` supply the blocks) and uses the local angle `β_θ` (`P4.1`):

* there are `O(n)` blocks and each block test is a **constant-size** `2 × 2` computation, so the
  total work is `O(n)` arithmetic operations;
* the extra memory is **constant**: the replay keeps only the current block's `2 × 2` matrix, so
  `O(1)` space, independent of `n`.

**What is formalised.** The arithmetic-operation accounting: with block size `κ` a block test costs
`κ²` operations, so `n` blocks cost `n·κ²`; for the standard cut `κ = 1` this is `n` operations
(`O(n)` time), and the extra space is `κ² = 1`, i.e. a constant independent of `n` (`O(1)` space).

**Not formalised.** The per-block rank-1 criterion itself is `C9.2` and the block decomposition is
`L9.3`/`L9.4` (all already complete); the replay algorithm is not implemented (no algorithm model).
This module checks the cost statement.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.FixedCutLinearDecision

/-- The standard fixed cut has block size `κ = 1`. -/
def kappa : ℕ := 1

/-- The cost of one block test: `κ²` arithmetic operations (`2 × 2` matrix for `κ = 1`). -/
def blockWork (κ : ℕ) : ℕ := κ ^ 2

/-- The extra memory used by the block replay: one block matrix, `κ²` entries. -/
def extraSpace (κ : ℕ) : ℕ := κ ^ 2

/-- The total time: `n` block tests, each `blockWork κ`. -/
def timeCost (κ n : ℕ) : ℕ := n * blockWork κ

/-- **Standard cut (`κ = 1`): `n` arithmetic operations**, i.e. `O(n)` time. -/
theorem timeCost_standard (n : ℕ) : timeCost kappa n = n := by
  unfold timeCost blockWork kappa
  ring

/-- **Standard cut: `O(1)` extra space** — the replay keeps one `2 × 2` block, independent of `n`. -/
theorem extraSpace_standard : extraSpace kappa = 1 := by
  unfold extraSpace kappa
  ring

/-- **The extra space does not depend on `n`**: it is the same constant `κ²`. -/
theorem extraSpace_const (κ : ℕ) : extraSpace κ = κ ^ 2 := rfl

/-- **General block size**: the time is `n·κ²`, i.e. `poly(n)` for constant `κ`. -/
theorem timeCost_general (κ n : ℕ) : timeCost κ n = n * κ ^ 2 := rfl

/-- **Linear time for a bounded block**: if `κ² ≤ C` then the time is at most `C·n`. -/
theorem timeCost_le_of_bound {κ n C : ℕ} (h : blockWork κ ≤ C) : timeCost κ n ≤ C * n := by
  unfold timeCost
  calc n * blockWork κ ≤ n * C := Nat.mul_le_mul_left _ h
    _ = C * n := by ring

end QuantumComplexityTheory.Shallow2DBoundary.FixedCutLinearDecision
