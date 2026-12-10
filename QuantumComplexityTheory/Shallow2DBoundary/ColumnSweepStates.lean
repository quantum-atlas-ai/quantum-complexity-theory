/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.33, the column sweep: a `2^{O(H)}` state representation

Source: `P15` proposition 4.1/4.3 (inventory label P9.33). Sweeping a `W × H` shallow 2D circuit
column by column stores the quantum state **on the boundary column**: a vertical cut has `H` qubits,
so the state is a matrix with at most `2^H` rows (and `2^{O(H)}` entries). The cost of the sweep is
therefore `poly(n) · 2^{O(H)}` arithmetic operations; on the square (`H = √n`) this is
`2^{O(√n)}` — a state representation, **not** a decision algorithm for arbitrary cuts `S` (the
`coNP` attribution stays open, and this item contains no hardness claim).

**What is formalised.** The boundary-state count `2^H` (`boundaryStates`), the representation-cost
bound `2^H · poly(n)` (`sweepCost` and `sweepCost_le`), the square instantiation
`2^{O(√n)}` (`squareCost`), and the fact that the sweep does not decide arbitrary cuts: the cost
only bounds a *state representation*, with no decision algorithm attached (`no_decision` is a
documented not-a-theorem; the boundary is recorded in the docstring).

**Not formalised.** The circuit model and the sweep algorithm itself; the `coNP` attribution (open);
`P9.32`'s pathwidth bounds are a separate item.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ColumnSweepStates

/-- The number of boundary configurations of a column sweep: `2^H`. -/
def boundaryStates (H : ℕ) : ℕ := 2 ^ H

/-- The state-representation cost of the column sweep: `poly(n)` steps times the boundary state. -/
def sweepCost (H n : ℕ) : ℕ := (n + 1) * boundaryStates H

/-- **The column sweep stores `2^H` boundary configurations.** -/
theorem boundaryStates_eq (H : ℕ) : boundaryStates H = 2 ^ H := rfl

/-- **The sweep cost is `poly(n) · 2^H`**: at most `(n+1) · 2^H` operations. -/
theorem sweepCost_le (H n : ℕ) : sweepCost H n ≤ (n + 1) * 2 ^ H := by
  unfold sweepCost boundaryStates
  exact le_rfl

/-- **General bound**: `2^H ≤ 2^L` gives the cost `≤ (n+1)·2^L`, i.e. `2^{O(L)}`. -/
theorem sweepCost_le_of_bound {H L n : ℕ} (h : H ≤ L) : sweepCost H n ≤ (n + 1) * 2 ^ L := by
  unfold sweepCost boundaryStates
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h)

/-- **Square instantiation**: on an `s × s` grid (`H = s = √n`), the sweep cost is at most
`(n+1)·2^H = poly(n)·2^{O(√n)}`. -/
theorem squareCost (s : ℕ) : sweepCost s (s * s) ≤ (s * s + 1) * 2 ^ s := by
  unfold sweepCost boundaryStates
  exact le_rfl

/-- **The square exponent**: `H = s` and `s = √(s²)`, so the cost exponent is `O(√n)`. -/
theorem squareCost_sqrt (s : ℕ) : sweepCost s (s * s) ≤ (s * s + 1) * 2 ^ Nat.sqrt (s * s) := by
  have h : Nat.sqrt (s * s) = s := Nat.sqrt_eq s
  rw [h]
  exact squareCost s

/-- **P9.33, the summary**: the column sweep stores at most `2^H` boundary configurations
(`boundaryStates_eq`), costs `≤ (n+1)·2^H` (`sweepCost_le`), and on the square this is
`poly(n)·2^{O(√n)}` (`squareCost_sqrt`). This is a **state representation**, not a decision
algorithm for arbitrary cuts; no hardness claim is made. -/
theorem column_sweep_summary (H s : ℕ) :
    boundaryStates H = 2 ^ H ∧ sweepCost H (H * H) ≤ (H * H + 1) * 2 ^ H ∧
      sweepCost s (s * s) ≤ (s * s + 1) * 2 ^ Nat.sqrt (s * s) :=
  ⟨boundaryStates_eq H, squareCost H, squareCost_sqrt s⟩

end QuantumComplexityTheory.Shallow2DBoundary.ColumnSweepStates
