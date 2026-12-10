/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# C9.14, bounded width implies polynomial: the cost arithmetic

Source: `P9` corollary 3.1 (inventory label C9.14, conditional on the `A9.13` sketch / algorithm 3).
If the interface width of the decision problem is `w`, the bounded-width algorithm costs at most
`poly(n) · 2^{O(w)}` operations (for a fixed polynomial degree; here `(n+1)^2 · 2^w`). Then:

* `w = O(log n)` — i.e. `2^w ≤ n^c` — gives a **polynomial** cost `(n+1)^2 · n^c`
  (`widthCost_le_poly_of_pow`);
* `w = O(1)` — i.e. `w ≤ K` — gives `(n+1)^2 · 2^K = O(poly n)` with a constant factor
  (`widthCost_le_const`);
* the `log` form `w ≤ c · log₂ n` implies `2^w ≤ n^c` (`two_pow_le_pow_of_log`), so the two
  polynomial statements are the same family.
* At the top level: the cost is `poly(n) · 2^w`, so a constant bound on `w` makes it polynomial.

**What is formalised.** The cost bound `widthCost` and the three implications; the `A9.13` algorithm
itself is **not** formalised (it is a sketch in the source), so the cost bound is taken as the
hypothesis and this module records the arithmetic that turns it into a polynomial statement.

**Not formalised.** The `A9.13` bounded-width algorithm (deterministic cost model), hence the
conditional nature of the source's corollary; no circuit model is built here.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.BoundedWidthPoly

/-- The cost of the bounded-width algorithm as a function of `n` and the interface width `w`:
`(n+1)^2 · 2^w` (a fixed polynomial degree in `n` times the `2^{O(w)}` factor). -/
def widthCost (n w : ℕ) : ℕ := (n + 1) ^ 2 * 2 ^ w

/-- **A log-width bound gives a power-of-`n` factor**: `w ≤ c · log₂ n` implies `2^w ≤ n^c`. -/
theorem two_pow_le_pow_of_log {n w c : ℕ} (hn : n ≠ 0) (hw : w ≤ c * Nat.log 2 n) :
    2 ^ w ≤ n ^ c := by
  have h2 : (2 : ℕ) ^ w ≤ 2 ^ (c * Nat.log 2 n) :=
    Nat.pow_le_pow_right (by norm_num) hw
  have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
  calc 2 ^ w ≤ 2 ^ (c * Nat.log 2 n) := h2
    _ = (2 ^ Nat.log 2 n) ^ c := by rw [Nat.mul_comm c (Nat.log 2 n), ← Nat.pow_mul]
    _ ≤ n ^ c := Nat.pow_le_pow_left hlog c

/-- **Log width ⇒ polynomial cost**: `w ≤ c · log₂ n` gives `widthCost n w ≤ (n+1)^2 · n^c`. -/
theorem widthCost_le_poly_of_log {n w c : ℕ} (hn : n ≠ 0) (hw : w ≤ c * Nat.log 2 n) :
    widthCost n w ≤ (n + 1) ^ 2 * n ^ c := by
  unfold widthCost
  exact Nat.mul_le_mul_left _ (two_pow_le_pow_of_log hn hw)

/-- **An explicit `2^w ≤ n^c` bound ⇒ polynomial cost.** -/
theorem widthCost_le_poly_of_pow {n w c : ℕ} (hw : 2 ^ w ≤ n ^ c) :
    widthCost n w ≤ (n + 1) ^ 2 * n ^ c := by
  unfold widthCost
  exact Nat.mul_le_mul_left _ hw

/-- **Constant width ⇒ `O(poly n)` with a constant factor**: `w ≤ K` gives
`widthCost n w ≤ (n+1)^2 · 2^K`. -/
theorem widthCost_le_const {n w K : ℕ} (hw : w ≤ K) :
    widthCost n w ≤ (n + 1) ^ 2 * 2 ^ K := by
  unfold widthCost
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hw)

/-- **C9.14, the summary**: the bounded-width cost is `poly(n) · 2^w`; a log-width bound makes it a
polynomial (`widthCost_le_poly_of_log`), a constant bound makes it `O(poly n)`
(`widthCost_le_const`), and the `log` bound implies the `2^w ≤ n^c` form
(`two_pow_le_pow_of_log`). The `A9.13` algorithm itself is not formalised. -/
theorem bounded_width_poly_summary {n w c K : ℕ} (hn : n ≠ 0) (hlog : w ≤ c * Nat.log 2 n)
    (hK : w ≤ K) :
    widthCost n w ≤ (n + 1) ^ 2 * n ^ c ∧ widthCost n w ≤ (n + 1) ^ 2 * 2 ^ K ∧ 2 ^ w ≤ n ^ c :=
  ⟨widthCost_le_poly_of_log hn hlog, widthCost_le_const hK, two_pow_le_pow_of_log hn hlog⟩

end QuantumComplexityTheory.Shallow2DBoundary.BoundedWidthPoly
