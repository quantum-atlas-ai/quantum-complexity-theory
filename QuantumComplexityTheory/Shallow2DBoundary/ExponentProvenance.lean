/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P12-7, where the `2^{O(√n)}` exponent comes from

Source: `PAPER-STRUCTURED-v18.md` §9.21.2 (proposition P12-7). An accounting of the exponent in the
square-grid decision bound `C9.20 = 2^{O(√n)}`:

* the exponent comes **only** from the strip width `W = s`: a dense strip simulation has state size
  `2^{2W}`, so at `W = Θ(√n)` (the square) the exponent is `2W = Θ(√n)`;
* it becomes **polynomial** in two separate ways: either `W = O(log n)` (thin strips, dense
  simulation), or a **constant bond** `D` with the arbitrary-reorder criterion (enumerate the
  polynomial-many cuts, verify each within polynomial cost).

**What is formalised.** The arithmetic bookkeeping: `stripExponent W = 2W` and the square identity
`2W = 2√n`; the thin-strip polynomial bound `2^{2W} ≤ 4n²` when `2^W ≤ 2n`; and the constant-bond
polynomial cost `(n+1)^k · (n+1)^C = (n+1)^{k+C}` for polynomially many cuts and per-cut cost.

**Not formalised.** Which criterion is run (the reorder/cone verification itself) is not implemented:
this item is a provenance accounting, not an algorithm; `C9.20` supplies the decision bound this
accounting explains.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ExponentProvenance

/-- The exponent of the dense state size of one strip of width `W`: `2W` (two rows). -/
def stripExponent (W : ℕ) : ℕ := 2 * W

/-- The dense state size of one strip. -/
def denseStateSize (W : ℕ) : ℕ := 2 ^ stripExponent W

/-- **The exponent at the square is `2√n`.** With `n = s²` the strip width is `s = √n`, so the
dense exponent is `2s = 2√n`. -/
theorem square_exponent (s : ℕ) : stripExponent s = 2 * Nat.sqrt (s * s) := by
  unfold stripExponent
  rw [Nat.sqrt_eq s]

/-- The square dense state size is `2^{2√n}`. -/
theorem square_denseStateSize (s : ℕ) :
    denseStateSize s = 2 ^ (2 * Nat.sqrt (s * s)) := by
  unfold denseStateSize
  rw [square_exponent]

/-- **Thin strips are polynomial**: if `2^W ≤ 2n` (i.e. `W = O(log n)`), the dense state size is at
most `4n²`. -/
theorem thin_denseStateSize_poly (W n : ℕ) (h : 2 ^ W ≤ 2 * n) :
    denseStateSize W ≤ 4 * n ^ 2 := by
  unfold denseStateSize stripExponent
  have h2 : 2 ^ (2 * W) = (2 ^ W) ^ 2 := by
    rw [Nat.mul_comm, ← Nat.pow_mul]
  rw [h2]
  calc (2 ^ W) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 4 * n ^ 2 := by ring

/-- **Constant-bond provenance**: when the bond is a constant, the reorder criterion enumerates at most
`(n+1)^k` cuts and verifies each in at most `(n+1)^C` steps, so the total cost is the polynomial
`(n+1)^{k+C}`. -/
theorem constant_bond_poly (k C n : ℕ) :
    (n + 1) ^ k * (n + 1) ^ C = (n + 1) ^ (k + C) := by
  rw [← Nat.pow_add]

/-- **The provenance dichotomy**: the dense cost of one strip is `2^{2W}` and the square exponent
`2s` is exactly the width factor; the two polynomial regimes are `W = O(log n)` (thin) and constant
bond (reorder criterion). -/
theorem provenance_dichotomy (s : ℕ) :
    denseStateSize s = 2 ^ (2 * Nat.sqrt (s * s)) ∧ stripExponent s = 2 * Nat.sqrt (s * s) :=
  ⟨square_denseStateSize s, square_exponent s⟩

end QuantumComplexityTheory.Shallow2DBoundary.ExponentProvenance
