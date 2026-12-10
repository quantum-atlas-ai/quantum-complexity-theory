/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# C9.20, the `2^{O(√n)}` decision upper bound on a square grid

Source: `PAPER-STRUCTURED-v18.md` §9.21.2 (corollary C9.20, source `P12` corollary 1.1). On an
`s × s` grid (`n = s²`), for **every** `S` the rank product `T9.19` reduces `rank(B_S)` to the ranks
of the `⌈s/2⌉` `2 × s` strips. A dense simulation of one strip needs `2^{2s}` amplitudes and the SVD
of a `2^s × 2^s` matrix, so the total decision cost is

  `⌈s/2⌉ · O(poly(2^s)) = 2^{O(s)} = 2^{O(√n)}`.

This is an unconditional **upper** bound (no unproved hypothesis); it is not a lower bound and says
nothing about the grid *requiring* `2^{Ω(√n)}`.

**What is formalised.** The cost arithmetic: the per-strip SVD work `2^{3s}` (a `poly(2^s)` bound),
the total `(⌈s/2⌉ + 1) · 2^{3s}`, its `≤ 2^{4s}` form and the `2^{O(√n)}` form
`≤ 16 · 2^{4√n}`. The strip reduction itself (rank product and the rank-1 criterion) is `T9.19`,
formalised in `Strip/SquareStrip.lean` (`squareStrip_rank_product`, `squareStrip_rank_one_iff`); it
is not re-proved here.

**Not formalised.** No algorithm model: the SVD and the actual decision procedure are not
implemented; the module verifies the arithmetic of the cost statement, with `T9.19` as the
structural input.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.SquareBound

/-- The work charged to one `2 × s` strip: a polynomial-in-`2^s` dense pass, here `(2^s)³ = 2^{3s}`. -/
def stripSVDWork (s : ℕ) : ℕ := 2 ^ (3 * s)

/-- The total decision work on an `s × s` grid: `⌈s/2⌉` strips, each with `stripSVDWork s`. -/
def squareDecisionWork (s : ℕ) : ℕ := ((s + 1) / 2) * stripSVDWork s

/-- **The decision work is at most `(s+1) · 2^{3s}`** (the number of strips is `⌈s/2⌉ ≤ s+1`). -/
theorem squareDecisionWork_le (s : ℕ) :
    squareDecisionWork s ≤ (s + 1) * 2 ^ (3 * s) := by
  unfold squareDecisionWork stripSVDWork
  exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)

/-- **The decision work is `2^{O(s)}`**: at most `2^{4s}` (using `s+1 ≤ 2^s`). -/
theorem squareDecisionWork_exp (s : ℕ) : squareDecisionWork s ≤ 2 ^ (4 * s) := by
  have h1 : squareDecisionWork s ≤ (s + 1) * 2 ^ (3 * s) := squareDecisionWork_le s
  have h2 : s + 1 ≤ 2 ^ s := by
    have : s < 2 ^ s := Nat.lt_two_pow_self
    omega
  calc squareDecisionWork s ≤ (s + 1) * 2 ^ (3 * s) := h1
    _ ≤ 2 ^ s * 2 ^ (3 * s) := Nat.mul_le_mul_right _ h2
    _ = 2 ^ (4 * s) := by rw [← Nat.pow_add]; ring_nf

/-- **The `2^{O(√n)}` form**: with `n = s²` the decision work is at most `16 · 2^{4√n}`. -/
theorem squareDecisionWork_sqrt (s : ℕ) :
    squareDecisionWork s ≤ 16 * 2 ^ (4 * Nat.sqrt (s * s)) := by
  have hsqrt : Nat.sqrt (s * s) = s := Nat.sqrt_eq s
  rw [hsqrt]
  have h : squareDecisionWork s ≤ 2 ^ (4 * s) := squareDecisionWork_exp s
  have hpos : 0 < 2 ^ (4 * s) := by positivity
  omega

end QuantumComplexityTheory.Shallow2DBoundary.SquareBound
