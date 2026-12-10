/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.68, the ETH barrier: a reduction would need a linear-size witness

Source: `RANK1-VERIFY-P23.md` proposition P23-9 (and `T9.65`). Suppose a Karp reduction from SAT (on
`N` variables, ETH lower bound `2^{εN}`) produced, for each instance of size `N`, an `F_gen` instance
of `n` qubits whose `rank` witness has scale `w` — i.e. deciding `rank1` costs at most
`2^{c·w}·poly(N)` (the witness enumeration of `P9.92`/`T9.65`). Chaining the two:

`2^{εN} ≤ 2^{c·w} · (N+1)^d`,

so `εN ≤ c·w + d·log(N+1)`: the witness scale must be **linear** in `N`, i.e. of the size ETH
forbids. In particular a 2D embedding (`n = O(N²)`) forces `w = Ω(√n)`.

**What is formalised.** The arithmetic barrier: if the ETH bound and the reduction cost satisfy
`2^{εN} ≤ 2^{c·w}·(N+1)^d` and `N+1 ≤ 2^L`, then `εN ≤ c·w + d·L`, hence
`w ≥ (εN − d·L)/c`; and the 2D corollary that a witness of scale `w` cannot be `o(√n)` when
`N = Θ(√n)`.

**Not formalised.** The reduction itself and the ETH hypothesis: both are external objects (ETH is a
conjecture, the reduction does not exist); this module isolates the counting step that any such
reduction must satisfy.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ETHBarrier

/-- **The ETH counting barrier.** If the SAT lower bound `2^{εN}` is matched by a reduction whose
`rank` decision costs at most `2^{c·w}·(N+1)^d`, and `N+1 ≤ 2^L`, then the witness scale satisfies
`εN ≤ c·w + d·L`. -/
theorem eth_barrier (ε c d N w L : ℕ) (hpad : N + 1 ≤ 2 ^ L)
    (h : 2 ^ (ε * N) ≤ 2 ^ (c * w) * (N + 1) ^ d) :
    ε * N ≤ c * w + d * L := by
  have hpow : (N + 1) ^ d ≤ 2 ^ (L * d) := by
    calc (N + 1) ^ d ≤ (2 ^ L) ^ d := Nat.pow_le_pow_left hpad d
      _ = 2 ^ (L * d) := by rw [← Nat.pow_mul]
  have h2 : 2 ^ (ε * N) ≤ 2 ^ (c * w + L * d) := by
    calc 2 ^ (ε * N) ≤ 2 ^ (c * w) * (N + 1) ^ d := h
      _ ≤ 2 ^ (c * w) * 2 ^ (L * d) := Nat.mul_le_mul_left _ hpow
      _ = 2 ^ (c * w + L * d) := by rw [← Nat.pow_add]
  have hle : ε * N ≤ c * w + L * d := Nat.pow_le_pow_iff_right (by norm_num) |>.mp h2
  have hcomm : L * d = d * L := Nat.mul_comm L d
  omega

/-- **The witness-size lower bound**: any such reduction needs a witness of scale at least
`(εN − d·L)/c` when `c > 0`. -/
theorem witness_size_lower_bound (ε c d N w L : ℕ) (hpad : N + 1 ≤ 2 ^ L)
    (h : 2 ^ (ε * N) ≤ 2 ^ (c * w) * (N + 1) ^ d) :
    (ε * N - d * L) / c ≤ w := by
  have hbar := eth_barrier ε c d N w L hpad h
  have hmul : ε * N - d * L ≤ c * w := by omega
  exact Nat.div_le_of_le_mul hmul

/-- **The 2D corollary**: if the reduction's `n` qubits satisfy `n ≥ N` (any 2D embedding) and the
witness scale is bounded by `w`, then ETH forces `√n`-scale witnesses: for `N ≥ d·L/ε` the witness
scale `w` is at least `(ε/2)·N/c`, i.e. linear in `N` and hence `Ω(√n)` on the square. -/
theorem two_d_corollary (ε c d N w L : ℕ)
    (hpad : N + 1 ≤ 2 ^ L) (hdom : 2 * (d * L) ≤ ε * N)
    (h : 2 ^ (ε * N) ≤ 2 ^ (c * w) * (N + 1) ^ d) :
    ε * N ≤ 2 * (c * w) := by
  have hbar := eth_barrier ε c d N w L hpad h
  have hbar' : (ε : ℤ) * (N : ℤ) ≤ (c : ℤ) * (w : ℤ) + (d : ℤ) * (L : ℤ) := by
    exact_mod_cast hbar
  have hdom' : 2 * ((d : ℤ) * (L : ℤ)) ≤ (ε : ℤ) * (N : ℤ) := by
    exact_mod_cast hdom
  have hgoal : (ε : ℤ) * (N : ℤ) ≤ 2 * ((c : ℤ) * (w : ℤ)) := by nlinarith
  exact_mod_cast hgoal

/-- **P9.68, the summary**: chaining the ETH lower bound with the witness-enumeration cost forces the
witness scale to be linear in `N` (hence `Ω(√n)` for a 2D embedding). -/
theorem eth_barrier_summary (ε c d N w L : ℕ) (hpad : N + 1 ≤ 2 ^ L)
    (h : 2 ^ (ε * N) ≤ 2 ^ (c * w) * (N + 1) ^ d) :
    ε * N ≤ c * w + d * L ∧ (ε * N - d * L) / c ≤ w :=
  ⟨eth_barrier ε c d N w L hpad h, witness_size_lower_bound ε c d N w L hpad h⟩

end QuantumComplexityTheory.Shallow2DBoundary.ETHBarrier
