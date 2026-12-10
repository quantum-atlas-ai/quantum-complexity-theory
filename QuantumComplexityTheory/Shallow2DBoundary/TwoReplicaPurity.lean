/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# T9.65, the 2-replica purity decision costs `2^{O(dH)} poly(n)`

Source: `PAPER-A-v19.md` Theorem A15 (and `RANK1-VERIFY2-P31.md`). `rank1` holds iff the reduced
state `ρ_S` is pure, and `Tr ρ_S² = ⟨Ψ|SWAP_S|Ψ⟩` is a **2-replica** expectation: one tensor network
of two copies of the circuit, with a site-local `SWAP_S` inserted. Contraction along a sweep keeps the
frontier of every crossing layer:

* for depth-3 `H,V,H` a vertical cut is crossed by the two `H` layers, so the frontier has `2H`
  qubits per copy and boundary dimension `2^{2H}` (choosing the row sweep instead gives `2^{2W}`);
* for general fixed depth `d` the frontier has `dH` qubits per copy, boundary dimension `2^{2dH}`.

Each contraction step costs `2^{O(dH)}` and there are `O(n)` steps, so the total cost is
`poly(n) · 2^{O(dH)}`; taking the cheaper sweep gives `poly(n) · 2^{O(d min(W,H))}`, i.e.
`2^{O(√n)}` on a square grid. For a bounded `d` and `H` (constant bond) the cost is `poly(n)`.

**What is formalised.** The exponent bookkeeping: the frontier size `2·d·m` (two copies), the
boundary dimension `2^{2dm}`, the per-step cost, the total `≤ (W+H+1)·2^{4dm}`, the depth-3
specialisation `≤ (W+H+1)·2^{12m}`, the square `2^{O(√n)}` form, and the polynomial bound under a
bounded minimum.

**Not formalised.** The 2-replica purity identity `Tr ρ_S² = ⟨Ψ|SWAP_S|Ψ⟩`, the equivalence
`rank1 ⟺ purity 1`, and the tensor-network contraction itself are not implemented; this module
verifies the arithmetic of the cost statement (the structural inputs are separate inventory rows).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.TwoReplicaPurity

/-- Boundary qubits of the two-replica network, for depth `d` and sweep width `m`. -/
def boundaryQubits (d m : ℕ) : ℕ := 2 * (d * m)

/-- Boundary dimension of the two-replica network. -/
def boundaryDim (d m : ℕ) : ℕ := 2 ^ boundaryQubits d m

/-- The total contraction cost: `O(n)` steps of cost at most `(boundary dim)²`, with the cheaper of
the two sweeps (`m = min W H`). -/
def twoReplicaCost (d W H : ℕ) : ℕ :=
  (W + H + 1) * (boundaryDim d (min W H)) ^ 2

/-- **General depth `d`**: the 2-replica contraction costs at most `(W+H+1)·2^{4d·min(W,H)}`. -/
theorem twoReplicaCost_general (d W H : ℕ) :
    twoReplicaCost d W H ≤ (W + H + 1) * 2 ^ (4 * d * min W H) := by
  unfold twoReplicaCost boundaryDim boundaryQubits
  have hpow : (2 ^ (2 * (d * min W H))) ^ 2 = 2 ^ (4 * d * min W H) := by
    rw [← Nat.pow_mul]
    congr 1
    ring
  rw [hpow]

/-- **Depth-3 `H,V,H`**: the exponent is `12·min(W,H)` (frontier `2·min` qubits per copy). -/
theorem twoReplicaCost_depth3 (W H : ℕ) :
    twoReplicaCost 3 W H ≤ (W + H + 1) * 2 ^ (12 * min W H) := by
  have h := twoReplicaCost_general 3 W H
  have he : 4 * 3 * min W H = 12 * min W H := by ring
  rwa [he] at h

/-- **Square grid `2^{O(√n)}`**: on an `s × s` grid the cost is at most `3(s²+1)·2^{4ds}`, i.e.
`poly(n)·2^{O(√n)}` with `n = s²`. -/
theorem twoReplicaCost_square (d s : ℕ) :
    twoReplicaCost d s s ≤ 3 * (s * s + 1) * 2 ^ (4 * d * s) := by
  have h := twoReplicaCost_general d s s
  have hmin : min s s = s := min_self s
  rw [hmin] at h
  have hlin : s + s + 1 ≤ 3 * (s * s + 1) := by
    have hss : s ≤ s * s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · subst h; simp
      · calc s = s * 1 := by ring
          _ ≤ s * s := Nat.mul_le_mul_left s h
    omega
  calc twoReplicaCost d s s ≤ (s + s + 1) * 2 ^ (4 * d * s) := h
    _ ≤ (3 * (s * s + 1)) * 2 ^ (4 * d * s) := Nat.mul_le_mul_right _ hlin
    _ = 3 * (s * s + 1) * 2 ^ (4 * d * s) := by ring

/-- **Bounded bond gives polynomial time**: if `min(W,H) ≤ m` with `d`, `m` fixed, the cost is at most
`(W+H+1) · 2^{4dm}`; since `W+H+1 ≤ 3(WH+1)` and `WH ≤ n`, this is `poly(n)` with a constant
depending only on `d` and `m`. -/
theorem twoReplicaCost_poly_of_bounded {d W H m : ℕ} (hm : min W H ≤ m) (hW : 1 ≤ W) (hH : 1 ≤ H) :
    twoReplicaCost d W H ≤ 3 * (W * H + 1) * 2 ^ (4 * d * m) := by
  have h := twoReplicaCost_general d W H
  have hmin : min W H ≤ m := hm
  have hpow : 2 ^ (4 * d * min W H) ≤ 2 ^ (4 * d * m) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hlin : W + H + 1 ≤ 3 * (W * H + 1) := by
    have h1 : W ≤ W * H := by
      calc W = W * 1 := by ring
        _ ≤ W * H := Nat.mul_le_mul_left W hH
    have h2 : H ≤ W * H := by
      calc H = 1 * H := by ring
        _ ≤ W * H := Nat.mul_le_mul_right H hW
    omega
  calc twoReplicaCost d W H ≤ (W + H + 1) * 2 ^ (4 * d * min W H) := h
    _ ≤ (3 * (W * H + 1)) * 2 ^ (4 * d * m) :=
        Nat.mul_le_mul hlin hpow
    _ = 3 * (W * H + 1) * 2 ^ (4 * d * m) := by ring

end QuantumComplexityTheory.Shallow2DBoundary.TwoReplicaPurity
