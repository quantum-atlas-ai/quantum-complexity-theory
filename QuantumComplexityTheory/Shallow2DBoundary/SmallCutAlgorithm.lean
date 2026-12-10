/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ShortDescription
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.108, small cuts are decided in `2^{O(K)} poly(n)`

Source: `DELTA-VALT-P30.md` / `VALT-CLASS-P34.md` (theorem P9.108). If one side of the cut is small,
`min(|S|, |S^c|) ≤ K`, the decision is in `2^{O(K)} poly(n)` — and for `K = O(log n)` it is in `P`.
The algorithm is the "backward cone + dense cone" one:

* the cut matrix `B_S` only depends on the backward cone of the small side `S` (a site-local property
  of the circuit), and along matching gate layers the cone grows by at most a factor `2` per layer
  (`ShortDescription.card_coneFrom_le_pow`), so `|cone(S)| ≤ 2^d |S| ≤ 2^d K` for depth `d`;
* a dense simulation on the cone has `2^{|cone|} ≤ 2^{2^d K}` amplitudes, processed in `poly(n)`
  time for the rest of the circuit.

**What is formalised.** The cost arithmetic: the cone bound `2^d K`, the dense state size
`2^{2^d K}`, the total cost `≤ (n+1)·2^{2^d K}` (i.e. `2^{O(K)} poly(n)` for constant depth), and the
polynomial case `K = O(log n)` stated as: if the dense cone state fits in `(n+1)^C` (the discrete
form of `2^d K = O(log n)`), the total cost is at most `(n+1)^{C+1}`.

**Not formalised.** The reduction "`B_S` is determined by the restricted final state on the backward
cone" is `BackwardConeIndependence.lean` (separate item); the dense simulation itself is not
implemented (no algorithm model).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.SmallCutAlgorithm

open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.ShortDescription

/-- The bound `2^d · K` on the size of the backward cone of a small side `|S| ≤ K`. -/
def coneBound (d K : ℕ) : ℕ := 2 ^ d * K

/-- The dense state size on the cone: `2^{coneBound}`. -/
def denseConeSize (d K : ℕ) : ℕ := 2 ^ coneBound d K

/-- The total cost: `poly(n)` steps times the dense cone state. -/
def smallCutCost (d K n : ℕ) : ℕ := (n + 1) * denseConeSize d K

/-- **The backward cone of a small side is at most `2^d K`** (matching layers, depth `d`). -/
theorem cone_card_le {N d K : ℕ} (ls : List (Finset (Fin N × Fin N))) (S : Finset (Fin N))
    (hm : ∀ E ∈ ls, ∀ s : Fin N, (E.filter (fun e => e.1 = s ∨ e.2 = s)).card ≤ 1)
    (hS : S.card ≤ K) (hlen : ls.length = d) :
    (coneFrom S ls).card ≤ 2 ^ d * K := by
  have h := card_coneFrom_le_pow ls hm S
  rw [hlen] at h
  have h2 : 2 ^ d * S.card ≤ 2 ^ d * K := Nat.mul_le_mul_left _ hS
  exact le_trans h h2

/-- **The dense cone state has `2^{2^d K}` amplitudes.** -/
theorem denseConeSize_eq (d K : ℕ) : denseConeSize d K = 2 ^ (2 ^ d * K) := rfl

/-- **The total cost is `poly(n) · 2^{2^d K} = 2^{O(K)} poly(n)`** for constant depth. -/
theorem smallCutCost_le (d K n : ℕ) :
    smallCutCost d K n ≤ (n + 1) * 2 ^ (2 ^ d * K) := by
  unfold smallCutCost denseConeSize coneBound
  exact le_rfl

/-- **`K = O(log n)` gives `P`**: if the dense cone state fits in `(n+1)^C` (the discrete form of
`2^d K = O(log n)`), then the total cost is at most `(n+1)^{C+1}`, a polynomial. -/
theorem smallCutCost_poly {d K n C : ℕ} (hsmall : denseConeSize d K ≤ (n + 1) ^ C) :
    smallCutCost d K n ≤ (n + 1) ^ (C + 1) := by
  unfold smallCutCost
  calc (n + 1) * denseConeSize d K ≤ (n + 1) * (n + 1) ^ C := Nat.mul_le_mul_left _ hsmall
    _ = (n + 1) ^ (C + 1) := by ring

end QuantumComplexityTheory.Shallow2DBoundary.SmallCutAlgorithm
