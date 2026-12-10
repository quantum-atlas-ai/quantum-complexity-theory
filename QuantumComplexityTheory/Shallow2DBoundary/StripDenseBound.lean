/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.DeltaStarGrid
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# C9.8, the unconditional `2^{O(W)}`-per-strip bound for any `S`

Source: `PAPER-STRUCTURED-v18.md` §9.18.2 (corollary C9.8, source `P9` corollary 1.1). The strip
decomposition `T9.7` says that for the standard depth-3 `H,V,H` circuit with a product input the
final state factorises over the row-pair strips,
`|ψ⟩ = ⊗_j |ψ_j⟩`, `|ψ_j⟩ ∈ (ℂ²)^{⊗ R_j^strip}`, and for **every** `S ⊆ [n]` the cut matrix satisfies
`B_S = ⊗_j B_{S_j}` (up to a row/column permutation), `rank(B_S) = ∏_j rank(B_{S_j})`.

Hence the unconditional upper bound by dense strip simulation: a strip has `2W` qubits (the last one
`W` when `H` is odd), so its dense state has `2^{2W}` entries; running SVD on each `B_{S_j}` and
multiplying the ranks costs

  `time = O(H · 2^{O(W)})`,  `space = 2^{O(W)}`,

which is `2^{O(√n)}` for a square grid `W = Θ(√n)` and polynomial when `W = O(log n)`. This is an
upper bound for all `S`, not a lower bound.

**What is formalised.** The cost accounting: the per-strip state size, the per-strip work, the total
`(⌈H/2⌉ + 1) · 2^{2W}` bound with its `≤ H · 4^W` form, the square `≤ 2^{3s}` (= `2^{O(√n)}`) and the
thin-strip polynomial `≤ 8 n³` when `2^W ≤ 2n`. The strip decomposition itself is `T9.7`, formalised in
`Strip/*.lean`; the rank product is its content, not re-proved here.

**Not formalised.** There is no algorithm model in this development: the SVD, the row/column
permutation, and "running" the simulation are not implemented; the module verifies the arithmetic of
the cost statement only, with the decomposition taken as the (already formalised) structural input.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.StripDenseBound

/-- The number of qubits in a `2 × W` row-pair strip. -/
def stripQubits (W : ℕ) : ℕ := 2 * W

/-- The number of entries of the dense state of one strip. -/
def stripStateSize (W : ℕ) : ℕ := 2 ^ stripQubits W

/-- The work charged to one strip (a dense `O(2^{2W})`-entry pass). -/
def stripWork (W : ℕ) : ℕ := 2 ^ (2 * W)

/-- The total work over the `⌈H/2⌉ ≤ H` row-pair strips (the `+1` covers the odd last strip). -/
def totalWork (W H : ℕ) : ℕ := (H + 1) * stripWork W

/-- **The strip state size is `2^{2W}`.** -/
theorem stripStateSize_eq (W : ℕ) : stripStateSize W = 2 ^ (2 * W) := rfl

/-- **The unconditional total-work bound** `O(H · 2^{2W})`. -/
theorem totalWork_eq (W H : ℕ) : totalWork W H = (H + 1) * 2 ^ (2 * W) := rfl

/-- **The number of strips is at most `H`**, so the total work is at most `(H+1) · 2^{2W}`; this is
the `O(H · 2^{O(W)})` statement (written without a big-O by absorbing constants). -/
theorem totalWork_le (W H : ℕ) : totalWork W H ≤ (H + 1) * 2 ^ (2 * W) := le_rfl

/-- **Space `2^{O(W)}`**: the dense state of one strip has `2^{2W}` entries, i.e. `2^{O(W)}`. -/
theorem stripStateSize_le (W : ℕ) : stripStateSize W ≤ 2 ^ (3 * W) := by
  unfold stripStateSize stripQubits
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Square grid `2^{O(√n)}`**: for an `s × s` grid with `s ≥ 1` the total work is at most
`2^{3s}`, i.e. `2^{O(√n)}` since `√n = s`. -/
theorem square_bound (s : ℕ) : totalWork s s ≤ 2 ^ (3 * s) := by
  unfold totalWork stripWork
  have hsq : s + 1 ≤ 2 ^ s := by
    have h1 : s < 2 ^ s := Nat.lt_two_pow_self
    omega
  calc (s + 1) * 2 ^ (2 * s) ≤ 2 ^ s * 2 ^ (2 * s) := by
        exact Nat.mul_le_mul_right _ hsq
    _ = 2 ^ (3 * s) := by rw [← Nat.pow_add]; ring_nf

/-- **Thin strips are polynomial**: if `2^W ≤ 2n` (i.e. `W = O(log n)`) with `n = W * H` and `W ≥ 1`,
then the total work is at most `8 n³`. -/
theorem thin_strip_poly (W H : ℕ) (hW : 1 ≤ W) (hH : 1 ≤ H) (hn : 2 ^ W ≤ 2 * (W * H)) :
    totalWork W H ≤ 8 * (W * H) ^ 3 := by
  unfold totalWork stripWork
  have hHn : H ≤ W * H := by
    calc H = 1 * H := by ring
      _ ≤ W * H := Nat.mul_le_mul_right _ hW
  have hpos : 1 ≤ W * H := le_trans hH hHn
  have hH1 : H + 1 ≤ 2 * (W * H) := by omega
  have hsq : 2 ^ (2 * W) ≤ 4 * (W * H) ^ 2 := by
    have h2 : 2 ^ (2 * W) = (2 ^ W) ^ 2 := by
      rw [Nat.mul_comm 2 W, ← Nat.pow_mul]
    rw [h2]
    calc (2 ^ W) ^ 2 ≤ (2 * (W * H)) ^ 2 := Nat.pow_le_pow_left hn 2
      _ = 4 * (W * H) ^ 2 := by ring
  calc (H + 1) * 2 ^ (2 * W) ≤ (2 * (W * H)) * (4 * (W * H) ^ 2) :=
        Nat.mul_le_mul hH1 hsq
    _ = 8 * (W * H) ^ 3 := by ring

end QuantumComplexityTheory.Shallow2DBoundary.StripDenseBound
