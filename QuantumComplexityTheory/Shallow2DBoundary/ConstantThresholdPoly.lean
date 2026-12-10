/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.92, a constant `t_×` puts `rank1` in `P`

Source: `RANK1-VERIFY-P27.md` §2.4 (proposition P27-7). Fix the circuit class (`d, Δ = O(1)`). If
there is a constant `k` such that every instance with `rank(B_S) ≥ 2` has `t_×(S) ≤ k`, then `rank1`
is decidable in polynomial time: enumerate all pairs `A ⊆ S`, `B ⊆ S^c` with `|A| + |B| ≤ k`
(polynomially many, at most `n^k`), compute `ρ_{AB}` on the cone and test `corr` for each candidate
(cost `2^{O(k)} poly(n)`), and by the hypothesis plus P27-1, "some candidate is `corr`" is equivalent
to `rank(B_S) ≥ 2`.

**What is formalised.** The two arithmetic ingredients:
* the candidate count `candidateCount n k ≤ (k+1)² n^k` (each candidate is a pair of subsets with
  `|A| + |B| ≤ k`, and `Nat.choose n i ≤ n^i`);
* the total cost `candidateCount n k · 2^{2k} (n+1)^2` is at most `(k+1)² 2^{2k} (n+1)^{k+2}`, i.e. a
  polynomial in `n` whose degree `k + 2` depends only on the constant `k`.

**Not formalised.** The `corr` test itself, the cone computation of `ρ_{AB}`, and the equivalence
"some candidate is `corr` ⟺ `rank(B_S) ≥ 2`" (P27-1, already formalised separately) are not
implemented here; this module turns the source's cost argument into arithmetic.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ConstantThresholdPoly

open scoped BigOperators

/-- The number of candidate pairs `(A, B)` with `|A| + |B| ≤ k` (each subset of an `n`-site side). -/
def candidateCount (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1 - i),
    Nat.choose n i * Nat.choose n j

/-- Each candidate term is at most `n^k`. -/
theorem candidate_term_le (n k i j : ℕ) (hi : i ∈ Finset.range (k + 1))
    (hj : j ∈ Finset.range (k + 1 - i)) : Nat.choose n i * Nat.choose n j ≤ (n + 1) ^ k := by
  rw [Finset.mem_range] at hi hj
  have h1 : Nat.choose n i ≤ (n + 1) ^ i := (Nat.choose_le_pow n i).trans (Nat.pow_le_pow_left (Nat.le_succ n) i)
  have h2 : Nat.choose n j ≤ (n + 1) ^ j := (Nat.choose_le_pow n j).trans (Nat.pow_le_pow_left (Nat.le_succ n) j)
  have hij : i + j ≤ k := by omega
  calc Nat.choose n i * Nat.choose n j ≤ (n + 1) ^ i * (n + 1) ^ j := Nat.mul_le_mul h1 h2
    _ = (n + 1) ^ (i + j) := by rw [← Nat.pow_add]
    _ ≤ (n + 1) ^ k := Nat.pow_le_pow_right (by omega : 0 < n + 1) hij

/-- **The candidate count is at most `(k+1)² n^k`**: polynomially many candidates. -/
theorem candidateCount_le (n k : ℕ) : candidateCount n k ≤ (k + 1) * (k + 1) * (n + 1) ^ k := by
  unfold candidateCount
  have hbound : ∀ i ∈ Finset.range (k + 1),
      (∑ j ∈ Finset.range (k + 1 - i), Nat.choose n i * Nat.choose n j)
        ≤ (k + 1) * (n + 1) ^ k := by
    intro i hi
    have hstep : (∑ j ∈ Finset.range (k + 1 - i), Nat.choose n i * Nat.choose n j)
        ≤ ∑ _j ∈ Finset.range (k + 1 - i), (n + 1) ^ k :=
      Finset.sum_le_sum (fun j hj => candidate_term_le n k i j hi hj)
    have hconst : (∑ _j ∈ Finset.range (k + 1 - i), (n + 1) ^ k) = (k + 1 - i) * (n + 1) ^ k := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hle : (k + 1 - i) ≤ k + 1 := Nat.sub_le _ _
    calc (∑ j ∈ Finset.range (k + 1 - i), Nat.choose n i * Nat.choose n j)
        ≤ (k + 1 - i) * (n + 1) ^ k := hstep.trans_eq hconst
      _ ≤ (k + 1) * (n + 1) ^ k := Nat.mul_le_mul_right _ hle
  calc (∑ i ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.range (k + 1 - i), Nat.choose n i * Nat.choose n j)
      ≤ ∑ _i ∈ Finset.range (k + 1), (k + 1) * (n + 1) ^ k :=
        Finset.sum_le_sum (fun i hi => hbound i hi)
    _ = (k + 1) * ((k + 1) * (n + 1) ^ k) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = (k + 1) * (k + 1) * (n + 1) ^ k := by ring

/-- The per-candidate verification cost: `2^{O(k)} poly(n)`, here `2^{2k} · (n+1)²`. -/
def perCandidateCost (n k : ℕ) : ℕ := 2 ^ (2 * k) * (n + 1) ^ 2

/-- The total decision cost of the enumeration. -/
def totalCost (n k : ℕ) : ℕ := candidateCount n k * perCandidateCost n k

/-- **P9.92, the polynomial bound**: the total cost is at most `(k+1)² 2^{2k} (n+1)^{k+2}`, a
polynomial in `n` whose degree `k + 2` is fixed by the constant `k`. -/
theorem totalCost_poly (n k : ℕ) :
    totalCost n k ≤ (k + 1) * (k + 1) * 2 ^ (2 * k) * (n + 1) ^ (k + 2) := by
  unfold totalCost perCandidateCost
  have h1 : candidateCount n k ≤ (k + 1) * (k + 1) * (n + 1) ^ k := candidateCount_le n k
  have h2 : (n + 1) ^ k * (n + 1) ^ 2 = (n + 1) ^ (k + 2) := by
    rw [← Nat.pow_add]
  calc candidateCount n k * (2 ^ (2 * k) * (n + 1) ^ 2)
      ≤ ((k + 1) * (k + 1) * (n + 1) ^ k) * (2 ^ (2 * k) * (n + 1) ^ 2) :=
        Nat.mul_le_mul_right _ h1
    _ = (k + 1) * (k + 1) * 2 ^ (2 * k) * ((n + 1) ^ k * (n + 1) ^ 2) := by ring
    _ = (k + 1) * (k + 1) * 2 ^ (2 * k) * (n + 1) ^ (k + 2) := by rw [h2]

/-- **P9.92, the decision statement**: a constant threshold `k` gives a polynomial-time `rank1`
decision, with the explicit cost bound above. -/
theorem constant_threshold_poly (k : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, totalCost n k ≤ C * (n + 1) ^ (k + 2) :=
  ⟨(k + 1) * (k + 1) * 2 ^ (2 * k), fun n => totalCost_poly n k⟩

end QuantumComplexityTheory.Shallow2DBoundary.ConstantThresholdPoly
