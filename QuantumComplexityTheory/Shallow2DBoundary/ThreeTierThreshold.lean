/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ConstantThresholdPoly
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.112, the three tiers of the `t_×` threshold

Source: `RANK1-VERIFY2-P31.md` proposition P31-2 (and `P9.92`, `P9.111`). The `corr`-witness family
has a **threshold** `t_×`: for `k ≥ t_×` the size-`k` family is complete, for `k < t_×` it is not.
Three tiers follow:

* `t_× = O(1)`: enumerating the `n^k` candidates and testing each costs `poly(n)` — `rank1 ∈ P`
  (`P9.92`);
* `t_× = O(log n)`: the same enumeration costs `(log n)² · (n+1)^{O(log n)} = 2^{O(log² n)}` — the
  arithmetic-model `coNP` upper bound (a witness of `O(log n)` marginal bits);
* `t_× = poly`: the enumeration has no small bound — nothing follows.

**What is formalised.** The threshold characterisation (a monotone family with a minimum `t`: the
size-`k` family is complete iff `k ≥ t`), and the two cost tiers as explicit bounds: the constant
tier `(K+1)²(n+1)^K` and the logarithmic tier `(L+1)²·2^{L²}` when `n+1 ≤ 2^L`. The candidate count
is reused from `P9.92`.

**Not formalised.** The `coNP`/`P` complexity-class statements themselves (no machine model); the
`t_× = poly` tier is a negative statement about bounds, documented rather than proved.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ThreeTierThreshold

open QuantumComplexityTheory.Shallow2DBoundary.ConstantThresholdPoly

/-- A family `C k` (the size-`k` witness family is complete) is a **threshold** family with minimum
`t`: complete for all `k ≥ t`, incomplete below `t`. -/
def HasThreshold (C : ℕ → Prop) (t : ℕ) : Prop :=
  (∀ k, t ≤ k → C k) ∧ ∀ k, k < t → ¬ C k

/-- **Threshold characterisation**: for a threshold family the verdict is `C k ↔ t ≤ k`. -/
theorem hasThreshold_iff (C : ℕ → Prop) (t : ℕ) (h : HasThreshold C t) (k : ℕ) :
    C k ↔ t ≤ k := by
  obtain ⟨hup, hdown⟩ := h
  constructor
  · intro hC
    by_contra hlt
    exact hdown k (by omega) hC
  · intro hle
    exact hup k hle

/-- **Tier 1 (constant threshold)**: if the witness size is at most a constant `K`, the candidate
enumeration costs at most `(K+1)²(n+1)^K`, i.e. `poly(n)`. -/
theorem tier_constant (n k K : ℕ) (hk : k ≤ K) :
    candidateCount n k ≤ (K + 1) * (K + 1) * (n + 1) ^ K := by
  have hbase := candidateCount_le n k
  have h1 : (k + 1) ≤ (K + 1) := by omega
  have hsq : (k + 1) * (k + 1) ≤ (K + 1) * (K + 1) := Nat.mul_le_mul h1 h1
  have hpow : (n + 1) ^ k ≤ (n + 1) ^ K := Nat.pow_le_pow_right (Nat.succ_pos n) hk
  calc candidateCount n k ≤ (k + 1) * (k + 1) * (n + 1) ^ k := hbase
    _ ≤ (K + 1) * (K + 1) * (n + 1) ^ K := by
        exact Nat.mul_le_mul (Nat.mul_le_mul h1 h1) hpow

/-- **Tier 2 (logarithmic threshold)**: if the witness size is at most `L` and `n + 1 ≤ 2^L`, the
enumeration costs at most `(L+1)²·2^{L²}`, i.e. `2^{O(log² n)}`. -/
theorem tier_log (n k L : ℕ) (hk : k ≤ L) (hn : n + 1 ≤ 2 ^ L) :
    candidateCount n k ≤ (L + 1) * (L + 1) * 2 ^ (L * L) := by
  have hbase := candidateCount_le n k
  have h1 : (k + 1) ≤ (L + 1) := by omega
  have hpow : (n + 1) ^ k ≤ (2 ^ L) ^ L := by
    calc (n + 1) ^ k ≤ (n + 1) ^ L := Nat.pow_le_pow_right (Nat.succ_pos n) hk
      _ ≤ (2 ^ L) ^ L := Nat.pow_le_pow_left hn L
  have h2 : (2 ^ L) ^ L = 2 ^ (L * L) := by rw [← Nat.pow_mul]
  calc candidateCount n k ≤ (k + 1) * (k + 1) * (n + 1) ^ k := hbase
    _ ≤ (L + 1) * (L + 1) * (2 ^ L) ^ L := by
        exact Nat.mul_le_mul (Nat.mul_le_mul h1 h1) hpow
    _ = (L + 1) * (L + 1) * 2 ^ (L * L) := by rw [h2]

/-- **The three-tier statement**: a threshold family with `t ≤ K` costs `poly(n)`
(`tier_constant`), with `t ≤ L` and `n+1 ≤ 2^L` costs `2^{O(L²)}` (`tier_log`), and the constant
tier is the special case of `P9.92`. -/
theorem three_tiers (n k L : ℕ) (hk : k ≤ L) (hn : n + 1 ≤ 2 ^ L) :
    candidateCount n k ≤ (L + 1) * (L + 1) * 2 ^ (L * L) ∧
      candidateCount n k ≤ (k + 1) * (k + 1) * (n + 1) ^ k :=
  ⟨tier_log n k L hk hn, candidateCount_le n k⟩

end QuantumComplexityTheory.Shallow2DBoundary.ThreeTierThreshold
