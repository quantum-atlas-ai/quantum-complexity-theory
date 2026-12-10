/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.PairStripBound
import QuantumComplexityTheory.Shallow2DBoundary.StripDenseBound
import QuantumComplexityTheory.Shallow2DBoundary.ConstantThresholdPoly

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P39-5, an in-class family whose complete witnesses have logarithmic size

Source: `RANK1-COVER-P39.md` §3.2, proposition P39-5 (the identity (3.3) and its three corollaries),
which restates the corollary P35-2 of the source (the item `P9.140` of the inventory); summary in
`PAPER-STRUCTURED-v20.md` §9.47.4.

**Minimal model.** The family `V_pair` with a product input is the standard depth-three `H, V, H`
brickwork `brickworkHVH pairs` on the `W × H` grid (the repository's `Basic.lean`), where every pair of
the `CZ` layer lies inside one row-pair strip, run on the all-zero input. For a cut `S`, `cutRank ψ S`
is the rank of the cut matrix and `tx ψ S` the size of the smallest complete tensor witness (the
repository's `TensorWitness.lean`); `n = W * H`.

**What is proved.**

*The dichotomy (3.3).* `rank_one_or_tx_le`: for every `S`, the cut at `S` has rank at most one, or
`tx ψ S ≤ 2W`. This is the theorem `brickworkHVH_tx_le_two_mul_width` of `P9.140` (and its version
`evenCircuit_tx_le_two_mul_width` for arbitrary one-qubit layers), read as a disjunction.

*The three corollaries of the source.* They use only the bound `tx ψ S ≤ 2W` (`thin_of_tx_le`,
`sqrt_of_tx_le`, `fixed_of_tx_le`), and are stated for the brickwork in `tx_thin`, `tx_square`,
`tx_fixed_width`:

* thin family: `W ≤ c log₂ n` gives `tx ψ S ≤ 2c log₂ n`, a logarithmic complete witness;
* square family (`W = H`): `tx ψ S ≤ 2 √n`;
* fixed width `W ≤ K`: `tx ψ S ≤ 2K`, a constant, and by P27-7 (`constant_threshold_poly`) the `rank1`
  decision by enumeration with threshold `2K` has a polynomial cost (`fixed_width_poly`).

*Logarithmic witnesses and a polynomial decision.* `thin_family`: when `2 ^ W ≤ 2n` (that is
`W ≤ log₂ n + 1`), the witness size is at most `2W ≤ 2 (log₂ n + 1)`, and the strip-by-strip decision
of `C9.8` (`thin_strip_poly`) costs at most `8 n³`. So in this family a complete witness needs
`O(log n)`, not `Ω(n)`, and the decision is polynomial anyway.

**What this means, and what it does not.** The proposition of the source draws two conclusions from
these inequalities. "A complete witness needs `k = Ω(n)`" is false for the class as a whole: the thin
family is in the class and has `t_× = O(log n)`. And a witness-size lower bound is not a lower bound on
decision complexity: here the decision is polynomial (`C9.8`) whatever the witness size. The formal
statements are the inequalities above; the two sentences are their reading. Whether an in-class family
with `t_× = Ω(n)` exists is open in the source and is not touched here.

**Not formalised.** A cost model of the enumeration beyond the explicit work counts of the repository
(`StripDenseBound.totalWork`, `ConstantThresholdPoly.totalCost`); the implementation of a decider.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.InClassLogCounterexample

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.StripDenseBound (totalWork thin_strip_poly)
open QuantumComplexityTheory.Shallow2DBoundary.ConstantThresholdPoly (totalCost constant_threshold_poly)

/-- The standard `H, V, H` brickwork on the `W × H` grid, run on the all-zero input. -/
noncomputable def brickworkState {W H : ℕ} (pairs : List (Fin (W * H) × Fin (W * H))) : State (W * H) :=
  applyCircuit (brickworkHVH pairs) (allZeroState (W * H))

/-- Every pair of the `CZ` layer lies inside one row-pair strip `{2j, 2j+1} × [W]`. -/
def PairsInStrips {W H : ℕ} (pairs : List (Fin (W * H) × Fin (W * H))) : Prop :=
  ∀ p ∈ pairs, ∃ j : ℕ, p.1 ∈ stripRows (W * H) j ∧ p.2 ∈ stripRows (W * H) j

/-! ### The dichotomy (3.3) -/

/-- **(3.3).** For every `S`: the cut at `S` has rank at most one, or `t_×(S) ≤ 2W`. -/
theorem rank_one_or_tx_le {W H : ℕ} (pairs : List (Fin (W * H) × Fin (W * H)))
    (hpair : PairsInStrips pairs) (S : Finset (Fin (W * H))) :
    cutRank (brickworkState pairs) S ≤ 1 ∨
      tx (brickworkState pairs) S ≤ ((2 * W : ℕ) : WithTop ℕ) := by
  by_cases h : 2 ≤ cutRank (brickworkState pairs) S
  · exact Or.inr (brickworkHVH_tx_le_two_mul_width pairs hpair S h)
  · exact Or.inl (by omega)

/-! ### The three corollaries need only the bound `t_× ≤ 2W` -/

/-- **Thin family.** If `W ≤ c log₂ n` then `t_× ≤ 2c log₂ n`: complete witnesses of logarithmic size. -/
theorem thin_of_tx_le {n : ℕ} {ψ : State n} {S : Finset (Fin n)} {W c : ℕ}
    (h : tx ψ S ≤ ((2 * W : ℕ) : WithTop ℕ)) (hW : W ≤ c * Nat.log2 n) :
    tx ψ S ≤ ((2 * (c * Nat.log2 n) : ℕ) : WithTop ℕ) := by
  refine h.trans ?_
  exact_mod_cast Nat.mul_le_mul_left 2 hW

/-- **Square family** (`W = H`, so `W² = n`): `t_× ≤ 2 √n`. -/
theorem sqrt_of_tx_le {n : ℕ} {ψ : State n} {S : Finset (Fin n)} {W : ℕ}
    (h : tx ψ S ≤ ((2 * W : ℕ) : WithTop ℕ)) (hsq : W * W ≤ n) :
    tx ψ S ≤ ((2 * Nat.sqrt n : ℕ) : WithTop ℕ) := by
  refine h.trans ?_
  exact_mod_cast Nat.mul_le_mul_left 2 (Nat.le_sqrt.2 hsq)

/-- **Fixed width** `W ≤ K`: `t_× ≤ 2K`, a constant. -/
theorem fixed_of_tx_le {n : ℕ} {ψ : State n} {S : Finset (Fin n)} {W K : ℕ}
    (h : tx ψ S ≤ ((2 * W : ℕ) : WithTop ℕ)) (hW : W ≤ K) :
    tx ψ S ≤ ((2 * K : ℕ) : WithTop ℕ) := by
  refine h.trans ?_
  exact_mod_cast Nat.mul_le_mul_left 2 hW

/-- **Thin family, brickwork.** -/
theorem tx_thin {W H : ℕ} (pairs : List (Fin (W * H) × Fin (W * H))) (hpair : PairsInStrips pairs)
    (S : Finset (Fin (W * H))) (h : 2 ≤ cutRank (brickworkState pairs) S) (c : ℕ)
    (hW : W ≤ c * Nat.log2 (W * H)) :
    tx (brickworkState pairs) S ≤ ((2 * (c * Nat.log2 (W * H)) : ℕ) : WithTop ℕ) :=
  thin_of_tx_le (brickworkHVH_tx_le_two_mul_width pairs hpair S h) hW

/-- **Square family, brickwork.** -/
theorem tx_square {W H : ℕ} (pairs : List (Fin (W * H) × Fin (W * H))) (hpair : PairsInStrips pairs)
    (S : Finset (Fin (W * H))) (h : 2 ≤ cutRank (brickworkState pairs) S)
    (hsq : W * W ≤ W * H) :
    tx (brickworkState pairs) S ≤ ((2 * Nat.sqrt (W * H) : ℕ) : WithTop ℕ) :=
  sqrt_of_tx_le (brickworkHVH_tx_le_two_mul_width pairs hpair S h) hsq

/-- **Fixed width, brickwork.** -/
theorem tx_fixed_width {W H : ℕ} (pairs : List (Fin (W * H) × Fin (W * H)))
    (hpair : PairsInStrips pairs) (S : Finset (Fin (W * H)))
    (h : 2 ≤ cutRank (brickworkState pairs) S) {K : ℕ} (hW : W ≤ K) :
    tx (brickworkState pairs) S ≤ ((2 * K : ℕ) : WithTop ℕ) :=
  fixed_of_tx_le (brickworkHVH_tx_le_two_mul_width pairs hpair S h) hW

/-- **Fixed width, decision.** By P27-7 the `rank1` decision by enumeration with the constant threshold
`2K` has a polynomial cost: some `C` with `totalCost n (2K) ≤ C (n+1) ^ (2K+2)` for every `n`. -/
theorem fixed_width_poly (K : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, totalCost n (2 * K) ≤ C * (n + 1) ^ (2 * K + 2) :=
  constant_threshold_poly (2 * K)

/-! ### Logarithmic witnesses and a polynomial decision -/

/-- `2 ^ W ≤ 2n` is `W ≤ log₂ n + 1`. -/
lemma two_mul_width_le {W n : ℕ} (h : 2 ^ W ≤ 2 * n) (hn : 0 < n) :
    2 * W ≤ 2 * (Nat.log2 n + 1) := by
  have h1 : W ≤ Nat.log2 (2 * n) := (Nat.le_log2 (by omega)).2 h
  rw [Nat.log2_two_mul (by omega)] at h1
  omega

/-- **The thin family: logarithmic witnesses and a polynomial decision.** When `2 ^ W ≤ 2n`: for every
`S` the cut at `S` has rank at most one or admits a complete witness of size at most
`2W ≤ 2 (log₂ n + 1)`; and the strip-by-strip decision of `C9.8` costs at most `8n³`. -/
theorem thin_family {W H : ℕ} (pairs : List (Fin (W * H) × Fin (W * H)))
    (hpair : PairsInStrips pairs) (S : Finset (Fin (W * H)))
    (hW : 1 ≤ W) (hH : 1 ≤ H) (hn : 2 ^ W ≤ 2 * (W * H)) :
    (cutRank (brickworkState pairs) S ≤ 1 ∨
        tx (brickworkState pairs) S ≤ ((2 * W : ℕ) : WithTop ℕ)) ∧
      2 * W ≤ 2 * (Nat.log2 (W * H) + 1) ∧
      totalWork W H ≤ 8 * (W * H) ^ 3 :=
  ⟨rank_one_or_tx_le pairs hpair S,
    two_mul_width_le hn (Nat.mul_pos hW hH), thin_strip_poly W H hW hH hn⟩

end QuantumComplexityTheory.Shallow2DBoundary.InClassLogCounterexample
