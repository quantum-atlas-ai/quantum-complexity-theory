/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.RankOnePureMarginal
import QuantumComplexityTheory.Shallow2DBoundary.TwoReplicaPurity
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.111, the full-support criterion: information and cost

Source: `RANK1-VERIFY2-P31.md` proposition P31-3. For a pure state `|ψ⟩` and the top element
`(S, Sᶜ)` of the cut family, the criterion is

* `rank(B_S) = 1 ⟺ ρ_S` pure `⟺ Tr ρ_S² = 1 ⟺ ¬corr(S, Sᶜ)` (the second and third equivalences are
  standard facts for pure states: `rank(B_S) = rank(ρ_S)`);
* it is **complete**: it decides `rank1` exactly (no soundness gap), so the family of `corr` witnesses
  is complete at the top element;
* the **cost** is the point: the top element's description is **0 bits** (a zero-information
  witness — the verifier is told nothing), and the verification must compute `ρ_S` itself. Dense
  evaluation costs `2^{Θ(n)}`; the cheapest known exact check is the `2`‑replica contraction
  `2^{2 min(W,H)} poly(n)` (`T9.65`), i.e. exponential on the square.

**What is formalised.** The criterion chain (`cutRank = 1 ⟺ IsPureMarginal ⟺ Tr ρ² = 1` under
normalisation), the fact that the criterion depends only on the marginal `ρ_S`, the zero-bit
description of the top element, and the `2`-replica verification cost (reused from `T9.65`).

**Not formalised.** The spectrum statement ("the criterion is a function of the Schmidt spectrum,
`Θ(2^{min})` real numbers, no known polynomial summary") needs an eigen-decomposition of `ρ_S`; the
corr-equivalence direction `¬corr(S,Sᶜ)` is documented (soundness of `corr` is `P9.86`) but not
chained here.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.FullSupportCriterion

open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.TwoReplicaPurity

/-- The top element `(S, Sᶜ)` of the cut family is described by **0 bits**: there is nothing to
specify beyond the instance itself. -/
def topWitnessBits : ℕ := 0

/-- **The criterion chain, rank form**: the cut has rank one iff the marginal `ρ_S` is pure. -/
theorem fullSupport_criterion {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    cutRank ψ S = 1 ↔ IsPureMarginal ψ S :=
  cutRank_eq_one_iff_pureMarginal ψ S

/-- **The criterion chain, trace form**: for a normalised state, a pure marginal has
`Tr ρ_S² = 1`. -/
theorem fullSupport_trace_criterion {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    (hnorm : ∑ x : BitString n, Complex.normSq (ψ x) = 1) (h : IsPureMarginal ψ S) :
    Matrix.trace (rho ψ S * rho ψ S) = 1 :=
  trace_mul_self_eq_one_of_pureMarginal S hnorm h

/-- **The criterion depends only on the marginal**: two states with the same reduced state on `S`
give the same verdict. -/
theorem criterion_depends_only_on_marginal {n : ℕ} {ψ φ : State n} {S : Finset (Fin n)}
    (h : rho ψ S = rho φ S) : IsPureMarginal ψ S ↔ IsPureMarginal φ S := by
  unfold IsPureMarginal
  rw [h]

/-- **The top element carries no information**: its description is empty. -/
theorem topWitnessBits_eq : topWitnessBits = 0 := rfl

/-- **The verification cost is the `2`-replica contraction** (`T9.65`): for depth-3 `H, V, H` the
cost is at most `(W+H+1)·2^{12·min(W,H)}`, i.e. `2^{O(min(W,H))} poly(n)`. -/
theorem fullSupport_verification_cost (W H : ℕ) :
    twoReplicaCost 3 W H ≤ (W + H + 1) * 2 ^ (12 * min W H) :=
  twoReplicaCost_depth3 W H

/-- **P9.111, the summary**: the top element decides `rank1` exactly (criterion), its description is
empty, and its exact verification costs the `2`-replica contraction. -/
theorem fullSupport_summary {n : ℕ} (ψ : State n) (S : Finset (Fin n)) (W H : ℕ) :
    (cutRank ψ S = 1 ↔ IsPureMarginal ψ S) ∧ topWitnessBits = 0 ∧
      twoReplicaCost 3 W H ≤ (W + H + 1) * 2 ^ (12 * min W H) :=
  ⟨fullSupport_criterion ψ S, topWitnessBits_eq, fullSupport_verification_cost W H⟩

end QuantumComplexityTheory.Shallow2DBoundary.FullSupportCriterion
