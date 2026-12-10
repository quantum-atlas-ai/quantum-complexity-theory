import QuantumComplexityTheory.Shallow2DBoundary.DeltaStar
import QuantumComplexityTheory.Shallow2DBoundary.AverageDeviationCMI
import QuantumComplexityTheory.Shallow2DBoundary.PiSplit

set_option autoImplicit false

/-!

# `P9.48`: the conditional exponential bound from `(H3)`

This file formalizes the conditional step of inventory row `P9.48` (source document
`P20-1`, quoted in `PAPER-STRUCTURED-v20.md` §9.26.3):

> **Proposition P9.48.** If `(H3)` there are `A₀ < ∞` and `ρ ∈ (0,1)` such that for
> every tripartition `(A,B,C)` with `dist_∞(A,C) ≥ l`
> `∑_{a,b} p(a,b) · dev(a,b) ≤ A₀ ρ^l`, then `δ_*(l) ≤ A₀ ρ^l`.

The two hypotheses `(H1)` (an exact column MPD) and `(H2)` (a spectral gap of the
period-2 block transfer matrix) are **not** used by the proof: they are part of the
source's condition list, but the implication proved here is exactly
`(H3) ⇒ δ_*(l) ≤ A₀ ρ^l`.  This is the correction recorded in
`PAPER-ISSUES-R397.md` (M4): the proof only consumes `(H3)`.

## The route

The candidate triples of `δ_*` are `IsDeltaCandidate dist l A B C`: pairwise
disjointness together with `l ≤ distInf dist A C`.  For such a triple the two inputs
are already available:

* `classicalCMI_le_sum_marginal_mul_deviation` (`L9.47`, `AverageDeviationCMI.lean`)
  gives `I_p(A : C | B) ≤ ∑_{b,a} p(a,b) · dev(a,b)` from nonnegativity of `p`;
* `(H3)` bounds that very sum by `A₀ ρ^l`.

Hence `deltaStar_le_of_H3`:

* if `candidates n dist l` is empty, `deltaStar_eq_zero_of_empty_candidates` gives
  `δ_* = 0 ≤ A₀ ρ^l`;
* otherwise `deltaStar_eq_max'` writes `δ_*` as the maximum of `candidateValues`, and
  `Finset.max'_le` plus the two displayed steps bounds every candidate value.

The optional uniform version `(H3-unif)`, `dev(a,b) ≤ A₀ ρ^l` for every `a, b`, is
also recorded: it implies `(H3)` once `p` is normalized (`∑ p = 1`), because the
weights `p(a,b)` of the `A ∪ B`-marginal sum to the total mass `∑ p`.  The numerical
fact from the source is that `(H3-unif)` **fails** for the intended class while
`(H3-avg)` holds; only the implication is formalized here.

## Scope

Only the step `(H3) ⇒ δ_*(l) ≤ A₀ ρ^l` of `P9.48`.  The exact column MPD `(H1)`,
the spectral gap `(H2)`, the Birkhoff sufficient condition `P9.49`, the numerical
`(H3-unif)`/`(H3-avg)` discussion and any statement about the shallow-2d problem as a
whole are outside this module.  No independent evaluation is claimed and nothing
here asserts an unconditional decay of `δ_*`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-- **`P9.48`, the conditional exponential bound.**  Assume `(H3)`: on every
candidate triple, the `p(a,b)`-weighted average of the multiplicative deviations is at
most `A₀ ρ^l`.  Then `δ_*(l) ≤ A₀ ρ^l`.

The hypotheses on `p` are only pointwise nonnegativity and `A₀ ≥ 0`, `ρ^l ≥ 0`; no
normalization of `p` is needed, because `(H3)` is taken as the explicit analytic
input.  `(H1)` and `(H2)` do not appear. -/
theorem deltaStar_le_of_H3 {n : ℕ} (p : Prob n) (dist : Fin n → Fin n → ℕ) (l : ℕ)
    {A₀ ρ : ℝ} (hp : ∀ z, 0 ≤ p z)
    (hA0 : 0 ≤ A₀) (hρ : 0 ≤ ρ ^ l)
    (hH3 : ∀ A B C : Finset (Fin n), IsDeltaCandidate dist l A B C →
      ∑ b : ↥B → Bool, ∑ a : ↥A → Bool,
          marginal p (A ∪ B) (combine A B a b) * deviation p A B C a b
        ≤ A₀ * ρ ^ l) :
    deltaStar p dist l ≤ A₀ * ρ ^ l := by
  by_cases hne : (candidates n dist l).Nonempty
  · -- Nonempty candidate set: bound the maximum of the candidate values.
    rw [deltaStar_eq_max' p dist l hne]
    refine Finset.max'_le _ _ _ ?_
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    have hc : IsDeltaCandidate dist l q.1 q.2.1 q.2.2 := (mem_candidates dist l q).mp hq
    exact (classicalCMI_le_sum_marginal_mul_deviation p hp hc.1 hc.2.1 hc.2.2.1).trans
      (hH3 q.1 q.2.1 q.2.2 hc)
  · -- Empty candidate set: `δ_* = 0`, and `A₀ ρ^l ≥ 0`.
    have hempty : candidates n dist l = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      exact hne ⟨q, hq⟩
    rw [deltaStar_eq_zero_of_empty_candidates p dist l hempty]
    exact mul_nonneg hA0 hρ

/-- **`(H3-unif) ⇒ (H3)`.**  If every deviation `dev(a,b)` is at most `A₀ ρ^l`
(equivalently, the maximum over `(a,b)` is), then the `p(a,b)`-weighted average of the
deviations is at most `A₀ ρ^l` **provided `p` is normalized**.  The normalization is
used only to evaluate the total weight `∑_{a,b} p(a,b)` of the `A ∪ B`-marginal: by
`sum_marginal` it equals `∑ z, p z`.

Without normalization the conclusion would be `(∑ z, p z) · A₀ ρ^l`; the source
statement works with probability distributions, so `∑ p = 1` is recorded explicitly
rather than built into `Prob n`. -/
theorem sum_marginal_mul_deviation_le_of_unif {n : ℕ} (p : Prob n)
    (dist : Fin n → Fin n → ℕ) (l : ℕ) {A₀ ρ : ℝ}
    (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z : BitString n, p z = 1)
    (hH3unif : ∀ A B C : Finset (Fin n), IsDeltaCandidate dist l A B C →
      ∀ (a : ↥A → Bool) (b : ↥B → Bool), deviation p A B C a b ≤ A₀ * ρ ^ l) :
    ∀ A B C : Finset (Fin n), IsDeltaCandidate dist l A B C →
      ∑ b : ↥B → Bool, ∑ a : ↥A → Bool,
          marginal p (A ∪ B) (combine A B a b) * deviation p A B C a b
        ≤ A₀ * ρ ^ l := by
  intro A B C hc
  -- The weights `p(a,b)` over the `A ∪ B`-marginal sum to the total mass `∑ p = 1`.
  have hmass : ∑ b : ↥B → Bool, ∑ a : ↥A → Bool,
      marginal p (A ∪ B) (combine A B a b) = 1 := by
    calc ∑ b : ↥B → Bool, ∑ a : ↥A → Bool, marginal p (A ∪ B) (combine A B a b)
        = ∑ a : ↥A → Bool, ∑ b : ↥B → Bool,
            marginal p (A ∪ B) (combine A B a b) := Finset.sum_comm
      _ = ∑ x : ↥(A ∪ B) → Bool, marginal p (A ∪ B) x := by
          rw [← sum_pi_union hc.1]
          exact Finset.sum_congr rfl (fun x _ => by rw [combine_restrict hc.1 x])
      _ = ∑ z : BitString n, p z := sum_marginal p (A ∪ B)
      _ = 1 := hsum
  -- Bound the deviation pointwise and factor out the total weight.
  calc ∑ b : ↥B → Bool, ∑ a : ↥A → Bool,
          marginal p (A ∪ B) (combine A B a b) * deviation p A B C a b
      ≤ ∑ b : ↥B → Bool, ∑ a : ↥A → Bool,
          marginal p (A ∪ B) (combine A B a b) * (A₀ * ρ ^ l) := by
        refine Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun a _ => ?_))
        exact mul_le_mul_of_nonneg_left (hH3unif A B C hc a b)
          (marginal_nonneg p hp (A ∪ B) (combine A B a b))
    _ = (∑ b : ↥B → Bool, ∑ a : ↥A → Bool,
          marginal p (A ∪ B) (combine A B a b)) * (A₀ * ρ ^ l) := by
        rw [show (∑ b : ↥B → Bool, ∑ a : ↥A → Bool,
              marginal p (A ∪ B) (combine A B a b) * (A₀ * ρ ^ l))
            = ∑ b : ↥B → Bool, (∑ a : ↥A → Bool,
              marginal p (A ∪ B) (combine A B a b)) * (A₀ * ρ ^ l) from
          Finset.sum_congr rfl (fun b _ =>
            (Finset.sum_mul Finset.univ
              (fun a : ↥A → Bool => marginal p (A ∪ B) (combine A B a b))
              (A₀ * ρ ^ l)).symm)]
        exact (Finset.sum_mul Finset.univ
          (fun b : ↥B → Bool => ∑ a : ↥A → Bool,
            marginal p (A ∪ B) (combine A B a b)) (A₀ * ρ ^ l)).symm
    _ = A₀ * ρ ^ l := by rw [hmass, one_mul]

/-- **`P9.48` with the uniform hypothesis `(H3-unif)`.**  Pointwise
`dev(a,b) ≤ A₀ ρ^l` on every candidate triple implies `δ_*(l) ≤ A₀ ρ^l` for a
normalized nonnegative `p`.  The source notes that `(H3-unif)` fails for the intended
circuit class, so this corollary is only the formal implication; the numerical
discussion lives outside Lean. -/
theorem deltaStar_le_of_H3_unif {n : ℕ} (p : Prob n) (dist : Fin n → Fin n → ℕ)
    (l : ℕ) {A₀ ρ : ℝ} (hp : ∀ z, 0 ≤ p z)
    (hsum : ∑ z : BitString n, p z = 1) (hA0 : 0 ≤ A₀) (hρ : 0 ≤ ρ ^ l)
    (hH3unif : ∀ A B C : Finset (Fin n), IsDeltaCandidate dist l A B C →
      ∀ (a : ↥A → Bool) (b : ↥B → Bool), deviation p A B C a b ≤ A₀ * ρ ^ l) :
    deltaStar p dist l ≤ A₀ * ρ ^ l :=
  deltaStar_le_of_H3 p dist l hp hA0 hρ
    (sum_marginal_mul_deviation_le_of_unif p dist l hp hsum hH3unif)

end

end QuantumComplexityTheory.Shallow2DBoundary
