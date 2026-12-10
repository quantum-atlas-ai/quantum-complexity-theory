import QuantumComplexityTheory.Shallow2DBoundary.DeltaStar
import QuantumComplexityTheory.Shallow2DBoundary.CMINonneg

set_option autoImplicit false

/-!

# Unconditional nonnegativity of `δ_*`

`DeltaStar.lean` defines the `δ_*` functional of `DELTA-DECAY-P13.md` §1.1 as the
maximum of the classical conditional mutual information `I_p(A : C | B)` over the
pairwise-disjoint candidate triples, and records the conditional nonnegativity
statement `deltaStar_nonneg_of_forall_nonneg`: if every candidate value is nonnegative
then so is `δ_*`.  The hypothesis "every candidate value is nonnegative" is exactly the
classical strong subadditivity of the Shannon entropy at the candidate triples.
`CMINonneg.classicalCMI_nonneg` proves that inequality from `0 ≤ p` and the pairwise
disjointness of the triple.

This file joins the two, discharging the hypothesis of
`deltaStar_nonneg_of_forall_nonneg`:

`0 ≤ deltaStar p dist l` for every pointwise nonnegative classical distribution `p`,
every distance record `dist : Fin n → Fin n → ℕ` and every `l : ℕ`.

The two halves of the argument live in the two existing modules; nothing there is
redefined.  Because `IsDeltaCandidate` already stores the three disjointness
obligations (`hc.1 : Disjoint A B`, `hc.2.1 : Disjoint A C`,
`hc.2.2.1 : Disjoint B C`), the instantiation is immediate.

## Normalization

`CMINonneg.classicalCMI_nonneg` keeps the normalization `∑ p = 1` in its signature but
does not use it (the conditional laws are quotients of unnormalized marginals, so the
normalization cancels at every positive `p(a,b)`).  The main theorem
`deltaStar_nonneg` therefore carries the same `hsum`, so that it composes with that
lemma, and the strengthened statements `classicalCMI_nonneg_of_nonneg` and
`deltaStar_nonneg_of_pointwise_nonneg` drop it.  The first of the two is a verbatim
restatement of the proof of `classicalCMI_nonneg` with the unused hypothesis removed
(duplicated here rather than edited there, since this session may not modify existing
modules); the second instantiates the conditional bound with it.

Scope: this is the nonnegativity of `δ_*` only, i.e. that `δ_*` is a genuine maximum of
nonnegative quantities rather than a signed number.  It does not prove any decay or
upper bound of `δ_*` in `l`, does not produce a distribution with `0 < δ_*(l)`, does not
connect `p` with `‖ψ‖²` of a circuit state, and says nothing about the shallow-2d
simulation problem as a whole; in particular it does not touch `L9.47`, `P9.48` or
`P9.49`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### 1. Unconditional nonnegativity of `δ_*` -/

/-- **`δ_*` is nonnegative for every pointwise nonnegative distribution.**

`DeltaStar.deltaStar` is the maximum of `I_p(A : C | B)` over the candidate triples of
`IsDeltaCandidate` (and `0` when there is none), so it suffices that each candidate
value be nonnegative.  `IsDeltaCandidate` supplies the three pairwise disjointness
obligations, which is exactly the hypothesis of `classicalCMI_nonneg`; no covering
condition is needed and no set is required to be nonempty. -/
theorem deltaStar_nonneg {n : ℕ} (p : Prob n) (dist : Fin n → Fin n → ℕ) (l : ℕ)
    (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1) :
    0 ≤ deltaStar p dist l :=
  deltaStar_nonneg_of_forall_nonneg p dist l (fun A B C hc =>
    classicalCMI_nonneg p A B C hp hc.1 hc.2.1 hc.2.2.1 hsum)

/-! ### 2. Dropping the unused normalization

The normalization hypothesis of `classicalCMI_nonneg` is not used in its proof, so the
same bound holds for every pointwise nonnegative weight function.  The restatement
below repeats that proof verbatim (with `_hsum` removed) instead of editing the
existing module; it is used only to state the strengthened `δ_*` result. -/

/-- **The classical CMI is nonnegative without assuming normalization.**  Identical to
`CMINonneg.classicalCMI_nonneg` with the unused hypothesis `∑ z, p z = 1` removed:
`0 ≤ p` and pairwise disjoint `A`, `B`, `C` suffice. -/
theorem classicalCMI_nonneg_of_nonneg {n : ℕ} (p : Prob n) (A B C : Finset (Fin n))
    (hp : ∀ z, 0 ≤ p z) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    0 ≤ classicalCMI p A B C := by
  classical
  rw [classicalCMI_eq_average_klDiv p hp hAB hAC hBC]
  refine Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun a _ => ?_))
  by_cases hmAB : marginal p (A ∪ B) (combine A B a b) = 0
  · -- A vanishing weight makes the whole term vanish.
    simp [hmAB]
  · have hmABpos : 0 < marginal p (A ∪ B) (combine A B a b) :=
      lt_of_le_of_ne (marginal_nonneg p hp _ _) (Ne.symm hmAB)
    have hmBpos : 0 < marginal p B b :=
      marginal_pos_of_marginal_ab_pos p hp hAB hmABpos
    -- The two conditional laws are probability distributions on `C`.
    have hq1 : (∑ c : ↥C → Bool,
        marginal p (A ∪ B ∪ C) (glue3 A B C a b c) /
          marginal p (A ∪ B) (combine A B a b)) = 1 := by
      rw [← Finset.sum_div, sum_marginal_glue3 p hAB hAC hBC a b]
      exact div_self (ne_of_gt hmABpos)
    have hr1 : (∑ c : ↥C → Bool,
        marginal p (B ∪ C) (combine B C b c) / marginal p B b) = 1 := by
      rw [← Finset.sum_div, sum_marginal_combine p hBC b]
      exact div_self (ne_of_gt hmBpos)
    have hq0 : ∀ c : ↥C → Bool, 0 ≤
        marginal p (A ∪ B ∪ C) (glue3 A B C a b c) /
          marginal p (A ∪ B) (combine A B a b) :=
      fun c => div_nonneg (marginal_nonneg p hp _ _) (le_of_lt hmABpos)
    have hr0 : ∀ c : ↥C → Bool, 0 ≤
        marginal p (B ∪ C) (combine B C b c) / marginal p B b :=
      fun c => div_nonneg (marginal_nonneg p hp _ _) (marginal_nonneg p hp _ _)
    -- The support of the `(a,b)`-conditional law sits inside the `b`-conditional law.
    have hqr : ∀ c : ↥C → Bool,
        marginal p (A ∪ B ∪ C) (glue3 A B C a b c) /
            marginal p (A ∪ B) (combine A B a b) ≠ 0 →
          0 < marginal p (B ∪ C) (combine B C b c) / marginal p B b := by
      intro c hc
      have habc : marginal p (A ∪ B ∪ C) (glue3 A B C a b c) ≠ 0 := by
        intro hz
        exact hc (by rw [hz, zero_div])
      have hbc : marginal p (B ∪ C) (combine B C b c) ≠ 0 := by
        intro hz
        exact habc (marginal_union_eq_zero_of_bc p hp hAB hAC hBC a b c hz)
      exact div_pos (lt_of_le_of_ne (marginal_nonneg p hp _ _) (Ne.symm hbc)) hmBpos
    exact mul_nonneg (le_of_lt hmABpos) (klDiv_nonneg hq0 hr0 hqr hq1 hr1)

/-- **`δ_*` is nonnegative for every pointwise nonnegative weight function**, with no
normalization hypothesis at all.  This is `deltaStar_nonneg` with the unused
`∑ p = 1` removed, through `classicalCMI_nonneg_of_nonneg`. -/
theorem deltaStar_nonneg_of_pointwise_nonneg {n : ℕ} (p : Prob n)
    (dist : Fin n → Fin n → ℕ) (l : ℕ) (hp : ∀ z, 0 ≤ p z) :
    0 ≤ deltaStar p dist l :=
  deltaStar_nonneg_of_forall_nonneg p dist l (fun A B C hc =>
    classicalCMI_nonneg_of_nonneg p A B C hp hc.1 hc.2.1 hc.2.2.1)

end

end QuantumComplexityTheory.Shallow2DBoundary
