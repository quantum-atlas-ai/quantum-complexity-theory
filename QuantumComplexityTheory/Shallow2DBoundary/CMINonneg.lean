import QuantumComplexityTheory.Shallow2DBoundary.KLNonneg
import QuantumComplexityTheory.Shallow2DBoundary.AverageDeviationCMI

set_option autoImplicit false

/-!

# Nonnegativity of the classical conditional mutual information

`DeltaStar.lean` defines the classical conditional mutual information

`classicalCMI p A B C = H(A ∪ B) + H(B ∪ C) - H(B) - H(A ∪ B ∪ C)`

of a classical distribution `p` and three site sets, and records that the
unconditional nonnegativity `0 ≤ classicalCMI p A B C` (the strong subadditivity of the
Shannon entropy) is *not* proved there.  `CMIConditionalKL.lean` writes `classicalCMI`
as an average of conditional KL divergences (`L9.46`),

`I(A : C | B) = ∑_{b,a} p(a,b) · D(p(·|a,b) ‖ p(·|b))`,

with both conditional laws given by quotients of marginals of `p`.  This file combines
that identity with Gibbs' inequality `klDiv_nonneg` of `KLNonneg.lean` to obtain

`0 ≤ classicalCMI p A B C`.

## The route

Term by term in the double sum over `b` and `a`:

* if `p(a,b) = 0` the whole term is `0`, because the weight `p(a,b)` multiplies the KL
  divergence;
* if `p(a,b) > 0`, the two conditional laws are genuine probability distributions on
  the assignments to `C`:
  - `c ↦ p(a,b,c)/p(a,b)` sums to `1` by `sum_marginal_glue3` (the `C`-fibre of the
    `A ∪ B ∪ C`-marginal sums to the `A ∪ B`-marginal), and is nonnegative;
  - `c ↦ p(b,c)/p(b)` sums to `1` by `sum_marginal_combine` (the `C`-fibre of the
    `B ∪ C`-marginal sums to the `B`-marginal, proved here), and is nonnegative;
  - the support hypothesis of `klDiv_nonneg` holds automatically: `p(a,b,c) ≠ 0` forces
    `p(b,c) ≠ 0` by `marginal_union_eq_zero_of_bc`, and nonnegativity upgrades this to
    `0 < p(b,c)`; positivity of `p(b)` follows from positivity of `p(a,b)`.

Each summand is therefore a nonnegative coefficient times a nonnegative KL divergence,
and the double sum is nonnegative.

## Hypotheses and scope

The distribution `p` only needs to be pointwise nonnegative (`hp`).  The normalization
`∑ p = 1` (`hsum`) is kept in the signature for the intended probabilistic reading but
is **not used**: the conditional laws are quotients of unnormalized marginals, so their
normalization cancels at every positive `p(a,b)`.  The regions `A`, `B`, `C` must be
pairwise disjoint so that an assignment on `A ∪ B ∪ C` splits into `(a,b,c)`; they need
not cover all sites.

This is an **information inequality**: it says nothing about the decay of the
shallow-2d `δ_*` functional.  In particular it does not reintroduce the `δ_*` statements
of `DeltaStar.lean` with hypotheses discharged, does not prove `L9.47`, `P9.48` or
`P9.49`, and is not an independent evaluation.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-! ### 1. Two bookkeeping lemmas about marginals -/

/-- **Restriction of a union assignment to its second piece.**  Definitional, since
`restrictBits` only reads the underlying bit string. -/
theorem restrictU_restrictBits {S T : Finset (Fin n)} (z : BitString n) :
    restrictU S T (restrictBits (S ∪ T) z) = restrictBits T z := rfl

/-- **The `C`-fibre of the `B ∪ C`-marginal sums to the `B`-marginal.**  The two-region
counterpart of `sum_marginal_glue3`: summing the marginal of `p` on `B ∪ C` over the
`C`-assignments at a fixed `B`-assignment recovers the marginal on `B`. -/
theorem sum_marginal_combine (p : Prob n) {B C : Finset (Fin n)} (hBC : Disjoint B C)
    (b : ↥B → Bool) :
    ∑ c : ↥C → Bool, marginal p (B ∪ C) (combine B C b c) = marginal p B b := by
  classical
  -- The sum over `c` is the sum against the `B ∪ C`-marginal of the indicator of
  -- "the restriction to `B` is `b`".
  have h1 : (∑ c : ↥C → Bool, marginal p (B ∪ C) (combine B C b c))
      = ∑ y : ↥(B ∪ C) → Bool,
          marginal p (B ∪ C) y * (if restrictT B C y = b then (1 : ℝ) else 0) := by
    have hcollapse : (∑ b' : ↥B → Bool, ∑ c : ↥C → Bool,
        marginal p (B ∪ C) (combine B C b' c) * (if b' = b then (1 : ℝ) else 0))
        = ∑ c : ↥C → Bool, marginal p (B ∪ C) (combine B C b c) := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        exact Finset.sum_eq_zero (fun c _ => by simp [hb'])
      · intro h
        exact absurd (Finset.mem_univ b) h
    rw [← hcollapse]
    rw [← sum_pi_union hBC
      (f := fun b' c =>
        marginal p (B ∪ C) (combine B C b' c) * (if b' = b then (1 : ℝ) else 0))]
    exact Finset.sum_congr rfl (fun y _ => by rw [combine_restrict hBC])
  rw [h1, sum_marginal_mul p (B ∪ C)
    (fun y => if restrictT B C y = b then (1 : ℝ) else 0)]
  -- Reading the union restriction through `B` is reading `z` on `B`.
  have hcomp : ∀ z : BitString n,
      restrictT B C (restrictBits (B ∪ C) z) = restrictBits B z := fun _ => rfl
  simp only [hcomp]
  rw [← sum_marginal_mul p B (fun y => if y = b then (1 : ℝ) else 0)]
  rw [Finset.sum_eq_single b]
  · simp
  · intro y _ hy
    simp [hy]
  · intro h
    exact absurd (Finset.mem_univ b) h

/-- **A positive `A ∪ B`-marginal forces a positive `B`-marginal.**  A witness of the
`A ∪ B`-marginal is a mass `p z` whose `B`-restriction is `b`, and is at most the
`B`-marginal there. -/
theorem marginal_pos_of_marginal_ab_pos (p : Prob n) (hp : ∀ z, 0 ≤ p z)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) {a : ↥A → Bool} {b : ↥B → Bool}
    (h : 0 < marginal p (A ∪ B) (combine A B a b)) : 0 < marginal p B b := by
  classical
  have hex : ∃ e : ComplAssign (A ∪ B),
      0 < p (glueBits (A ∪ B) (combine A B a b) e) := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have hle : marginal p (A ∪ B) (combine A B a b) ≤ 0 := by
      rw [marginal_apply]
      exact Finset.sum_nonpos (fun e _ => hcon e)
    linarith
  obtain ⟨e, he⟩ := hex
  have hzB : restrictBits B (glueBits (A ∪ B) (combine A B a b) e) = b := by
    rw [← restrictU_restrictBits (S := A) (T := B)
        (z := glueBits (A ∪ B) (combine A B a b) e),
      restrictBits_glueBits_eq, restrictU_combine hAB]
  have hle := le_marginal_of_nonneg p hp B (glueBits (A ∪ B) (combine A B a b) e)
  rw [hzB] at hle
  linarith

/-! ### 2. Nonnegativity of the classical CMI -/

/-- **The classical conditional mutual information is nonnegative** (strong
subadditivity of the Shannon entropy, in information form).

For a nonnegative distribution `p` and pairwise disjoint regions `A`, `B`, `C` (not
necessarily covering all sites), `0 ≤ I_p(A : C | B)`.  The proof rewrites the CMI as
the average of conditional KL divergences (`L9.46`) and applies `klDiv_nonneg` term by
term; the normalization `hsum` is not used. -/
theorem classicalCMI_nonneg {n : ℕ} (p : Prob n) (A B C : Finset (Fin n))
    (hp : ∀ z, 0 ≤ p z) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (_hsum : ∑ z, p z = 1) : 0 ≤ classicalCMI p A B C := by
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

end

end QuantumComplexityTheory.Shallow2DBoundary
