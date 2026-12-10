import QuantumComplexityTheory.Shallow2DBoundary.TripleSum

set_option autoImplicit false

/-!

# `L9.46`: the classical CMI is an average of conditional KL divergences

This file formalizes inventory row `L9.46` (source document `P20-L2`, quoted in
`PAPER-STRUCTURED-v20.md` §9.26.2):

> **Lemma L9.46.** For any joint distribution `p(a,b,c)`,
> `I(A : C | B) = ∑_{a,b} p(a,b) D(p(·|a,b) ‖ p(·|b))`.

Here `I(A : C | B)` is `classicalCMI p A B C`, the Shannon-entropy combination
`H(A ∪ B) + H(B ∪ C) - H(B) - H(A ∪ B ∪ C)` of `DeltaStar.lean`, and
`D(q ‖ q')` is `klDiv` of `MultiplicativeToKL.lean`.
The conditional laws are expressed through the marginals of `p`:

* `p(a,b)` is `marginal p (A ∪ B)` at `combine A B a b`,
* `p(·|a,b)` is `c ↦ marginal p (A ∪ B ∪ C) (glue3 a b c) / p(a,b)`,
* `p(·|b)` is `c ↦ marginal p (B ∪ C) (combine B C b c) / marginal p B b`.

## The route

The proof goes through a single intermediate sum over all bit strings, the
"triple-sum identity" of the task description:

1. (`classicalCMI_eq_sum_weight`) Expanding the four region entropies with
   `regionEntropy_eq_neg_sum` turns `classicalCMI` into the weighted sum
   `∑ z, p z · log (p_S(z) · p_B(z) / (p_AB(z) · p_BC(z)))` of the marginals at
   `restrictBits` of `z`.  The pointwise combination of logarithms uses
   `Real.log_mul` and `Real.log_div`; a zero weight `p z = 0` makes the term
   vanish on both sides, and for `p z > 0` the four marginals are positive by
   `le_marginal_of_nonneg`.
2. (`average_klDiv_eq_sum_weight`, in `TripleSum.lean`) Expanding each `klDiv`,
   splitting the sum over `A ∪ B ∪ C` into three nested sums (`sum_glue3`), and
   identifying the summand pointwise with the same weight `cmiWeight`, the
   conditional-KL average is the very same weighted sum.  The two cases of
   `div_div_div_eq` and `mul_div_self_of_eq_zero` handle zeros: the denominator
   `p(a,b)` may be zero only when `p(abc)` is, by `marginal_union_eq_zero_of`.
3. Both sides are therefore equal to the same sum over bit strings.

## Hypotheses and scope

The only hypothesis on `p` is pointwise nonnegativity `∀ z, 0 ≤ p z` (a
probability distribution is the intended case; normalization to `∑ p = 1` is
never used).  The three regions must be pairwise disjoint so that an assignment
on `A ∪ B ∪ C` splits into `(a, b, c)`; they are **not** required to cover all
sites, matching the `δ_*` candidate triples of `DELTA-DECAY-P13.md` §1.1 (the
sites outside `A ∪ B ∪ C` are summed out in every marginal).

The file proves only the identity `L9.46`.  The averaged-deviation bound `L9.47`,
the conditional exponential bound `P9.48`, the Birkhoff condition `P9.49`, and
any statement about the shallow-2d problem as a whole are outside its scope;
there is no claim of an independent evaluation.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-! ### 1. The CMI as a single weighted sum of logarithms -/

/-- **`L9.46`, entropy side.**  The classical conditional mutual information is the
weighted sum over all bit strings of `p z` times the logarithm of
`p(ABC) · p(B) / (p(AB) · p(BC))`, each marginal evaluated at the restriction of
`z`.

No disjointness of `A`, `B`, `C` is used: the identity is a rearrangement of the
four `regionEntropy` sums through `regionEntropy_eq_neg_sum`. -/
theorem classicalCMI_eq_sum_weight (p : Prob n) (hp : ∀ z, 0 ≤ p z)
    (A B C : Finset (Fin n)) :
    classicalCMI p A B C
      = ∑ z : BitString n, p z * cmiWeight p A B C (restrictBits (A ∪ B ∪ C) z) := by
  classical
  have hcombine : classicalCMI p A B C
      = ∑ z : BitString n,
          (p z * Real.log (marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) z))
            + p z * Real.log (marginal p B (restrictBits B z))
            - p z * Real.log (marginal p (A ∪ B) (restrictBits (A ∪ B) z))
            - p z * Real.log (marginal p (B ∪ C) (restrictBits (B ∪ C) z))) := by
    unfold classicalCMI
    rw [regionEntropy_eq_neg_sum p (A ∪ B), regionEntropy_eq_neg_sum p (B ∪ C),
      regionEntropy_eq_neg_sum p B, regionEntropy_eq_neg_sum p (A ∪ B ∪ C)]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    ring
  rw [hcombine]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  by_cases hz : p z = 0
  · simp [hz]
  · have hzpos : 0 < p z := lt_of_le_of_ne (hp z) (Ne.symm hz)
    have hS := marginal_pos_of_pos p hp (A ∪ B ∪ C) hzpos
    have hB := marginal_pos_of_pos p hp B hzpos
    have hAB := marginal_pos_of_pos p hp (A ∪ B) hzpos
    have hBC := marginal_pos_of_pos p hp (B ∪ C) hzpos
    have hlogs : Real.log (marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) z))
          + Real.log (marginal p B (restrictBits B z))
          - Real.log (marginal p (A ∪ B) (restrictBits (A ∪ B) z))
          - Real.log (marginal p (B ∪ C) (restrictBits (B ∪ C) z))
        = Real.log (marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) z)
            * marginal p B (restrictBits B z)
            / (marginal p (A ∪ B) (restrictBits (A ∪ B) z)
              * marginal p (B ∪ C) (restrictBits (B ∪ C) z))) := by
      have h1 : Real.log (marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) z))
            + Real.log (marginal p B (restrictBits B z))
          = Real.log (marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) z)
              * marginal p B (restrictBits B z)) :=
        (Real.log_mul (ne_of_gt hS) (ne_of_gt hB)).symm
      have h2 : Real.log (marginal p (A ∪ B) (restrictBits (A ∪ B) z))
            + Real.log (marginal p (B ∪ C) (restrictBits (B ∪ C) z))
          = Real.log (marginal p (A ∪ B) (restrictBits (A ∪ B) z)
              * marginal p (B ∪ C) (restrictBits (B ∪ C) z)) :=
        (Real.log_mul (ne_of_gt hAB) (ne_of_gt hBC)).symm
      have h3 : Real.log (marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) z)
              * marginal p B (restrictBits B z))
            - Real.log (marginal p (A ∪ B) (restrictBits (A ∪ B) z)
              * marginal p (B ∪ C) (restrictBits (B ∪ C) z))
          = Real.log (marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) z)
              * marginal p B (restrictBits B z)
              / (marginal p (A ∪ B) (restrictBits (A ∪ B) z)
                * marginal p (B ∪ C) (restrictBits (B ∪ C) z))) :=
        (Real.log_div (ne_of_gt (mul_pos hS hB)) (ne_of_gt (mul_pos hAB hBC))).symm
      calc Real.log (marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) z))
              + Real.log (marginal p B (restrictBits B z))
              - Real.log (marginal p (A ∪ B) (restrictBits (A ∪ B) z))
              - Real.log (marginal p (B ∪ C) (restrictBits (B ∪ C) z))
          = (Real.log (marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) z))
                + Real.log (marginal p B (restrictBits B z)))
              - (Real.log (marginal p (A ∪ B) (restrictBits (A ∪ B) z))
                + Real.log (marginal p (B ∪ C) (restrictBits (B ∪ C) z))) := by ring
        _ = _ := by rw [h1, h2]
        _ = _ := h3
    rw [show p z * Real.log (marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) z))
            + p z * Real.log (marginal p B (restrictBits B z))
            - p z * Real.log (marginal p (A ∪ B) (restrictBits (A ∪ B) z))
            - p z * Real.log (marginal p (B ∪ C) (restrictBits (B ∪ C) z))
          = p z * (Real.log (marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) z))
            + Real.log (marginal p B (restrictBits B z))
            - Real.log (marginal p (A ∪ B) (restrictBits (A ∪ B) z))
            - Real.log (marginal p (B ∪ C) (restrictBits (B ∪ C) z))) from by ring,
      hlogs]
    simp only [cmiWeight, projB_restrictBits, projAB_restrictBits, projBC_restrictBits]

/-! ### 2. The main identity -/

/-- **`L9.46`: the CMI is an average of conditional KL divergences.**

For a nonnegative distribution `p` and pairwise disjoint regions `A`, `B`, `C`
(not necessarily covering all sites),

`I(A : C | B) = ∑_{b,a} p(a,b) · D(p(·|a,b) ‖ p(·|b))`,

where `D` is `klDiv` and the two conditional laws are the marginals of `p`
conditioned on `(a,b)` and on `b`, as in the source statement.  The zeros are
handled by Mathlib's conventions `Real.log 0 = 0` and `x / 0 = 0`, so no
positivity of any individual conditional probability is assumed. -/
theorem classicalCMI_eq_average_klDiv (p : Prob n) (hp : ∀ z, 0 ≤ p z)
    {A B C : Finset (Fin n)} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) :
    classicalCMI p A B C
      = ∑ b : ↥B → Bool, ∑ a : ↥A → Bool,
          marginal p (A ∪ B) (combine A B a b) *
            klDiv
              (fun c : ↥C → Bool =>
                marginal p (A ∪ B ∪ C) (glue3 A B C a b c)
                  / marginal p (A ∪ B) (combine A B a b))
              (fun c : ↥C → Bool =>
                marginal p (B ∪ C) (combine B C b c) / marginal p B b) :=
  (classicalCMI_eq_sum_weight p hp A B C).trans
    (average_klDiv_eq_sum_weight p A B C hp hAB hAC hBC).symm

end

end QuantumComplexityTheory.Shallow2DBoundary
