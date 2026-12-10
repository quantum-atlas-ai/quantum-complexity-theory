import QuantumComplexityTheory.Shallow2DBoundary.DeltaStar
import QuantumComplexityTheory.Shallow2DBoundary.Rank

set_option autoImplicit false

/-!

# Marginals as sums over full bit strings, and the entropy of a marginal

`DeltaStar.lean` defines the marginal `marginal p S` of a classical distribution
`p : BitString n → ℝ` on a site set `S`, and the region entropy
`regionEntropy p S = shannonEntropy (marginal p S)`.  The inventory row `L9.46`
("the CMI is the average of a conditional KL", source `P20-L2`) needs two
bookkeeping facts that are missing there:

* **the weighted marginal identity**
  `∑ a : ↥S → Bool, marginal p S a * f a = ∑ z, p z * f (restrict a z)`,
  i.e. a sum against the marginal is a sum over all bit strings read through the
  restriction `restrictBits S z`;
* **the entropy of a marginal, written as a sum over full bit strings**
  `regionEntropy p S = -∑ z, p z * log (marginal p S (restrictBits S z))`.

The second is the form used in `L9.46`: expanding the four region entropies of
`classicalCMI` turns the conditional mutual information into a single weighted
sum of logarithms of marginals.

Both identities are reindexings along the cut bijection `cutSplitEquiv S` of
`Density.lean`; no probability, positivity or normalization hypothesis is needed.

The file also records the two elementary consequences of nonnegativity that the
zero cases of `L9.46` require: a single mass `p z` is at most the marginal of
`p` at the restriction of `z` (`le_marginal_of_nonneg`), hence a positive mass
gives a positive marginal (`marginal_pos_of_pos`).  These are used to show that
a product of marginals may be divided by when the weight `p z` is positive.

Scope: only these marginal identities.  Nothing here defines or proves the
`L9.46` conditional-KL expansion itself, the averaged-deviation bound `L9.47`,
or any statement about the shallow-2d problem beyond this bookkeeping.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-! ### 1. The weighted marginal identity -/

/-- **The marginal, as its defining sum.**  Definitional unfolding of
`marginal p S a` into the sum over the complement of `S`. -/
theorem marginal_apply (p : Prob n) (S : Finset (Fin n)) (a : ↥S → Bool) :
    marginal p S a = ∑ c : ComplAssign S, p (glueBits S a c) := rfl

/-- **A sum against the marginal is a sum over all bit strings.**  Reindexing the
pair `(a, c)` of an assignment on `S` and one on its complement along the cut
bijection `cutSplitEquiv S` identifies `glueBits S a c` with a full bit string
`z`, whose restriction to `S` is `a`. -/
theorem sum_marginal_mul (p : Prob n) (S : Finset (Fin n))
    (f : (↥S → Bool) → ℝ) :
    (∑ a : ↥S → Bool, marginal p S a * f a)
      = ∑ z : BitString n, p z * f (restrictBits S z) := by
  classical
  have hsplit : (∑ a : ↥S → Bool, marginal p S a * f a)
      = ∑ a : ↥S → Bool, ∑ c : ComplAssign S, p (glueBits S a c) * f a := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    unfold marginal
    rw [Finset.sum_mul]
  rw [hsplit, ← Fintype.sum_prod_type
    (f := fun q : (↥S → Bool) × ComplAssign S => p (glueBits S q.1 q.2) * f q.1)]
  refine Fintype.sum_equiv (cutSplitEquiv S) _ _ (fun q => ?_)
  obtain ⟨a, c⟩ := q
  have h : restrictBits S (glueBits S a c) = a := by
    funext r
    rw [restrictBits, glueBits, dite_eq_left r.2]
  show p (glueBits S a c) * f a = p (glueBits S a c) * f (restrictBits S (glueBits S a c))
  rw [h]

/-- **The entropy of a marginal, expanded over full bit strings.**  The defining
sum of `shannonEntropy (marginal p S)` is reindexed with `sum_marginal_mul`. -/
theorem regionEntropy_eq_neg_sum (p : Prob n) (S : Finset (Fin n)) :
    regionEntropy p S
      = -∑ z : BitString n, p z * Real.log (marginal p S (restrictBits S z)) := by
  unfold regionEntropy shannonEntropy
  rw [sum_marginal_mul p S (fun a => Real.log (marginal p S a))]

/-! ### 2. Nonnegativity: single masses against marginals -/

/-- **Gluing back the two restrictions of a bit string.**  The cut bijection of
`Density.lean` is a bijection, and here is the concrete round trip: filling the
complement of `S` with the values that `z` takes there recovers `z`. -/
theorem glueBits_restrictBits (S : Finset (Fin n)) (z : BitString n) :
    glueBits S (restrictBits S z) (fun (q : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S))) => z q.1) = z := by
  funext q
  by_cases h : q ∈ S
  · rw [glueBits, dite_eq_left h]
    rfl
  · rw [glueBits, dite_eq_right h]

/-- **A single mass is at most the marginal at the restriction of that string.**
For a nonnegative distribution, the summand `p z` is one of the terms of the
sum defining `marginal p S (restrictBits S z)`. -/
theorem le_marginal_of_nonneg (p : Prob n) (hp : ∀ z, 0 ≤ p z)
    (S : Finset (Fin n)) (z : BitString n) :
    p z ≤ marginal p S (restrictBits S z) := by
  classical
  have hterm : p z
      = p (glueBits S (restrictBits S z) (fun (q : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S))) => z q.1)) := by
    rw [glueBits_restrictBits]
  rw [hterm, marginal_apply]
  exact Finset.single_le_sum
    (f := fun c : ComplAssign S => p (glueBits S (restrictBits S z) c))
    (fun _ _ => hp _) (Finset.mem_univ (fun (q : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S))) => z q.1))

/-- **A positive mass gives a positive marginal.** -/
theorem marginal_pos_of_pos (p : Prob n) (hp : ∀ z, 0 ≤ p z)
    (S : Finset (Fin n)) {z : BitString n} (hz : 0 < p z) :
    0 < marginal p S (restrictBits S z) :=
  lt_of_lt_of_le hz (le_marginal_of_nonneg p hp S z)

end

end QuantumComplexityTheory.Shallow2DBoundary
