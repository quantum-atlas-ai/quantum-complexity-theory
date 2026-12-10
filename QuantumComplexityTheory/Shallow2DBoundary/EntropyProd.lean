import QuantumComplexityTheory.Shallow2DBoundary.LogRank

set_option autoImplicit false

/-!

# `L9.52` (ingredient): the entropy of a product distribution

This file collects the two elementary entropy identities that the two-block
additivity of the conditional mutual information (inventory row `L9.52`) needs.

* `shannonEntropy_prod_mul`: if `p` and `q` are normalised, then the Shannon entropy of
  the product distribution `(a, b) ↦ p a * q b` on `α × β` is
  `shannonEntropy p + shannonEntropy q`.  This is already `DeltaStar`'s
  `shannonEntropy_pi` in the two-factor case; `LogRank.lean` proves it as
  `shannonEntropy_prod`, and here it is recorded under the name used by the
  `L9.52` development.
* `shannonEntropy_prod_equiv`: the same identity along an arbitrary reindexing
  `e : γ ≃ α × β`.  This is the form needed when the entropy is taken over a type that
  is only *equivalent* to the product of the two block assignment spaces, as happens for
  the marginal of a product distribution on a region `S` (see `MarginalProd2.lean`).

No positivity is needed anywhere: both identities are algebraic in `Real.negMulLog`
(through `Real.negMulLog_mul`), and the normalisation enters only in the collapsed sums.

Scope. These are the pure entropy factorisations.  They say nothing about marginals,
nothing about `L9.52` itself, and nothing about the shallow-2d problem.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-- **The entropy of a product of two normalised factors is the sum of the entropies.**
The hypotheses `hp0`, `hq0` are kept for compatibility with the statement used in the
`L9.52` plan; the identity itself does not need them (see `LogRank.shannonEntropy_prod`),
because `Real.negMulLog_mul` holds for all reals. -/
theorem shannonEntropy_prod_mul {α β : Type*} [Fintype α] [Fintype β]
    {p : α → ℝ} {q : β → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ b, 0 ≤ q b)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ b, q b = 1) :
    shannonEntropy (fun ab : α × β => p ab.1 * q ab.2)
      = shannonEntropy p + shannonEntropy q :=
  shannonEntropy_prod p q hp1 hq1

/-- **The entropy of a two-factor product, along an arbitrary reindexing.**
If `e : γ ≃ α × β` is a bijection and `f`, `g` are normalised, then the entropy of
`c ↦ f (e c).1 * g (e c).2` is `shannonEntropy f + shannonEntropy g`.  This is
`shannonEntropy_prod` transported along `e` with `shannonEntropy_equiv`. -/
theorem shannonEntropy_prod_equiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : γ ≃ α × β) (f : α → ℝ) (g : β → ℝ)
    (hf : ∑ a, f a = 1) (hg : ∑ b, g b = 1) :
    shannonEntropy (fun c => f (e c).1 * g (e c).2)
      = shannonEntropy f + shannonEntropy g := by
  rw [← shannonEntropy_equiv e.symm (fun c => f (e c).1 * g (e c).2)]
  have hfun : (fun x : α × β => f (e (e.symm x)).1 * g (e (e.symm x)).2)
      = fun x => f x.1 * g x.2 := by
    funext x
    rw [Equiv.apply_symm_apply]
  rw [hfun]
  exact shannonEntropy_prod f g hf hg

end

end QuantumComplexityTheory.Shallow2DBoundary
