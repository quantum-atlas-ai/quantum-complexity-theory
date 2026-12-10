import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.DeltaStar

/-!

# shallow-2d formalization: mutual information and the rank-one case of `I ≤ log rank`

the research draft §2.1 states the
Riazanov–Vyalyi rank bound **P25-1**: for a joint distribution `P` of two discrete
variables `(X, Y)` (nonnegative entries, total mass one) with real rank `r`,

```
I(X : Y) ≤ log r.
```

This file supplies the **first step only**:

* `mutualInformation p`, the two-variable mutual information of the joint
  distribution `p : α → β → ℝ`:
  `I(X : Y) = H(X) + H(Y) - H(X, Y)` with `H` the Shannon entropy `shannonEntropy`
  of `DeltaStar.lean`;
* `shannonEntropy_prod`, the entropy of a product of two normalized factors is the
  sum of the two entropies;
* `mutualInformation_product`, `I = 0` for a product distribution;
* `exists_vecMulVec_of_rank_eq_one_of_field` and `exists_vecMulVec_of_rank_le_one`,
  the rank decomposition over an arbitrary field (Mathlib v4.35.0 has no ready-made
  `Matrix.rank_eq_one_iff` or rank-one factorization, so this is proved in-file by
  the column-space argument already used for `ℂ` in `Basic.lean`);
* `eq_marginal_mul_of_rank_le_one`, the **rank-one structure**: a rank-`≤ 1` matrix
  of total mass one is the outer product of its own marginals,
  `p a b = (∑ b, p a b) * (∑ a, p a b)`;
* `exists_nonneg_vecMulVec_of_rank_le_one`, the **nonnegative** rank-one
  factorization `p = vecMulVec u v` with `u`, `v ≥ 0` (here `u`, `v` are the
  marginals of `p`);
* `mutualInformation_le_log_rank_one` (**P25-1 for `r = 1`**):
  `I(X : Y) ≤ log 1 = 0`, i.e. `I(X : Y) = 0`, together with the equality form
  `mutualInformation_eq_zero_of_rank_le_one`.

The general bound `I ≤ log r` for `r ≥ 2` (the hard Riazanov–Vyalyi theorem) is
**not** proved here; neither is the MPD corollary `I(A : C | B) ≤ log D` of P25-1′.
The gap is recorded in the directory README.

Scope. Nothing here touches an inventory row, and nothing here claims `P9.76`,
`P9.78`, `C9.38` or the shallow-2d problem as a whole.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### 1. The two-variable mutual information -/

/-- **The mutual information of a joint distribution `p : α → β → ℝ`**, in nats:

`I(X : Y) = H(X) + H(Y) - H(X, Y)`,

where `H` is the Shannon entropy of `DeltaStar.lean` and the marginals are the row
and column sums of `p`. No positivity or normalization is built into the definition,
matching `shannonEntropy` and `Prob`. -/
def mutualInformation {α β : Type*} [Fintype α] [Fintype β] (p : α → β → ℝ) : ℝ :=
  shannonEntropy (fun a => ∑ b, p a b) + shannonEntropy (fun b => ∑ a, p a b) -
    shannonEntropy (fun x : α × β => p x.1 x.2)

/-- **The entropy of a product of two normalized factors is the sum of the two
entropies.** This is the two-factor analogue of `shannonEntropy_pi`: no positivity is
needed, the identity is algebraic in `Real.negMulLog` (through `Real.negMulLog_mul`),
and the normalization enters only in the two collapsed sums
`∑ b, g b = 1` and `∑ a, f a = 1`. -/
theorem shannonEntropy_prod {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : β → ℝ) (hf : ∑ a, f a = 1) (hg : ∑ b, g b = 1) :
    shannonEntropy (fun x : α × β => f x.1 * g x.2) = shannonEntropy f + shannonEntropy g := by
  rw [shannonEntropy_eq_sum_negMulLog, shannonEntropy_eq_sum_negMulLog,
    shannonEntropy_eq_sum_negMulLog, Fintype.sum_prod_type]
  simp_rw [Real.negMulLog_mul]
  have step2 : ∑ x, ∑ y, (g y * (f x).negMulLog + f x * (g y).negMulLog)
      = ∑ x, ((∑ y, g y) * (f x).negMulLog + f x * ∑ y, (g y).negMulLog) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [step2]
  simp_rw [hg, one_mul]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hf, one_mul]

/-- **The mutual information of a product distribution vanishes.** If `p a b = f a * g b`
with normalized `f` and `g`, then the marginals are `f` and `g` and the joint entropy is
`H f + H g`, so the three terms of `mutualInformation` cancel. -/
theorem mutualInformation_product {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : β → ℝ) (hf : ∑ a, f a = 1) (hg : ∑ b, g b = 1) :
    mutualInformation (fun a b => f a * g b) = 0 := by
  unfold mutualInformation
  have hmX : (fun a => ∑ b, f a * g b) = f := by
    funext a
    rw [← Finset.mul_sum, hg, mul_one]
  have hmY : (fun b => ∑ a, f a * g b) = g := by
    funext b
    rw [← Finset.sum_mul, hf, one_mul]
  rw [hmX, hmY, shannonEntropy_prod f g hf hg]
  ring

/-! ### 2. Rank-one factorizations of matrices over a field -/

/-- **A rank-one matrix over a field is an outer product.** Mathlib v4.35.0 has no
ready-made `Matrix.rank_eq_one_iff`; this is the field-generic form of
`exists_vecMulVec_of_rank_eq_one` of `Basic.lean` (proved there for `ℂ` only). The
column space has dimension one, so every column is a scalar multiple of a fixed
nonzero column. -/
theorem exists_vecMulVec_of_rank_eq_one_of_field {𝕜 : Type*} [Field 𝕜] {α β : Type*}
    [Fintype β] [DecidableEq β] (M : Matrix α β 𝕜) (h : M.rank = 1) :
    ∃ u : α → 𝕜, ∃ v : β → 𝕜, M = Matrix.vecMulVec u v := by
  classical
  have hdim : Module.finrank 𝕜 (LinearMap.range M.mulVecLin) = 1 := h
  have hne : M ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at h
    exact Nat.zero_ne_one h
  obtain ⟨b0, hb0⟩ : ∃ b, M.col b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (by
      ext a b
      have h := congrFun (hc b) a
      simpa [Matrix.col_apply] using h)
  have hmem : ∀ b, M.col b ∈ LinearMap.range M.mulVecLin := by
    intro b
    exact ⟨Pi.single b 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩
  have hw : (⟨M.col b0, hmem b0⟩ : LinearMap.range M.mulVecLin) ≠ 0 := by
    intro h0
    apply hb0
    have := congrArg Subtype.val h0
    simpa using this
  choose c hc using fun b =>
    exists_smul_eq_of_finrank_eq_one hdim hw
      (⟨M.col b, hmem b⟩ : LinearMap.range M.mulVecLin)
  refine ⟨M.col b0, c, ?_⟩
  ext a b
  have h1 : (c b • M.col b0 : α → 𝕜) = M.col b := by
    have := congrArg Subtype.val (hc b)
    simpa using this
  have hcb : c b * M a b0 = M a b := by
    have := congrFun h1 a
    simpa [Pi.smul_apply, Matrix.col_apply] using this
  rw [Matrix.vecMulVec_apply, ← hcb, Matrix.col_apply]
  ring

/-- **A matrix of rank zero over a field is the zero matrix.** This is the degenerate
case excluded by the total mass `∑ p = 1` in the rank-one structure lemma. -/
theorem eq_zero_of_rank_eq_zero {𝕜 : Type*} [Field 𝕜] {α β : Type*}
    [Fintype β] (M : Matrix α β 𝕜) (h : M.rank = 0) : M = 0 := by
  classical
  have hzero : Module.finrank 𝕜 (LinearMap.range M.mulVecLin) = 0 := by
    rw [← Matrix.rank]
    exact h
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    (Submodule.finrank_eq_zero).mp hzero
  ext a b
  have hmv : M.mulVec (Pi.single b (1 : 𝕜)) = 0 := by
    have hmem : M.mulVec (Pi.single b 1) ∈ LinearMap.range M.mulVecLin := ⟨_, rfl⟩
    rw [hbot] at hmem
    simpa using hmem
  have hcol : M.col b = 0 := by
    rwa [Matrix.mulVec_single_one] at hmv
  have := congrFun hcol a
  simpa [Matrix.col_apply] using this

/-- **A matrix of rank at most one over a field is an outer product**, the zero matrix
included. -/
theorem exists_vecMulVec_of_rank_le_one {𝕜 : Type*} [Field 𝕜] {α β : Type*}
    [Fintype β] [DecidableEq β] (M : Matrix α β 𝕜) (h : M.rank ≤ 1) :
    ∃ u : α → 𝕜, ∃ v : β → 𝕜, M = Matrix.vecMulVec u v := by
  classical
  rcases Nat.eq_zero_or_pos M.rank with h0 | hpos
  · refine ⟨0, 0, ?_⟩
    rw [eq_zero_of_rank_eq_zero M h0]
    ext a b
    simp
  · have h1 : M.rank = 1 := by omega
    exact exists_vecMulVec_of_rank_eq_one_of_field M h1

/-! ### 3. Rank-one matrices are outer products of their marginals -/

/-- **A rank-`≤ 1` matrix of total mass one is the outer product of its own marginals**:
`p a b = (∑ b, p a b) * (∑ a, p a b)`.

Write `p = vecMulVec u v`. The total mass is `(∑ a, u a) * (∑ b, v b) = 1`, the row
marginal is `u a * ∑ b, v b` and the column marginal is `(∑ a, u a) * v b`, so the
product of the marginals is `p a b` times that total mass. The algebra uses only the
total mass; nonnegativity enters in `exists_nonneg_vecMulVec_of_rank_le_one`, which is
what makes the marginals nonnegative. -/
theorem eq_marginal_mul_of_rank_le_one {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → ℝ) (hsum : ∑ a, ∑ b, p a b = 1)
    (hrank : Matrix.rank (fun a b => p a b) ≤ 1) :
    ∀ a b, p a b = (∑ b', p a b') * (∑ a', p a' b) := by
  classical
  have hne : (fun a b => p a b) ≠ 0 := by
    intro h0
    have hzero : ∀ a b, p a b = 0 := by
      intro a b
      have := congrFun (congrFun h0 a) b
      simpa using this
    rw [Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => hzero a b))] at hsum
    exact zero_ne_one hsum
  have hrank1 : Matrix.rank (fun a b => p a b) = 1 := by
    rcases Nat.eq_zero_or_pos (Matrix.rank (fun a b => p a b)) with h0 | hpos
    · exact absurd (eq_zero_of_rank_eq_zero _ h0) hne
    · omega
  obtain ⟨u, v, huv⟩ := exists_vecMulVec_of_rank_eq_one_of_field (fun a b => p a b) hrank1
  have hPu : ∀ a b, p a b = u a * v b := by
    intro a b
    have := congrFun (congrFun huv a) b
    simpa [Matrix.vecMulVec_apply] using this
  have hmass : (∑ a, u a) * (∑ b, v b) = 1 := by
    calc (∑ a, u a) * (∑ b, v b) = ∑ a, ∑ b, u a * v b := Finset.sum_mul_sum ..
      _ = ∑ a, ∑ b, p a b := by simp only [hPu]
      _ = 1 := hsum
  intro a b
  have hpX : (∑ b', p a b') = u a * (∑ b, v b) := by
    rw [Finset.mul_sum]
    simp only [hPu]
  have hpY : (∑ a', p a' b) = (∑ a, u a) * v b := by
    rw [Finset.sum_mul]
    simp only [hPu]
  rw [hpX, hpY, hPu a b]
  calc u a * v b = (u a * v b) * ((∑ a, u a) * (∑ b, v b)) := by rw [hmass, mul_one]
    _ = (u a * ∑ b, v b) * ((∑ a, u a) * v b) := by ring

/-- **A nonnegative rank-`≤ 1` matrix of total mass one is a nonnegative outer product**,
namely the outer product of its own marginals. This is the "nonnegative rank-one matrix
is `u ⊗ v`" special case asked for by the source document: nonnegativity of the entries
makes both marginal vectors nonnegative, so the factorization has no sign cancellation. -/
theorem exists_nonneg_vecMulVec_of_rank_le_one {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → ℝ) (hp : ∀ a b, 0 ≤ p a b) (hsum : ∑ a, ∑ b, p a b = 1)
    (hrank : Matrix.rank (fun a b => p a b) ≤ 1) :
    ∃ u : α → ℝ, ∃ v : β → ℝ, (∀ a, 0 ≤ u a) ∧ (∀ b, 0 ≤ v b) ∧
      (fun a b => p a b) = Matrix.vecMulVec u v := by
  refine ⟨fun a => ∑ b, p a b, fun b => ∑ a, p a b,
    fun a => Finset.sum_nonneg (fun b _ => hp a b),
    fun b => Finset.sum_nonneg (fun a _ => hp a b), ?_⟩
  ext a b
  exact eq_marginal_mul_of_rank_le_one p hsum hrank a b

/-! ### 4. P25-1 for rank one -/

/-- **The exact form of P25-1 for rank one**: the mutual information of a nonnegative
rank-`≤ 1` joint distribution vanishes. The hypotheses are exactly the ones making `p`
a joint distribution: nonnegativity and `∑ a, ∑ b, p a b = 1`. The rank hypothesis
alone would also admit the zero matrix (`rank = 0`), for which `mutualInformation` is a
formal expression rather than a genuine mutual information; total mass one excludes that
case, and `eq_marginal_mul_of_rank_le_one` then writes `p` as the product of its
marginals. -/
theorem mutualInformation_eq_zero_of_rank_le_one {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → ℝ) (hp : ∀ a b, 0 ≤ p a b) (hsum : ∑ a, ∑ b, p a b = 1)
    (hrank : Matrix.rank (fun a b => p a b) ≤ 1) :
    mutualInformation p = 0 := by
  obtain ⟨u, v, -, -, -⟩ := exists_nonneg_vecMulVec_of_rank_le_one p hp hsum hrank
  have hprod := eq_marginal_mul_of_rank_le_one p hsum hrank
  have hf : ∑ a, ∑ b, p a b = 1 := hsum
  have hg : ∑ b, ∑ a, p a b = 1 := by
    rw [Finset.sum_comm]
    exact hsum
  have hm : mutualInformation (fun a b => (∑ b', p a b') * (∑ a', p a' b)) = 0 :=
    mutualInformation_product (fun a => ∑ b, p a b) (fun b => ∑ a, p a b) hf hg
  have heq : mutualInformation p
      = mutualInformation (fun a b => (∑ b', p a b') * (∑ a', p a' b)) := by
    unfold mutualInformation
    have e1 : (fun a => ∑ b, (∑ b', p a b') * (∑ a', p a' b))
        = (fun a => ∑ b, p a b) := by
      funext a
      rw [← Finset.mul_sum, hg, mul_one]
    have e2 : (fun b => ∑ a, (∑ b', p a b') * (∑ a', p a' b))
        = (fun b => ∑ a, p a b) := by
      funext b
      rw [← Finset.sum_mul, hf, one_mul]
    have e3 : (fun x : α × β => (∑ b', p x.1 b') * (∑ a', p a' x.2))
        = (fun x : α × β => p x.1 x.2) := by
      funext x
      exact (hprod x.1 x.2).symm
    rw [e1, e2, e3]
  rw [heq, hm]

/-- **The Riazanov–Vyalyi rank bound P25-1 in the rank-one case**: a joint distribution
`p` (nonnegative, total mass one) whose matrix has real rank at most one has
`I(X : Y) ≤ log 1 = 0`, i.e. `I(X : Y) = 0`. -/
theorem mutualInformation_le_log_rank_one {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → ℝ) (hp : ∀ a b, 0 ≤ p a b) (hsum : ∑ a, ∑ b, p a b = 1)
    (hrank : Matrix.rank (fun a b => p a b) ≤ 1) :
    mutualInformation p ≤ Real.log 1 := by
  rw [mutualInformation_eq_zero_of_rank_le_one p hp hsum hrank, Real.log_one]

end

end QuantumComplexityTheory.Shallow2DBoundary
