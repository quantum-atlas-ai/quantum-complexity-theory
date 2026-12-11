/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.FinitePinsker
import QuantumComplexityTheory.Shallow2DBoundary.ProductDist
import QuantumComplexityTheory.Shallow2DBoundary.MarginalEntropy
import QuantumComplexityTheory.Shallow2DBoundary.TripleSum
import QuantumComplexityTheory.Shallow2DBoundary.CMIConditionalJointKL
import QuantumComplexityTheory.Shallow2DBoundary.CMINonneg
import QuantumComplexityTheory.Shallow2DBoundary.AverageDeviationCMI

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# The one-cut chain bound: the conditional mutual information bounds the total variation distance

**The chain bound (`two_mul_tvd_sq_le_classicalCMI`).** Let `p` be a distribution on `n` bits
(nonnegative, summing to one) and let `A`, `B`, `C` be pairwise disjoint sets of sites. The chain approximation `q = chainDist p A B C`
is the product of the `A ∪ B`-marginal and the `C | B` conditional, times the conditional law of
the remaining sites. Then

`2 * tvd p q ^ 2 ≤ classicalCMI p A B C`, equivalently `tvd p q ≤ sqrt (I(A : C | B) / 2)`.

With `A = {0}`, `B = {1, …, 22}`, `C = {23}` this is the inequality (4.1) of the source for the
`1 × 24` chain, `m_+ = 1`, `l = 23`: `TVD(p, q) ≤ sqrt (I(x_23 : x_0 | x_1..22) / 2)` for
`q = p(x_0) p(x_1..22 | x_0) p(x_23 | x_1..22)`. The three sets cover all the sites there, so
`chainDist` is the product of the `{0, …, 22}`-marginal and the `{23} | {1, …, 22}` conditional
(`chainDist_1x24`), and the specialisation is `chain_1x24`.

Here, as everywhere in this part of the repository, a distribution is a nonnegative function on
the bit strings; `Prob n` is an abbreviation for `BitString n → ℝ`, and the normalisation is a
separate hypothesis `hsum`.

**Method.** One application of Pinsker's inequality (`FinitePinsker.lean`), on the set of triples
`(b, a, c)`, to the pair made of the `A ∪ B ∪ C`-marginal read along `glue3` and the product law
`chainProd`. The product law is a probability law because the `C`-fibre of the `B ∪ C`-marginal
sums to the `B`-marginal (`sum_marginal_combine`); it dominates the marginal because the marginal
on a larger set is smaller (`marginal_le_of_subset`). Its relative entropy to the marginal is the
classical conditional mutual information, by `classicalCMI_eq_average_joint_klDiv`. The distance of
the full distribution to `chainDist p A B C` is at most the distance of the marginal to the chain
approximation, by the law of total probability (`sum_marginal_mul`).

**What is not done.** The instance numbers of item P9.54 (the conditional mutual information of the
`1 × 24` chain for seeds 921 and 922) are not computed here; a probe script checks the stored
values, and a probe script checks the inequality of `FinitePinsker.lean`. The multi-cut chain
bound with the sum over the cuts is not formalised; only the one-cut step is.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.RestrictedChainBound

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.FinitePinsker

noncomputable section

variable {n : ℕ}

/-! ### Marginals as sums over fibres -/


/-- The marginal on `T` at `t` is the sum of `p` over the strings that restrict to `t`. -/
lemma marginal_eq_sum_fiber (p : Prob n) (T : Finset (Fin n)) (t : ↥T → Bool) :
    marginal p T t = ∑ z : BitString n, if restrictBits T z = t then p z else 0 := by
  rw [← gMarginal_eq_marginal]
  exact gMarginal_eq_sum_fiber p T t

/-- **The marginal on a subset dominates the marginal on the whole set.** Enlarging the set of
sites can only make the marginal smaller. `r` is the restriction of `u` to `T ⊆ S`. -/
lemma marginal_le_of_subset (p : Prob n) (hp : ∀ z, 0 ≤ p z) {S T : Finset (Fin n)}
    (hTS : T ⊆ S) (u : ↥S → Bool) (r : ↥T → Bool)
    (hr : ∀ q : ↥T, r q = u ⟨(q : Fin n), hTS q.2⟩) :
    marginal p S u ≤ marginal p T r := by
  classical
  rw [marginal_eq_sum_fiber, marginal_eq_sum_fiber]
  refine Finset.sum_le_sum (fun z _ => ?_)
  by_cases h : restrictBits S z = u
  · have h' : restrictBits T z = r := by
      funext q
      rw [hr q, ← h]
      rfl
    rw [ite_eq_left h, ite_eq_left h']
  · split_ifs with h'
    · exact hp z
    · simp

/-- Reading the `A`-part of the union marginal gives the `A`-marginal at most. -/
lemma marginal_combine_le_left (p : Prob n) (hp : ∀ z, 0 ≤ p z) {A B : Finset (Fin n)}
    (a : ↥A → Bool) (b : ↥B → Bool) :
    marginal p (A ∪ B) (combine A B a b) ≤ marginal p A a := by
  refine marginal_le_of_subset p hp (Finset.subset_union_left : A ⊆ A ∪ B) _ a ?_
  intro q
  show a q = combine A B a b ⟨(q : Fin n), (Finset.subset_union_left : A ⊆ A ∪ B) q.2⟩
  rw [combine, dite_eq_left q.2]

/-- Reading the `B`-part of the union marginal gives the `B`-marginal at most. -/
lemma marginal_combine_le_right (p : Prob n) (hp : ∀ z, 0 ≤ p z) {A B : Finset (Fin n)}
    (hAB : Disjoint A B) (a : ↥A → Bool) (b : ↥B → Bool) :
    marginal p (A ∪ B) (combine A B a b) ≤ marginal p B b := by
  refine marginal_le_of_subset p hp (Finset.subset_union_right : B ⊆ A ∪ B) _ b ?_
  intro q
  exact (congrFun (restrictU_combine hAB a b) q).symm

/-- **The marginal on `A ∪ B ∪ C` is dominated by each of its partial marginals.** -/
lemma marginal_glue3_le (p : Prob n) (hp : ∀ z, 0 ≤ p z)
    {A B C : Finset (Fin n)} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (a : ↥A → Bool) (b : ↥B → Bool) (c : ↥C → Bool) :
    marginal p (A ∪ B ∪ C) (glue3 A B C a b c) ≤ marginal p (A ∪ B) (combine A B a b) ∧
      marginal p (A ∪ B ∪ C) (glue3 A B C a b c) ≤ marginal p B b ∧
      marginal p (A ∪ B ∪ C) (glue3 A B C a b c) ≤ marginal p (B ∪ C) (combine B C b c) := by
  have hsub : B ∪ C ⊆ A ∪ B ∪ C := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left C (Finset.mem_union_right A h)
    · exact Finset.mem_union_right (A ∪ B) h
  refine ⟨?_, ?_, ?_⟩
  · have h := marginal_le_of_subset p hp (Finset.subset_union_left : A ∪ B ⊆ A ∪ B ∪ C)
      (glue3 A B C a b c) (projAB A B C (glue3 A B C a b c)) (fun _ => rfl)
    rwa [projAB_glue3 A B C hAB a b c] at h
  · have h := marginal_le_of_subset p hp
      (show B ⊆ A ∪ B ∪ C from Finset.subset_union_right.trans Finset.subset_union_left)
      (glue3 A B C a b c) (projB A B C (glue3 A B C a b c)) (fun _ => rfl)
    rwa [projB_glue3 A B C hAB a b c] at h
  · have h := marginal_le_of_subset p hp hsub
      (glue3 A B C a b c) (projBC A B C (glue3 A B C a b c)) (by
      intro q
      simp only [projBC]
      split_ifs <;> rfl)
    rwa [projBC_glue3 A B C hAB hAC hBC a b c] at h

/-- Summing the `B ∪ C`-marginal over `C` and dividing by the `B`-marginal gives `1` when the
`B`-marginal is positive, and `0` otherwise. -/
lemma sum_div_marginal (p : Prob n) (hp : ∀ z, 0 ≤ p z) {B C : Finset (Fin n)}
    (hBC : Disjoint B C) (b : ↥B → Bool) :
    (∑ c : ↥C → Bool, marginal p (B ∪ C) (combine B C b c) / marginal p B b)
      = if marginal p B b = 0 then 0 else 1 := by
  by_cases hb : marginal p B b = 0
  · rw [ite_eq_left hb]
    refine Finset.sum_eq_zero (fun c _ => ?_)
    have hle := marginal_combine_le_left p hp b c
    rw [hb] at hle
    exact div_eq_zero_iff.mpr (Or.inl (le_antisymm hle (marginal_nonneg p hp _ _)))
  · rw [ite_eq_right hb, ← Finset.sum_div, sum_marginal_combine p hBC b, div_self hb]

/-! ### The chain bound on the `A ∪ B ∪ C`-marginal -/

/-- The product law of the chain bound, on the triple `(b, a, c)`: the `A ∪ B`-marginal at
`(a, b)` times the `C | B` conditional at `(b, c)`. -/
noncomputable def chainProd (p : Prob n) (A B C : Finset (Fin n)) (b : ↥B → Bool)
    (a : ↥A → Bool) (c : ↥C → Bool) : ℝ :=
  marginal p (A ∪ B) (combine A B a b) *
    (marginal p (B ∪ C) (combine B C b c) / marginal p B b)

/-- The chain approximation of the `A ∪ B ∪ C`-marginal. -/
noncomputable def chainMarginal (p : Prob n) (A B C : Finset (Fin n))
    (u : ↥(A ∪ B ∪ C) → Bool) : ℝ :=
  marginal p (A ∪ B) (projAB A B C u) *
    (marginal p (B ∪ C) (projBC A B C u) / marginal p B (projB A B C u))

/-- The `A ∪ B ∪ C`-marginal read along `glue3`, in the order `(b, a, c)`. -/
noncomputable def glueMarginal (p : Prob n) (A B C : Finset (Fin n))
    (t : (↥B → Bool) × (↥A → Bool) × (↥C → Bool)) : ℝ :=
  marginal p (A ∪ B ∪ C) (glue3 A B C t.2.1 t.1 t.2.2)

/-- The product law read along `glue3` is the chain approximation. -/
lemma chainProd_glue3 (p : Prob n) {A B C : Finset (Fin n)} (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (u : ↥(A ∪ B ∪ C) → Bool) :
    chainProd p A B C (projB A B C u) (projA A B C u) (projC A B C u)
      = chainMarginal p A B C u := by
  unfold chainProd chainMarginal
  have hu : u = glue3 A B C (projA A B C u) (projB A B C u) (projC A B C u) :=
    (glue3_proj A B C hAB hAC hBC u).symm
  have hAB' : projAB A B C u = combine A B (projA A B C u) (projB A B C u) := by
    rw [hu, projAB_glue3 A B C hAB, projA_glue3 A B C, projB_glue3 A B C hAB]
  have hBC' : projBC A B C u = combine B C (projB A B C u) (projC A B C u) := by
    rw [hu, projBC_glue3 A B C hAB hAC hBC, projB_glue3 A B C hAB, projC_glue3 A B C hAC hBC]
  rw [hAB', hBC']

/-- **The product law sums to one.** -/
lemma sum_chainProd (p : Prob n) (hp : ∀ z, 0 ≤ p z) (hsum : (∑ z : BitString n, p z) = 1)
    {A B C : Finset (Fin n)} (hAB : Disjoint A B) (hBC : Disjoint B C) :
    (∑ t : (↥B → Bool) × (↥A → Bool) × (↥C → Bool), chainProd p A B C t.1 t.2.1 t.2.2) = 1 := by
  classical
  simp only [Fintype.sum_prod_type]
  have hfin : ∀ b : ↥B → Bool, (∑ a : ↥A → Bool, ∑ c : ↥C → Bool, chainProd p A B C b a c)
      = ∑ a : ↥A → Bool, marginal p (A ∪ B) (combine A B a b) := by
    intro b
    have h1 : (∑ a : ↥A → Bool, ∑ c : ↥C → Bool, chainProd p A B C b a c)
        = ∑ a : ↥A → Bool, marginal p (A ∪ B) (combine A B a b) *
            (∑ c : ↥C → Bool, marginal p (B ∪ C) (combine B C b c) / marginal p B b) := by
      unfold chainProd
      exact Finset.sum_congr rfl (fun a _ => (Finset.mul_sum _ _ _).symm)
    rw [h1, ← Finset.sum_mul, sum_div_marginal p hp hBC b]
    by_cases hb : marginal p B b = 0
    · rw [ite_eq_left hb, mul_zero]
      symm
      refine Finset.sum_eq_zero (fun a _ => ?_)
      have hle := marginal_combine_le_right p hp hAB a b
      rw [hb] at hle
      exact le_antisymm hle (marginal_nonneg p hp _ _)
    · rw [ite_eq_right hb, mul_one]
  rw [Finset.sum_congr rfl (fun b _ => hfin b), Finset.sum_comm,
    Finset.sum_congr rfl (fun a _ => sum_marginal_combine p hAB a), sum_marginal]
  exact hsum

/-- **The `A ∪ B ∪ C`-marginal read along `glue3` sums to one.** -/
lemma sum_glueMarginal (p : Prob n) (hsum : (∑ z : BitString n, p z) = 1)
    {A B C : Finset (Fin n)} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (∑ t : (↥B → Bool) × (↥A → Bool) × (↥C → Bool), glueMarginal p A B C t) = 1 := by
  classical
  unfold glueMarginal
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm,
    ← sum_glue3 A B C hAB hAC hBC (fun a b c => marginal p (A ∪ B ∪ C) (glue3 A B C a b c)),
    Finset.sum_congr rfl (fun u _ => by rw [glue3_proj A B C hAB hAC hBC]), sum_marginal]
  exact hsum

/-- **The relative entropy of the marginal to the product law is the conditional mutual
information.** -/
lemma klDiv_glueMarginal_chainProd (p : Prob n) (hp : ∀ z, 0 ≤ p z)
    {A B C : Finset (Fin n)} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    klDiv (glueMarginal p A B C) (fun t => chainProd p A B C t.1 t.2.1 t.2.2)
      = classicalCMI p A B C := by
  classical
  rw [classicalCMI_eq_average_joint_klDiv p hp hAB hAC hBC]
  simp only [klDiv, glueMarginal, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  refine Finset.sum_congr rfl (fun a _ => ?_)
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have hle := marginal_glue3_le p hp hAB hAC hBC a b c
  by_cases hb : marginal p B b = 0
  · have hm : marginal p (A ∪ B ∪ C) (glue3 A B C a b c) = 0 :=
      le_antisymm (hle.2.1.trans_eq hb) (marginal_nonneg p hp _ _)
    have hAB0 : marginal p (A ∪ B) (combine A B a b) = 0 := by
      have h := marginal_combine_le_right p hp hAB a b
      rw [hb] at h
      exact le_antisymm h (marginal_nonneg p hp _ _)
    rw [hb, hm, hAB0]
    simp [chainProd]
  · have hP : marginal p (A ∪ B ∪ C) (glue3 A B C a b c)
        = marginal p B b *
          (marginal p (A ∪ B ∪ C) (glue3 A B C a b c) / marginal p B b) := by
      field_simp
    have hW : chainProd p A B C b a c = marginal p B b *
        ((marginal p (A ∪ B) (combine A B a b) / marginal p B b) *
          (marginal p (B ∪ C) (combine B C b c) / marginal p B b)) := by
      unfold chainProd
      field_simp
    have harg : (marginal p B b *
          (marginal p (A ∪ B ∪ C) (glue3 A B C a b c) / marginal p B b)) /
        (marginal p B b *
          ((marginal p (A ∪ B) (combine A B a b) / marginal p B b) *
            (marginal p (B ∪ C) (combine B C b c) / marginal p B b)))
        = (marginal p (A ∪ B ∪ C) (glue3 A B C a b c) / marginal p B b) /
          ((marginal p (A ∪ B) (combine A B a b) / marginal p B b) *
            (marginal p (B ∪ C) (combine B C b c) / marginal p B b)) := by
      field_simp
    conv_lhs => rw [hP, hW]
    rw [harg]
    ring

/-- **The distance of the marginal to the product law, read along `glue3`, is the distance to
the chain approximation.** -/
lemma tvd_glueMarginal_chainProd (p : Prob n) {A B C : Finset (Fin n)} (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) :
    tvd (glueMarginal p A B C) (fun t => chainProd p A B C t.1 t.2.1 t.2.2)
      = tvd (marginal p (A ∪ B ∪ C)) (chainMarginal p A B C) := by
  classical
  unfold tvd glueMarginal
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm,
    ← sum_glue3 A B C hAB hAC hBC (fun a b c =>
      |marginal p (A ∪ B ∪ C) (glue3 A B C a b c) - chainProd p A B C b a c|),
    Finset.sum_congr rfl (fun u _ => by
      rw [glue3_proj A B C hAB hAC hBC, chainProd_glue3 p hAB hAC hBC])]

/-- **The one-cut chain bound on the `A ∪ B ∪ C`-marginal.** -/
theorem two_mul_tvd_sq_le_classicalCMI_of_marginal (p : Prob n) (hp : ∀ z, 0 ≤ p z)
    (hsum : (∑ z : BitString n, p z) = 1) {A B C : Finset (Fin n)} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    2 * tvd (marginal p (A ∪ B ∪ C)) (chainMarginal p A B C) ^ 2 ≤ classicalCMI p A B C := by
  have hsupp : ∀ t : (↥B → Bool) × (↥A → Bool) × (↥C → Bool), glueMarginal p A B C t ≠ 0 →
      0 < chainProd p A B C t.1 t.2.1 t.2.2 := by
    intro t ht
    have hle := marginal_glue3_le p hp hAB hAC hBC t.2.1 t.1 t.2.2
    have hm : 0 < glueMarginal p A B C t :=
      lt_of_le_of_ne (marginal_nonneg p hp _ _) (fun h => ht h.symm)
    have h1 : 0 < marginal p (A ∪ B) (combine A B t.2.1 t.1) := lt_of_lt_of_le hm hle.1
    have h2 : 0 < marginal p (B ∪ C) (combine B C t.1 t.2.2) := lt_of_lt_of_le hm hle.2.2
    have h3 : 0 < marginal p B t.1 :=
      lt_of_lt_of_le h1 (marginal_combine_le_right p hp hAB t.2.1 t.1)
    exact mul_pos h1 (div_pos h2 h3)
  rw [← tvd_glueMarginal_chainProd p hAB hAC hBC, ← klDiv_glueMarginal_chainProd p hp hAB hAC hBC]
  exact pinsker (fun t => marginal_nonneg p hp _ _)
    (fun t => mul_nonneg (marginal_nonneg p hp _ _)
      (div_nonneg (marginal_nonneg p hp _ _) (marginal_nonneg p hp _ _)))
    hsupp (sum_glueMarginal p hsum hAB hAC hBC) (sum_chainProd p hp hsum hAB hBC)

/-! ### The chain bound for the whole distribution -/

/-- The chain approximation of the whole distribution: the chain approximation of the
`A ∪ B ∪ C`-marginal, times the conditional law of the other sites. -/
noncomputable def chainDist (p : Prob n) (A B C : Finset (Fin n)) (x : BitString n) : ℝ :=
  if marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) x) = 0 then 0
  else chainMarginal p A B C (restrictBits (A ∪ B ∪ C) x) *
    (p x / marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) x))

/-- **The distance to the chain approximation is at most the distance of the marginals.** The
chain approximation of the whole distribution forgets the mass of the product law on the
assignments of zero marginal, so the distance can only drop. -/
lemma tvd_chainDist_le (p : Prob n) (hp : ∀ z, 0 ≤ p z) {A B C : Finset (Fin n)} :
    tvd (fun x => p x) (chainDist p A B C)
      ≤ tvd (marginal p (A ∪ B ∪ C)) (chainMarginal p A B C) := by
  classical
  unfold tvd
  have hkey : ∀ x : BitString n, |p x - chainDist p A B C x| =
      p x * (if marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) x) = 0 then 0
        else |marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) x)
            - chainMarginal p A B C (restrictBits (A ∪ B ∪ C) x)|
          / marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) x)) := by
    intro x
    by_cases h : marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) x) = 0
    · have hpx : p x = 0 := by
        have hle := le_marginal_of_nonneg p hp (A ∪ B ∪ C) x
        rw [h] at hle
        exact le_antisymm hle (hp x)
      rw [hpx, chainDist, ite_eq_left h, ite_eq_left h, zero_mul]
      simp
    · have hm : 0 < marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) x) :=
        lt_of_le_of_ne (marginal_nonneg p hp _ _) (fun h' => h h'.symm)
      rw [chainDist, ite_eq_right h, ite_eq_right h]
      have hf : p x - chainMarginal p A B C (restrictBits (A ∪ B ∪ C) x) *
          (p x / marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) x))
          = p x * ((marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) x)
              - chainMarginal p A B C (restrictBits (A ∪ B ∪ C) x))
            / marginal p (A ∪ B ∪ C) (restrictBits (A ∪ B ∪ C) x)) := by
        field_simp
      rw [hf, abs_mul, abs_of_nonneg (hp x), abs_div, abs_of_pos hm]
  rw [Finset.sum_congr rfl (fun x _ => hkey x), ← sum_marginal_mul p (A ∪ B ∪ C)
    (fun u => if marginal p (A ∪ B ∪ C) u = 0 then 0
      else |marginal p (A ∪ B ∪ C) u - chainMarginal p A B C u| / marginal p (A ∪ B ∪ C) u)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => ?_)) (by norm_num)
  by_cases h : marginal p (A ∪ B ∪ C) u = 0
  · rw [ite_eq_left h, mul_zero]
    exact abs_nonneg _
  · rw [ite_eq_right h]
    field_simp
    exact le_refl _

/-- **The one-cut chain bound.** `2 * tvd p q ^ 2 ≤ I(A : C | B)` for the chain approximation
`q = chainDist p A B C`. -/
theorem two_mul_tvd_sq_le_classicalCMI (p : Prob n) (hp : ∀ z, 0 ≤ p z)
    (hsum : (∑ z : BitString n, p z) = 1) {A B C : Finset (Fin n)} (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) :
    2 * tvd (fun x => p x) (chainDist p A B C) ^ 2 ≤ classicalCMI p A B C := by
  have h1 := tvd_chainDist_le (A := A) (B := B) (C := C) p hp
  have h2 := two_mul_tvd_sq_le_classicalCMI_of_marginal p hp hsum hAB hAC hBC
  nlinarith [tvd_nonneg (fun x => p x) (chainDist p A B C),
    tvd_nonneg (marginal p (A ∪ B ∪ C)) (chainMarginal p A B C)]

/-- **The chain bound in the form of the source.** -/
theorem tvd_chainDist_le_sqrt (p : Prob n) (hp : ∀ z, 0 ≤ p z)
    (hsum : (∑ z : BitString n, p z) = 1) {A B C : Finset (Fin n)} (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) :
    tvd (fun x => p x) (chainDist p A B C) ≤ Real.sqrt (classicalCMI p A B C / 2) := by
  have h := two_mul_tvd_sq_le_classicalCMI p hp hsum hAB hAC hBC
  have hC : 0 ≤ classicalCMI p A B C := le_trans (by positivity) h
  refine (Real.le_sqrt (tvd_nonneg _ _) (by positivity)).mpr ?_
  exact (le_div_iff₀ (by norm_num)).mpr (by nlinarith [sq_nonneg (tvd (fun x => p x) (chainDist p A B C))])



/-! ### Reading the projections on a bit string, and the instance of the `1 × 24` chain -/

/-- Reading the `A ∪ B`-part of the restriction of a bit string. -/
lemma projAB_restrictBits (A B C : Finset (Fin n)) (x : BitString n) :
    projAB A B C (restrictBits (A ∪ B ∪ C) x) = restrictBits (A ∪ B) x := rfl

/-- Reading the `B`-part of the restriction of a bit string. -/
lemma projB_restrictBits (A B C : Finset (Fin n)) (x : BitString n) :
    projB A B C (restrictBits (A ∪ B ∪ C) x) = restrictBits B x := rfl

/-- Reading the `B ∪ C`-part of the restriction of a bit string. -/
lemma projBC_restrictBits (A B C : Finset (Fin n)) (x : BitString n) :
    projBC A B C (restrictBits (A ∪ B ∪ C) x) = restrictBits (B ∪ C) x := by
  funext q
  simp only [projBC]
  split_ifs <;> rfl

/-- The chain approximation of the marginal, read on a bit string, is the product of the
`A ∪ B`-marginal and the `C | B` conditional. -/
lemma chainMarginal_restrictBits (p : Prob n) (A B C : Finset (Fin n)) (x : BitString n) :
    chainMarginal p A B C (restrictBits (A ∪ B ∪ C) x)
      = marginal p (A ∪ B) (restrictBits (A ∪ B) x) *
        (marginal p (B ∪ C) (restrictBits (B ∪ C) x) / marginal p B (restrictBits B x)) := by
  unfold chainMarginal
  rw [projAB_restrictBits, projBC_restrictBits, projB_restrictBits]

/-- The three blocks `{0}`, `{1, …, 22}`, `{23}` cover the `24` sites. -/
lemma cover_1x24 : ({0} ∪ Finset.Icc 1 22 ∪ {23} : Finset (Fin 24)) = Finset.univ := by
  ext q
  have h := q.isLt
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc, Finset.mem_univ, iff_true,
    Fin.le_def]
  omega

/-- On the covering set, the marginal at the restriction of `x` is `p x` itself. -/
lemma marginal_cover_1x24 (p : Prob 24) (x : BitString 24) :
    marginal p ({0} ∪ Finset.Icc 1 22 ∪ {23})
        (restrictBits ({0} ∪ Finset.Icc 1 22 ∪ {23}) x) = p x := by
  classical
  have hsub : ∀ q : Fin 24, (q : Fin 24) ∈ ({0} ∪ Finset.Icc 1 22 ∪ {23} : Finset (Fin 24)) := by
    intro q
    rw [cover_1x24]
    exact Finset.mem_univ q
  have h0 : ∀ z ∈ (Finset.univ : Finset (BitString 24)), z ≠ x →
      (if restrictBits ({0} ∪ Finset.Icc 1 22 ∪ {23}) z
          = restrictBits ({0} ∪ Finset.Icc 1 22 ∪ {23}) x then p z else 0) = 0 := by
    intro z _ hz
    rw [ite_eq_right (fun h => hz ?_)]
    funext q
    exact congrFun h ⟨(q : Fin 24), hsub q⟩
  have h1 : x ∉ (Finset.univ : Finset (BitString 24)) →
      (if restrictBits ({0} ∪ Finset.Icc 1 22 ∪ {23}) x
          = restrictBits ({0} ∪ Finset.Icc 1 22 ∪ {23}) x then p x else 0) = 0 :=
    fun h => absurd (Finset.mem_univ x) h
  rw [marginal_eq_sum_fiber, Finset.sum_eq_single x h0 h1, ite_eq_left rfl]

/-- **The chain approximation of the source for the `1 × 24` chain.** Where `p x` is positive,
`chainDist p {0} (Icc 1 22) {23} x` is the `{0, …, 22}`-marginal at `x` times the
`{23} | {1, …, 22}` conditional at `x`: the law `p(x_0) p(x_1..22 | x_0) p(x_23 | x_1..22)` of the
source. -/
lemma chainDist_1x24 (p : Prob 24) {x : BitString 24} (h : 0 < p x) :
    chainDist p {0} (Finset.Icc 1 22) {23} x
      = marginal p ({0} ∪ Finset.Icc 1 22) (restrictBits ({0} ∪ Finset.Icc 1 22) x) *
        (marginal p (Finset.Icc 1 22 ∪ {23}) (restrictBits (Finset.Icc 1 22 ∪ {23}) x)
          / marginal p (Finset.Icc 1 22) (restrictBits (Finset.Icc 1 22) x)) := by
  rw [chainDist, marginal_cover_1x24, ite_eq_right (ne_of_gt h), div_self (ne_of_gt h), mul_one]
  exact chainMarginal_restrictBits p {0} (Finset.Icc 1 22) {23} x

/-- **The instance of the source for the `1 × 24` chain** (theorem P20-3′, the inequality):
`A = {0}`, `B = {1, …, 22}`, `C = {23}`, `m_+ = 1`, `l = 23`. -/
theorem chain_1x24 (p : Prob 24) (hp : ∀ z, 0 ≤ p z) (hsum : (∑ z : BitString 24, p z) = 1) :
    tvd (fun x => p x) (chainDist p {0} (Finset.Icc 1 22) {23})
      ≤ Real.sqrt (classicalCMI p {0} (Finset.Icc 1 22) {23} / 2) := by
  apply tvd_chainDist_le_sqrt p hp hsum <;> simp

end

end QuantumComplexityTheory.Shallow2DBoundary.RestrictedChainBound
