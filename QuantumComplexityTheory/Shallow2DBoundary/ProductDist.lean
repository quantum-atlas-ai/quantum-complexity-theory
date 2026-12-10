import QuantumComplexityTheory.Shallow2DBoundary.MarginalEntropy

set_option autoImplicit false

/-!

# `L9.52` (first part): independent blocks and the marginals of a product distribution

This file formalises the first half of inventory row `L9.52` (source document `P20-5`,
quoted in `PAPER-STRUCTURED-v20.md` §9.26.8):

> **Lemma L9.52.** If `p = ⊗_{j} p_j` (independent components) and `A, B, C` decompose
> along the components, `A_j = A ∩ Q_j` etc., then
> `I_p(A : C | B) = ∑_j I_{p_j}(A_j : C_j | B_j)`.

The lemma is stated for a **finite partition** of the sites: a family
`Q : J → Finset ι` and a proof `hQ : ∀ i, ∃! j, i ∈ Q j` that every site lies in
exactly one block. The components are distributions `q j` on the block `Q j`, and the
product distribution is

`prodDist Q q z = ∏ j, q j (z restricted to Q j)`.

The CMI in `DeltaStar.lean` is defined on `Fin n`-bit strings. Since the components live
on the subtypes `↥(Q j)`, this file first builds a **generic** version of the same
definitions on an arbitrary finite index type: `gMarginal`, `gRegionEntropy` and `gCMI`;
for `ι = Fin n` they agree definitionally with `marginal`, `regionEntropy` and
`classicalCMI` (`gMarginal_eq_marginal`, `gRegionEntropy_eq_regionEntropy`,
`gCMI_eq_classicalCMI`).

Contents:

* the generic layer: `Conf`, `gRestrict`, `gGlue`, `gCutSplitEquiv`, `gMarginal`,
  `gRegionEntropy`, `gCMI`, the reindexing `gSumMarginalMul` and the expansion
  `gRegionEntropy_eq_neg_sum`;
* the bridge to `DeltaStar.lean`: `gGlue_eq_glueBits` and the three agreement theorems;
* the partition data `blockOf`, `blockEquiv`, `blockRegion`, the product distribution
  `prodDist`, and the **marginal factorisation** `gMarginal_prodDist`: the marginal of a
  product distribution on `S` is the product of the block marginals on `S ∩ Q_j`.

The entropy additivity `regionEntropy (prodDist Q q) S = ∑ j, regionEntropy (q j) (S ∩ Q_j)`
and the CMI additivity of `L9.52` are in `EntropyAdditive.lean` and `CMIAdditivity.lean`,
which build on this file.

Scope. Nothing here proves `L9.52` itself and nothing touches the inventory rows `T9.53`,
`P9.102` or any statement about the shallow-2d problem.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### 1. Generic bit configurations and marginalisation -/

/-- **Bit configurations on an arbitrary finite index type.**  For `ι = Fin n` this is
`BitString n`. -/
abbrev Conf (ι : Type*) := ι → Bool

/-- **The restriction of a configuration to a site set**, read as a function on the
subtype `↥S`.  For `ι = Fin n` this is `restrictBits`. -/
def gRestrict {ι : Type*} (S : Finset ι) (z : Conf ι) : ↥S → Bool := fun i => z i.1

/-- **Gluing a configuration from the two sides of a cut.**  The value on `S` is taken
from `a`, the value outside `S` from `c`.  For `ι = Fin n` this is `glueBits`; the
complement is written as `univ.filter (· ∉ S)` so that the two definitions agree by
`rfl` on the nose. -/
def gGlue {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (a : ↥S → Bool)
    (c : ↥(Finset.univ.filter (fun i : ι => i ∉ S)) → Bool) : Conf ι :=
  fun i => if h : i ∈ S then a ⟨i, h⟩
    else c ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩

/-- **Gluing recovers the assignment on `S`.** -/
theorem gRestrict_glue {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (a : ↥S → Bool) (c : ↥(Finset.univ.filter (fun i : ι => i ∉ S)) → Bool) :
    gRestrict S (gGlue S a c) = a := by
  funext i
  show (if h : (i : ι) ∈ S then a ⟨i.1, h⟩ else c _) = a i
  rw [dite_eq_left i.2]

/-- **Restricting and re-gluing a configuration is the identity.** -/
theorem gGlue_restrict {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (z : Conf ι) :
    gGlue S (gRestrict S z) (fun i => z i.1) = z := by
  funext i
  by_cases h : i ∈ S <;> simp [gGlue, gRestrict, h]

/-- **Splitting a configuration along a cut.**  A pair of assignments, one on `S` and one
on its complement, glues to a configuration (`gGlue`), and every configuration arises this
way exactly once.  For `ι = Fin n` this is `cutSplitEquiv`. -/
def gCutSplitEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    (↥S → Bool) × (↥(Finset.univ.filter (fun i : ι => i ∉ S)) → Bool) ≃ Conf ι where
  toFun p := gGlue S p.1 p.2
  invFun z := (gRestrict S z, fun i => z i.1)
  left_inv p := by
    obtain ⟨a, c⟩ := p
    refine Prod.ext (gRestrict_glue S a c) ?_
    funext i
    have hi : (i : ι) ∉ S := (Finset.mem_filter.mp i.2).2
    show (if h : (i : ι) ∈ S then a ⟨i.1, h⟩ else c ⟨i.1, _⟩) = c i
    rw [dite_eq_right hi]
  right_inv z := gGlue_restrict S z

/-- **The marginal of a generic finite distribution on a site set**, obtained by summing
over the assignments to the complement.  For `ι = Fin n` this is `marginal`. -/
def gMarginal {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Conf ι → ℝ)
    (S : Finset ι) : (↥S → Bool) → ℝ :=
  fun a => ∑ c : ↥(Finset.univ.filter (fun i : ι => i ∉ S)) → Bool, p (gGlue S a c)

/-- **The region entropy `H(S)` of a generic finite distribution.** -/
def gRegionEntropy {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Conf ι → ℝ)
    (S : Finset ι) : ℝ :=
  shannonEntropy (gMarginal p S)

/-- **The classical conditional mutual information of a generic finite distribution**,
with the same formula as `classicalCMI`. -/
def gCMI {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Conf ι → ℝ)
    (A B C : Finset ι) : ℝ :=
  gRegionEntropy p (A ∪ B) + gRegionEntropy p (B ∪ C) - gRegionEntropy p B -
    gRegionEntropy p (A ∪ B ∪ C)

/-- **A sum against the marginal is a sum over all configurations.**  This is the generic
form of `sum_marginal_mul`, reindexed along `gCutSplitEquiv`. -/
theorem gSumMarginalMul {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Conf ι → ℝ)
    (S : Finset ι) (f : (↥S → Bool) → ℝ) :
    (∑ a : ↥S → Bool, gMarginal p S a * f a)
      = ∑ z : Conf ι, p z * f (gRestrict S z) := by
  classical
  have hsplit : (∑ a : ↥S → Bool, gMarginal p S a * f a)
      = ∑ a : ↥S → Bool,
          ∑ c : ↥(Finset.univ.filter (fun i : ι => i ∉ S)) → Bool,
            p (gGlue S a c) * f a := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    unfold gMarginal
    rw [Finset.sum_mul]
  rw [hsplit, ← Fintype.sum_prod_type
    (f := fun q : (↥S → Bool) × (↥(Finset.univ.filter (fun i : ι => i ∉ S)) → Bool) =>
      p (gGlue S q.1 q.2) * f q.1)]
  refine Fintype.sum_equiv (gCutSplitEquiv S) _ _ (fun q => ?_)
  obtain ⟨a, c⟩ := q
  show p (gGlue S a c) * f a = p (gGlue S a c) * f (gRestrict S (gGlue S a c))
  rw [gRestrict_glue]

/-- **The region entropy expanded over all configurations.**  Generic form of
`regionEntropy_eq_neg_sum`. -/
theorem gRegionEntropy_eq_neg_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Conf ι → ℝ) (S : Finset ι) :
    gRegionEntropy p S
      = -∑ z : Conf ι, p z * Real.log (gMarginal p S (gRestrict S z)) := by
  unfold gRegionEntropy shannonEntropy
  rw [gSumMarginalMul p S (fun a => Real.log (gMarginal p S a))]

/-- **The marginal at a restriction, as a sum over the fibre.**  The value of the marginal
at `a` is the sum of `p` over all configurations restricting to `a`. -/
theorem gMarginal_eq_sum_fiber {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Conf ι → ℝ)
    (S : Finset ι) (a : ↥S → Bool) :
    gMarginal p S a = ∑ z : Conf ι, if gRestrict S z = a then p z else 0 := by
  classical
  rw [← Fintype.sum_equiv (gCutSplitEquiv S)
    (fun q : (↥S → Bool) × (↥(Finset.univ.filter (fun i : ι => i ∉ S)) → Bool) =>
      if gRestrict S (gGlue S q.1 q.2) = a then p (gGlue S q.1 q.2) else 0)
    (fun z : Conf ι => if gRestrict S z = a then p z else 0) (fun q => rfl)]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a' : ↥S → Bool,
      (∑ c : ↥(Finset.univ.filter (fun i : ι => i ∉ S)) → Bool,
          (if gRestrict S (gGlue S a' c) = a then p (gGlue S a' c) else 0))
        = if a' = a then ∑ c : ↥(Finset.univ.filter (fun i : ι => i ∉ S)) → Bool,
            p (gGlue S a' c) else 0 := by
    intro a'
    simp only [gRestrict_glue]
    by_cases h : a' = a <;> simp [h]
  simp_rw [hinner]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte]
    rfl
  · intro b _ hb
    rw [if_neg hb]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- **A single mass is at most the marginal at its restriction.**  The generic form of
`le_marginal_of_nonneg`: `p z` is one of the terms of the sum defining the marginal at
`z ↾ S`. -/
theorem le_gMarginal_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Conf ι → ℝ)
    (hp : ∀ z, 0 ≤ p z) (S : Finset ι) (z : Conf ι) :
    p z ≤ gMarginal p S (gRestrict S z) := by
  classical
  let c0 : ↥(Finset.univ.filter (fun i : ι => i ∉ S)) → Bool := fun i => z i.1
  have hz : z = gGlue S (gRestrict S z) c0 := (gGlue_restrict S z).symm
  unfold gMarginal
  conv_lhs => rw [hz]
  exact Finset.single_le_sum
    (f := fun c : ↥(Finset.univ.filter (fun i : ι => i ∉ S)) → Bool =>
      p (gGlue S (gRestrict S z) c))
    (fun c _ => hp _) (Finset.mem_univ c0)

/-! ### 2. Agreement with the concrete `Fin n` definitions of `DeltaStar.lean` -/

/-- **The generic glue agrees with `glueBits`.**  The complement finsets are the same, so
the two functions are equal pointwise. -/
theorem gGlue_eq_glueBits {n : ℕ} (S : Finset (Fin n)) (a : ↥S → Bool)
    (c : ComplAssign S) : gGlue S a c = glueBits S a c := by
  funext i
  by_cases h : i ∈ S <;> simp [gGlue, glueBits, h]

/-- **The generic marginal is `marginal`.** -/
theorem gMarginal_eq_marginal {n : ℕ} (p : Prob n) (S : Finset (Fin n))
    (a : ↥S → Bool) : gMarginal p S a = marginal p S a := by
  unfold gMarginal marginal
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [gGlue_eq_glueBits]

/-- **The generic region entropy is `regionEntropy`.** -/
theorem gRegionEntropy_eq_regionEntropy {n : ℕ} (p : Prob n) (S : Finset (Fin n)) :
    gRegionEntropy p S = regionEntropy p S := by
  unfold gRegionEntropy regionEntropy
  rw [funext (gMarginal_eq_marginal p S)]

/-- **The generic CMI is `classicalCMI`.** -/
theorem gCMI_eq_classicalCMI {n : ℕ} (p : Prob n) (A B C : Finset (Fin n)) :
    gCMI p A B C = classicalCMI p A B C := by
  unfold gCMI classicalCMI
  rw [gRegionEntropy_eq_regionEntropy, gRegionEntropy_eq_regionEntropy,
    gRegionEntropy_eq_regionEntropy, gRegionEntropy_eq_regionEntropy]

/-! ### 3. Partitions into independent blocks

The blocks are a finite family `Q : J → Finset ι` with `hQ : ∀ i, ∃! j, i ∈ Q j`: every
site belongs to exactly one block.  The hypothesis is *equivalent* to "the `Q j` are
pairwise disjoint and their union is everything", but phrased so that the block of a site
is a function (`blockOf`) rather than a proposition. -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {J : Type*} [Fintype J] [DecidableEq J]
variable (Q : J → Finset ι) (hQ : ∀ i : ι, ∃! j : J, i ∈ Q j)

/-- **The block containing a site.** -/
def partOf (i : ι) : J := (hQ i).choose

omit [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] in
/-- **A site belongs to its own block.** -/
theorem mem_partOf (i : ι) : i ∈ Q (partOf Q hQ i) := (hQ i).choose_spec.1

omit [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] in
/-- **The block of a site is the only block containing it.** -/
theorem partOf_eq {i : ι} {j : J} (h : i ∈ Q j) : partOf Q hQ i = j :=
  ((hQ i).choose_spec.2 j h).symm

/-- **Unblocking**: a family of block configurations is a configuration on all sites. -/
def unblock (w : (j : J) → Conf ↥(Q j)) : Conf ι :=
  fun i => w (partOf Q hQ i) ⟨i, mem_partOf Q hQ i⟩

/-- **Blocking**: a configuration restricts to a configuration of each block. -/
def block (z : Conf ι) : (j : J) → Conf ↥(Q j) := fun _ i => z i.1

/-- **Blocking and unblocking are inverse.**  The only input is that the block of a site is
unique, so that the block configurations are independent data. -/
def blockEquiv : Conf ι ≃ ((j : J) → Conf ↥(Q j)) where
  toFun := block Q
  invFun := unblock Q hQ
  left_inv z := rfl
  right_inv w := by
    funext j i
    have h : partOf Q hQ (i : ι) = j := partOf_eq Q hQ i.2
    have hs : (⟨partOf Q hQ (i : ι), ⟨(i : ι), mem_partOf Q hQ (i : ι)⟩⟩ : Σ j, ↥(Q j))
        = ⟨j, i⟩ := by
      refine Sigma.ext h ?_
      exact (Subtype.heq_iff_coe_eq (fun x => by
        show x ∈ Q (partOf Q hQ (i : ι)) ↔ x ∈ Q j
        rw [h])).mpr rfl
    exact congrArg (fun s : Σ j, ↥(Q j) => w s.1 s.2) hs

/-- **Evaluation of the block equivalence.** -/
theorem blockEquiv_apply (z : Conf ι) (j : J) : blockEquiv Q hQ z j = gRestrict (Q j) z :=
  rfl

/-- **Evaluation of the inverse block equivalence.** -/
theorem blockEquiv_symm_apply (w : (j : J) → Conf ↥(Q j)) (i : ι) :
    (blockEquiv Q hQ).symm w i = w (partOf Q hQ i) ⟨i, mem_partOf Q hQ i⟩ := rfl

/-- **The part of a region inside a block**, as a finset of the block's own index type.
It is the transcription of `S ∩ Q j` to `↥(Q j)`. -/
def blockRegion (S : Finset ι) (j : J) : Finset ↥(Q j) :=
  Finset.univ.filter (fun i => (i : ι) ∈ S)

omit [Fintype ι] [Fintype J] [DecidableEq J] in
/-- **Membership in the block region** is membership in `S` of the underlying site. -/
theorem mem_blockRegion (S : Finset ι) (j : J) (i : ↥(Q j)) :
    i ∈ blockRegion Q S j ↔ (i : ι) ∈ S := by
  simp [blockRegion]

/-- **The product distribution of independent blocks.**  Each block contributes its own
factor `q j` evaluated at the restriction of the configuration to that block. -/
def prodDist (q : (j : J) → Conf ↥(Q j) → ℝ) : Conf ι → ℝ :=
  fun z => ∏ j, q j (gRestrict (Q j) z)

/-- **The product distribution along the block equivalence.** -/
theorem prodDist_apply (q : (j : J) → Conf ↥(Q j) → ℝ) (z : Conf ι) :
    prodDist Q q z = ∏ j, q j (blockEquiv Q hQ z j) := rfl

/-- **Restrictions agree on `S` exactly when they agree block by block.**  A configuration
is determined by its blocks, so two configurations have the same restriction to `S` iff
their block configurations have the same restrictions to `S ∩ Q j` for every `j`. -/
theorem gRestrict_eq_iff_block (S : Finset ι) (z z' : Conf ι) :
    gRestrict S z = gRestrict S z' ↔
      ∀ j, gRestrict (blockRegion Q S j) (blockEquiv Q hQ z j)
        = gRestrict (blockRegion Q S j) (blockEquiv Q hQ z' j) := by
  constructor
  · intro h j
    funext i
    exact congrFun h ⟨i.1.1, (mem_blockRegion Q S j i).mp i.2⟩
  · intro h
    funext x
    have hi : (⟨x.1, mem_partOf Q hQ x.1⟩ : ↥(Q (partOf Q hQ x.1))) ∈
        blockRegion Q S (partOf Q hQ x.1) :=
      (mem_blockRegion Q S (partOf Q hQ x.1) ⟨x.1, mem_partOf Q hQ x.1⟩).mpr x.2
    have hx := congrFun (h (partOf Q hQ x.1)) ⟨⟨x.1, mem_partOf Q hQ x.1⟩, hi⟩
    exact hx

/-- **The marginal of a product distribution factorises over the blocks.**  For a
configuration `z`, the marginal of `prodDist Q q` on `S` at `z ↾ S` is the product over
the blocks of the block marginal of `q j` on `S ∩ Q j` at `z ↾ (S ∩ Q j)`.

The proof goes through the fibre form of the marginal (`gMarginal_eq_sum_fiber`), the
block equivalence `blockEquiv`, the pointwise factorisation of the indicator function, and
`Finset.prod_univ_sum`. -/
theorem gMarginal_prodDist (S : Finset ι) (q : (j : J) → Conf ↥(Q j) → ℝ) (z : Conf ι) :
    gMarginal (prodDist Q q) S (gRestrict S z)
      = ∏ j, gMarginal (q j) (blockRegion Q S j)
          (gRestrict (blockRegion Q S j) (blockEquiv Q hQ z j)) := by
  classical
  -- Step 1: the marginal at a restriction as a sum over the fibre.
  rw [gMarginal_eq_sum_fiber]
  -- Step 2: reindex the sum over configurations by the block equivalence, and factor the
  -- indicator pointwise.
  have hpoint : ∀ z' : Conf ι,
      (if gRestrict S z' = gRestrict S z then prodDist Q q z' else 0)
        = ∏ j, (if gRestrict (blockRegion Q S j) (blockEquiv Q hQ z' j)
              = gRestrict (blockRegion Q S j) (blockEquiv Q hQ z j)
            then q j (blockEquiv Q hQ z' j) else 0) := by
    intro z'
    have hiff := gRestrict_eq_iff_block Q hQ S z' z
    by_cases h : ∀ j, gRestrict (blockRegion Q S j) (blockEquiv Q hQ z' j)
        = gRestrict (blockRegion Q S j) (blockEquiv Q hQ z j)
    · rw [if_pos (hiff.mpr h), prodDist_apply]
      exact Finset.prod_congr rfl (fun j _ => by rw [if_pos (h j)])
    · rw [if_neg (fun hz => h (hiff.mp hz))]
      symm
      obtain ⟨j₀, hj₀⟩ : ∃ j, ¬ (gRestrict (blockRegion Q S j) (blockEquiv Q hQ z' j)
          = gRestrict (blockRegion Q S j) (blockEquiv Q hQ z j)) := by
        by_contra hc
        exact h (fun j => by by_contra hj; exact hc ⟨j, hj⟩)
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)
  simp_rw [hpoint]
  -- Step 3: reindex by the block equivalence.
  rw [Fintype.sum_equiv (blockEquiv Q hQ)
    (fun z' : Conf ι => ∏ j,
      (if gRestrict (blockRegion Q S j) (blockEquiv Q hQ z' j)
          = gRestrict (blockRegion Q S j) (blockEquiv Q hQ z j)
        then q j (blockEquiv Q hQ z' j) else 0))
    (fun w : (j : J) → Conf ↥(Q j) => ∏ j,
      (if gRestrict (blockRegion Q S j) (w j)
          = gRestrict (blockRegion Q S j) (blockEquiv Q hQ z j)
        then q j (w j) else 0))
    (fun z' => rfl)]
  -- Step 4: factor the sum of a product over the block configurations.
  have hprod := Finset.prod_univ_sum
    (t := fun j : J => (Finset.univ : Finset (Conf ↥(Q j))))
    (f := fun j (w : Conf ↥(Q j)) => if gRestrict (blockRegion Q S j) w
        = gRestrict (blockRegion Q S j) (blockEquiv Q hQ z j) then q j w else 0)
  rw [Fintype.piFinset_univ] at hprod
  rw [← hprod]
  -- Step 5: each factor is the block marginal at a restriction.
  refine Finset.prod_congr rfl (fun j _ => ?_)
  exact (gMarginal_eq_sum_fiber (q j) (blockRegion Q S j)
    (gRestrict (blockRegion Q S j) (blockEquiv Q hQ z j))).symm

end

end QuantumComplexityTheory.Shallow2DBoundary
