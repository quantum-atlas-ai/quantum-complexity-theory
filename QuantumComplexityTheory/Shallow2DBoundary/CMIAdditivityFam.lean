import QuantumComplexityTheory.Shallow2DBoundary.ProdFam
import QuantumComplexityTheory.Shallow2DBoundary.CliffordTruncationB

set_option autoImplicit false

/-!

# `L9.52` (general `J`): additivity of the CMI over independent blocks

Inventory row `L9.52` (source `P20-5`, quoted in `PAPER-STRUCTURED-v20.md` §9.26.8):

> **Lemma L9.52.** If `p = ⊗_{j} p_j` (independent components) and `A, B, C` decompose
> along the components, `A_j = A ∩ Q_j` etc., then
> `I_p(A : C | B) = ∑_j I_{p_j}(A_j : C_j | B_j)`.

`CMIAdditivity2.lean` proves the two-block case.  This file proves the general case, for
an arbitrary finite family of blocks `Q : J → Finset ι` with `hQ : ∀ i, ∃! j, i ∈ Q j`:

* `gRegionEntropy_prodDist`: `H(⊗_j q_j, S) = ∑_j H(q_j, S ∩ Q_j)`;
* `gCMI_prodDist`: `I_{⊗_j q_j}(A : C | B) = ∑_j I_{q_j}(A ∩ Q_j : C ∩ Q_j | B ∩ Q_j)`;
* `gCMI_prodFam`: the same for `Fin J`, with the hypothesis in the form used by `L9.52`
  (the blocks are pairwise disjoint and their union is `univ`), the product distribution
  being `prodFam Q q` (`ProdFam.lean`).

Route.  Rather than inducting on the number of blocks — which would force the region
entropies through a chain of block-union subtypes — the entropy identity is proved
directly, in the same way as the two-block case but with the number of blocks arbitrary:

1. the marginal of the product factorises over the blocks (`gMarginal_prodDist` of
   `ProductDist.lean`, at an arbitrary assignment on `S`);
2. assignments on `S` split into one assignment per block piece `S ∩ Q_j`
   (`regionEquiv`), and the entropy of a product distribution on a dependent product of
   assignment spaces is the sum of the fibre entropies (`shannonEntropy_pi_dep`, proved
   in `CliffordTruncationB.lean`);
3. each block marginal is normalised because the block distribution is (`sum_gMarginal`).

Nothing needs positivity, only the normalisations `∑ z, q j z = 1`: the factorisations are
algebraic in `Real.negMulLog`.  The `J+1` bridge `prodFam_split` of `ProdFam.lean` records
the inductive reduction of the block count but is not used below.

Scope.  This proves the formal statement of `L9.52` for the `gCMI` of `ProductDist.lean`
(the classical CMI `H(AB) + H(BC) - H(B) - H(ABC)`).  It says nothing about the shallow-2d
problem beyond this identity.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {J : Type*} [Fintype J] [DecidableEq J]
variable (Q : J → Finset ι)

/-! ### 1. Splitting an assignment on a region into its block pieces -/

/-- **The transcription of the part of `S` inside a block `T`.**  Both sides consist of the
sites in `S ∩ T`; one is a subtype of the block `↥T`, the other a subtype of the sites. -/
def partInEquiv (T S : Finset ι) : ↥(partIn T S) ≃ ↥(S ∩ T) where
  toFun i := ⟨(i.1 : ι), Finset.mem_inter.mpr ⟨mem_partIn.mp i.2, i.1.2⟩⟩
  invFun x := ⟨⟨(x : ι), (Finset.mem_inter.mp x.2).2⟩, mem_partIn.mpr (Finset.mem_inter.mp x.2).1⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- **An assignment on `S` split by the blocks**: a site of `S` is packaged together with the
unique block containing it. -/
def regionSigma (hQ : ∀ i : ι, ∃! j : J, i ∈ Q j) (S : Finset ι) :
    ↥S ≃ Σ j : J, ↥(S ∩ Q j) where
  toFun x :=
    ⟨partOf Q hQ (x : ι), ⟨(x : ι), Finset.mem_inter.mpr ⟨x.2, mem_partOf Q hQ (x : ι)⟩⟩⟩
  invFun s := ⟨(s.2 : ι), (Finset.mem_inter.mp s.2.2).1⟩
  left_inv _ := Subtype.ext rfl
  right_inv s := by
    obtain ⟨j, x⟩ := s
    have hj : partOf Q hQ (x : ι) = j := partOf_eq Q hQ (Finset.mem_inter.mp x.2).2
    refine Sigma.ext hj ?_
    exact (Subtype.heq_iff_coe_eq (fun y => by
      show y ∈ S ∩ Q (partOf Q hQ (x : ι)) ↔ y ∈ S ∩ Q j
      rw [hj])).mpr rfl

/-- **Assignments on a region split into one assignment per block piece `S ∩ Q j`.**  This is
the general-partition form of the two-block `splitEquiv` of `MarginalProd2.lean`, with the
pieces kept at the level of the sites. -/
def regionEquiv (hQ : ∀ i : ι, ∃! j : J, i ∈ Q j) (S : Finset ι) :
    (↥S → Bool) ≃ ((j : J) → ↥(S ∩ Q j) → Bool) :=
  (Equiv.arrowCongr (regionSigma Q hQ S) (Equiv.refl Bool)).trans
    (Equiv.piCurry (fun (j : J) (_ : ↥(S ∩ Q j)) => Bool))

omit [Fintype ι] [Fintype J] [DecidableEq J] in
/-- **Evaluation of the region splitting**: the value at `(j, x)` is the value of the
assignment at the site `x`, read in the block `Q j`. -/
theorem regionEquiv_apply (hQ : ∀ i : ι, ∃! j : J, i ∈ Q j) (S : Finset ι)
    (b : ↥S → Bool) (j : J) (x : ↥(S ∩ Q j)) :
    regionEquiv Q hQ S b j x = b ⟨(x : ι), (Finset.mem_inter.mp x.2).1⟩ := by
  simp only [regionEquiv, Equiv.trans_apply, Equiv.piCurry_apply, Sigma.curry,
    Equiv.arrowCongr_apply]
  rfl

/-! ### 2. The marginal of a product distribution factorises over the blocks -/

/-- **The piece of an assignment on `S` inside the block `Q j`**, transcribed to the block's
own index type `↥(Q j)`. -/
def pieceFun (S : Finset ι) (a : ↥S → Bool) : (j : J) → ↥(partIn (Q j) S) → Bool :=
  fun _ i => a ⟨(i.1 : ι), mem_partIn.mp i.2⟩

omit [Fintype ι] [Fintype J] [DecidableEq J] in
/-- **Restriction to a block commutes with restriction to the region.** -/
theorem pieceFun_restrict (S : Finset ι) (j : J) (z : Conf ι) :
    gRestrict (partIn (Q j) S) (gRestrict (Q j) z) = pieceFun Q S (gRestrict S z) j := rfl

/-- **The marginal of `prodDist Q q` on `S` factorises over the blocks**, at an arbitrary
assignment `a` on `S` (not only at the restrictions of a global configuration).  This is
`gMarginal_prodDist` with the generic assignment supplied by `gGlue`. -/
theorem gMarginal_prodDist_apply (hQ : ∀ i : ι, ∃! j : J, i ∈ Q j) (S : Finset ι)
    (q : (j : J) → Conf ↥(Q j) → ℝ) (a : ↥S → Bool) :
    gMarginal (prodDist Q q) S a
      = ∏ j, gMarginal (q j) (partIn (Q j) S) (pieceFun Q S a j) := by
  have h := gMarginal_prodDist Q hQ S q (gGlue S a (fun _ => false))
  rw [gRestrict_glue] at h
  rw [h]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [blockEquiv_apply]
  refine congrArg (gMarginal (q j) (partIn (Q j) S)) ?_
  exact (pieceFun_restrict Q S j (gGlue S a (fun _ => false))).trans
    (congrFun (congrArg (pieceFun Q S) (gRestrict_glue S a (fun _ => false))) j)

/-! ### 3. Additivity of the region entropies -/

/-- **The `j`-th block marginal, read on the region-side piece `S ∩ Q j`.**  The block
marginal lives on the block index type `↥(Q j)`; `partInEquiv` transports it to the
region-side piece. -/
def localMargFam (S : Finset ι) (q : (j : J) → Conf ↥(Q j) → ℝ) (j : J) :
    (↥(S ∩ Q j) → Bool) → ℝ :=
  fun c => gMarginal (q j) (partIn (Q j) S) (fun i => c (partInEquiv (Q j) S i))

omit [Fintype ι] [Fintype J] [DecidableEq J] in
/-- **The block marginals are normalised**, because the block distributions are.  This is
`sum_gMarginal` transported along `partInEquiv`. -/
theorem sum_localMargFam (S : Finset ι) (q : (j : J) → Conf ↥(Q j) → ℝ)
    (hq : ∀ j, ∑ z, q j z = 1) (j : J) : ∑ c, localMargFam Q S q j c = 1 := by
  have hsum := Fintype.sum_equiv (Equiv.arrowCongr (partInEquiv (Q j) S) (Equiv.refl Bool)).symm
    (localMargFam Q S q j) (gMarginal (q j) (partIn (Q j) S)) (fun c => rfl)
  rw [hsum, sum_gMarginal, hq j]

/-- **The region entropy of a product distribution is the sum of the block region
entropies.**  Only the normalisations `∑ z, q j z = 1` enter: the marginal factorisation,
the splitting `regionEquiv` of the assignments on `S`, and the dependent-product additivity
`shannonEntropy_pi_dep` of `CliffordTruncationB.lean`. -/
theorem gRegionEntropy_prodDist (hQ : ∀ i : ι, ∃! j : J, i ∈ Q j) (S : Finset ι)
    (q : (j : J) → Conf ↥(Q j) → ℝ) (hq : ∀ j, ∑ z, q j z = 1) :
    gRegionEntropy (prodDist Q q) S = ∑ j, gRegionEntropy (q j) (partIn (Q j) S) := by
  have hM : gMarginal (prodDist Q q) S
      = fun b => ∏ j, localMargFam Q S q j (regionEquiv Q hQ S b j) := by
    funext b
    rw [gMarginal_prodDist_apply Q hQ S q b]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have harg : pieceFun Q S b j
        = fun i => (regionEquiv Q hQ S b j) (partInEquiv (Q j) S i) := by
      funext i
      rw [regionEquiv_apply]
      exact congrArg b (Subtype.ext rfl)
    rw [harg]
    rfl
  have hsplit : shannonEntropy (fun b : ↥S → Bool =>
        ∏ j, localMargFam Q S q j (regionEquiv Q hQ S b j))
      = shannonEntropy (fun w : ((j : J) → ↥(S ∩ Q j) → Bool) =>
          ∏ j, localMargFam Q S q j (w j)) :=
    shannonEntropy_equiv (regionEquiv Q hQ S)
      (fun w : ((j : J) → ↥(S ∩ Q j) → Bool) => ∏ j, localMargFam Q S q j (w j))
  change shannonEntropy (gMarginal (prodDist Q q) S)
    = ∑ j, shannonEntropy (gMarginal (q j) (partIn (Q j) S))
  rw [hM, hsplit]
  refine (shannonEntropy_pi_dep (f := localMargFam Q S q)
    (hf := fun j => sum_localMargFam Q S q hq j)).trans ?_
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact shannonEntropy_equiv
    (Equiv.arrowCongr (partInEquiv (Q j) S) (Equiv.refl Bool)).symm
    (gMarginal (q j) (partIn (Q j) S))

/-! ### 4. Additivity of the CMI -/

/-- **Additivity of the CMI over an arbitrary finite family of independent blocks**
(general case of `L9.52`).  If the blocks `Q j` are a partition of the sites, `q j` is a
normalised distribution on the block `Q j`, and `prodDist Q q` is the product distribution
on all sites, then the CMI of the product is the sum of the block CMIs, each taken on its
own part of the regions. -/
theorem gCMI_prodDist (hQ : ∀ i : ι, ∃! j : J, i ∈ Q j)
    (q : (j : J) → Conf ↥(Q j) → ℝ) (hq : ∀ j, ∑ z, q j z = 1) (A B C : Finset ι) :
    gCMI (prodDist Q q) A B C
      = ∑ j, gCMI (q j) (partIn (Q j) A) (partIn (Q j) B) (partIn (Q j) C) := by
  have hES : ∀ S : Finset ι, gRegionEntropy (prodDist Q q) S
      = ∑ j, gRegionEntropy (q j) (partIn (Q j) S) :=
    fun S => gRegionEntropy_prodDist Q hQ S q hq
  simp only [gCMI, hES, partIn_union]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- The CMI of the whole product vanishes when each block CMI is zero. -/
theorem gCMI_prodDist_eq_zero (hQ : ∀ i : ι, ∃! j : J, i ∈ Q j)
    (q : (j : J) → Conf ↥(Q j) → ℝ) (hq : ∀ j, ∑ z, q j z = 1) (A B C : Finset ι)
    (h : ∀ j, gCMI (q j) (partIn (Q j) A) (partIn (Q j) B) (partIn (Q j) C) = 0) :
    gCMI (prodDist Q q) A B C = 0 := by
  rw [gCMI_prodDist Q hQ q hq A B C]
  exact Finset.sum_eq_zero (fun j _ => h j)

/-- A uniform block CMI bound is multiplied by the number of blocks for the whole product. -/
theorem gCMI_prodDist_le_card_mul (hQ : ∀ i : ι, ∃! j : J, i ∈ Q j)
    (q : (j : J) → Conf ↥(Q j) → ℝ) (hq : ∀ j, ∑ z, q j z = 1)
    (A B C : Finset ι) {M : ℝ}
    (hM : ∀ j, gCMI (q j) (partIn (Q j) A) (partIn (Q j) B) (partIn (Q j) C) ≤ M) :
    gCMI (prodDist Q q) A B C ≤ (Fintype.card J : ℝ) * M := by
  rw [gCMI_prodDist Q hQ q hq A B C]
  calc
    _ ≤ ∑ _j : J, M := Finset.sum_le_sum (fun j _ => hM j)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### 5. The `Fin J` form, with the blocks pairwise disjoint and covering -/

variable {J' : ℕ}

/-- **Additivity of the region entropy over `J` independent blocks**, for the product
distribution `prodFam`. -/
theorem gRegionEntropy_prodFam (Qf : Fin J' → Finset ι)
    (hdisj : ∀ j j' : Fin J', j ≠ j' → Disjoint (Qf j) (Qf j'))
    (hcover : Finset.univ.biUnion Qf = Finset.univ)
    (q : (j : Fin J') → Conf ↥(Qf j) → ℝ) (hq : ∀ j, ∑ z, q j z = 1) (S : Finset ι) :
    gRegionEntropy (prodFam Qf q) S
      = ∑ j, gRegionEntropy (q j) (partIn (Qf j) S) := by
  have hQu : ∀ i : ι, ∃! j : Fin J', i ∈ Qf j :=
    existsUnique_of_pairwiseDisjoint_cover (Q := Qf) hdisj hcover
  exact gRegionEntropy_prodDist Qf hQu S q hq

/-- **Additivity of the CMI over `J` independent blocks** (general case of `L9.52`), in the
form in which the lemma is stated: the blocks `Qf : Fin J → Finset ι` are pairwise disjoint
and their union is `univ`, `q j` is a normalised distribution on `Qf j`, and `prodFam Qf q`
is their product distribution on all sites.  Then

`I(prodFam Qf q, A : C | B) = ∑_j I(q j, A_j : C_j | B_j)` with `A_j = partIn (Qf j) A`. -/
theorem gCMI_prodFam (Qf : Fin J' → Finset ι)
    (hdisj : ∀ j j' : Fin J', j ≠ j' → Disjoint (Qf j) (Qf j'))
    (hcover : Finset.univ.biUnion Qf = Finset.univ)
    (q : (j : Fin J') → Conf ↥(Qf j) → ℝ) (hq : ∀ j, ∑ z, q j z = 1)
    (A B C : Finset ι) :
    gCMI (prodFam Qf q) A B C
      = ∑ j, gCMI (q j) (partIn (Qf j) A) (partIn (Qf j) B) (partIn (Qf j) C) := by
  have hQu : ∀ i : ι, ∃! j : Fin J', i ∈ Qf j :=
    existsUnique_of_pairwiseDisjoint_cover (Q := Qf) hdisj hcover
  exact gCMI_prodDist Qf hQu q hq A B C

end

end QuantumComplexityTheory.Shallow2DBoundary
