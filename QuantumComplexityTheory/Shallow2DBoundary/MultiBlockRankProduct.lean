import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.FamilyProduct
import QuantumComplexityTheory.Shallow2DBoundary.StripRank
import QuantumComplexityTheory.Shallow2DBoundary.MultiBlockProduct
import QuantumComplexityTheory.Shallow2DBoundary.TwoBlockRankProduct

/-!

# shallow-2d formalization: the cut-rank product over many blocks (P9.139)

Theorem P9.139 (product-block bound, source P35-1) says that if a state is a tensor
product of factors on blocks `R_1, …, R_m` that partition the register, and the cut
rank at `S` is at least `2`, then one block already carries a cut of rank at least
`2`. The first linear-algebra step is the **rank product**

`cutRank ψ S = ∏_i cutRank (ψ restricted to R_i) (S ∩ R_i)`.

`TwoBlockRankProduct.cutRank_twoBlock_product` proves the two-block case.
`StripRank.cutRank_familyProductState_general` proves the `Finset`-indexed case by
induction on the block family. This file proves the **`Fin m`-indexed** case for the
product state `MultiBlockProduct.indexedProductState` by induction on `m`, along
the route of the P9.139 proof:

* merge the first block off with `indexedProductState_succ_eq_twoStripOn`, the
  `Fin.succ` sibling of `MultiBlockProduct.indexedProductState_option_eq_twoStrip`
  (splitting the product at `i = 0` with `Fin.prod_univ_succ` instead of
  `Fintype.prod_option`), so that the state becomes a two-block state whose second
  factor is the product state of the remaining blocks;
* apply the two-block rank product (`cutRank_twoBlock_product`);
* read the block cut rank of the remaining factor on `univ \ R 0` through the whole
  register (`cutRankOn_eq_cutRank_of_inflate`), which turns it into the cut rank of
  the `Fin m`-indexed product state of the remaining blocks;
* apply the induction hypothesis to the remaining blocks and close with
  `Fin.prod_univ_succ`.

## Contents

* `cutRank_indexedProductState`: the rank product for an `m`-indexed product state;
* `exists_block_rank_two_of_indexedProductState`: its `2 ≤` corollary — a cut rank
  of at least `2` forces some block to have local cut rank at least `2`.

## What is *not* claimed

Nothing here is the P9.139 statement itself. In particular this file does **not**
touch

* `corr` (`Corr`, the cut being non-product at the level of reduced states) or the
  equivalence "local cut rank `≥ 2` ⟺ the whole block cut is non-product";
* the witness size `t_×`, its upper bound `t_× ≤ max_i |R_i|`, or any counting of the
  support `|A| + |B|`;
* normalization of the local factors, circuits, or any relation between `φ i` and a
  circuit preparing the state.

The rank product is the only thing proved here. The covering hypothesis
`(univ : Finset (Fin m)).biUnion R = univ` is accepted for signature compatibility
with the printed statement, but — as in `StripRank.cutRank_familyProductState_general`
and `MultiBlockProduct.indexedProductState_option_eq_twoStrip_of_cover` — it is not
used: only pairwise disjointness of the blocks enters the identity.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-- `0` is not the successor of an index in `Fin (m+1)`. -/
private lemma zero_ne_fin_succ {m : ℕ} (i : Fin m) : (0 : Fin (m + 1)) ≠ i.succ :=
  fun h => Fin.succ_ne_zero i h.symm

/-! ### Reading a block cut rank through the whole register

The cut rank of a state on a block `C` is defined with `cutMatrixOn C`, whose rows
and columns are assignments on `T` and on `C \ T`. To compare it with the cut rank
of a global state, we inflate the block state to the whole register (the values on
the junk coordinates outside `C` are ignored) with `StripRank.cutRankOn_inflate`,
and pass between `↥univ → Bool` and `BitString n` through the canonical
identification `y ↦ (q ↦ y ⟨q, mem_univ q⟩)`. -/

/-- A global cut rank is the cut rank of the same state read as a state on the
whole register. -/
lemma cutRank_eq_cutRankOn_univ {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    cutRank ψ S =
      cutRankOn (Finset.univ : Finset (Fin n))
        (fun y : ↥(Finset.univ : Finset (Fin n)) → Bool =>
          ψ (fun q => y ⟨q, Finset.mem_univ q⟩)) S := by
  unfold cutRank cutRankOn
  rw [cutMatrixOn_univ_eq_cutMatrix]
  rfl

/-- The block cut rank of a state on `C` equals the block cut rank of its
inflation to the whole register. -/
lemma cutRankOn_eq_cutRankOn_univ_inflate {n : ℕ} {C : Finset (Fin n)}
    (σ : (↥C → Bool) → ℂ) (S : Finset (Fin n)) :
    cutRankOn C σ (S ∩ C) =
      cutRankOn (Finset.univ : Finset (Fin n))
        (fun y : ↥(Finset.univ : Finset (Fin n)) → Bool =>
          σ (fun q : ↥C => y ⟨q.1, Finset.subset_univ C q.2⟩)) S :=
  (cutRankOn_inflate (C := C) (C' := Finset.univ) (Finset.subset_univ C) σ
    (fun y : ↥(Finset.univ : Finset (Fin n)) → Bool =>
      σ (fun q : ↥C => y ⟨q.1, Finset.subset_univ C q.2⟩))
    (fun _ => rfl) S).symm

/-- **Block cut rank read on the whole register.** If the global state `ψ` is the
block state `σ` read through the restriction to `C`, then the cut rank of `σ`
inside `C` is the cut rank of `ψ`. -/
lemma cutRankOn_eq_cutRank_of_inflate {n : ℕ} {C : Finset (Fin n)}
    (σ : (↥C → Bool) → ℂ) (ψ : State n)
    (hψ : ∀ x : BitString n, ψ x = σ (restrictBits C x)) (S : Finset (Fin n)) :
    cutRankOn C σ (S ∩ C) = cutRank ψ S := by
  rw [cutRankOn_eq_cutRankOn_univ_inflate σ S, cutRank_eq_cutRankOn_univ ψ S]
  congr 1
  funext y
  exact (hψ (fun q : Fin n => y ⟨q, Finset.mem_univ q⟩)).symm

/-- The block-local product state on `C`, read on the whole register, is the
global `Fin m`-indexed product state. -/
lemma indexedProductStateOn_univ_eq {n : ℕ} {m : ℕ}
    (C : Finset (Fin n)) (R : Fin m → Finset (Fin n)) (hR : ∀ i, R i ⊆ C)
    (φ : (i : Fin m) → (↥(R i) → Bool) → ℂ) :
    (fun y : ↥(Finset.univ : Finset (Fin n)) → Bool =>
        indexedProductStateOn C R hR φ (fun q : ↥C => y ⟨q.1, Finset.subset_univ C q.2⟩)) =
      (fun y : ↥(Finset.univ : Finset (Fin n)) → Bool =>
        indexedProductState R φ (fun q : Fin n => y ⟨q, Finset.mem_univ q⟩)) := by
  funext y
  rw [indexedProductStateOn_apply, indexedProductState_apply]
  exact Finset.prod_congr rfl (fun i _ => congrArg (φ i) (funext fun _ => rfl))

/-! ### Merging the first block off a `Fin (m+1)`-indexed product -/

/-- **Merge lemma for a `Fin (m+1)`-indexed product state.** Splitting the product
at `i = 0` with `Fin.prod_univ_succ` writes the state as the two-block state on
`R 0` and on the complementary block `univ \ R 0`; the second factor is the
block-local product state of the remaining blocks `i ↦ R i.succ`.

This is the `Fin.succ` form of the `Option`-indexed merge lemma
`MultiBlockProduct.indexedProductState_option_eq_twoStrip` (with the remaining
blocks indexed by `Fin m`). The two identities are proved the same way, one line at
a time: split the product at the distinguished index and compare the local factors
pointwise; only pairwise disjointness is used. -/
theorem indexedProductState_succ_eq_twoStripOn {n : ℕ} {m : ℕ}
    (R : Fin (m + 1) → Finset (Fin n))
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (φ : (i : Fin (m + 1)) → (↥(R i) → Bool) → ℂ) :
    indexedProductState R φ =
      twoStripState (R 0) (Finset.univ \ R 0) (φ 0)
        (indexedProductStateOn (Finset.univ \ R 0) (fun i : Fin m => R i.succ)
          (fun i => subset_sdiff_univ_of_disjoint (hdisj 0 i.succ (zero_ne_fin_succ i)))
          (fun i => φ i.succ)) := by
  funext x
  rw [indexedProductState_apply, twoStripState, Fin.prod_univ_succ,
    indexedProductStateOn_apply]
  exact congrArg (fun z => φ 0 (restrictBits (R 0) x) * z)
    (Finset.prod_congr rfl (fun i _ => congrArg (φ i.succ) (funext fun _ => rfl)))

/-! ### The rank product -/

/-- **P9.139, first step: the cut-rank product over many blocks.** For a state that
is the product of one factor per block `R i`, with the blocks pairwise disjoint, the
cut rank at `S` is the product of the ranks of the local cut matrices
`cutMatrixOn (R i) (φ i) (S ∩ R i)`.

The proof is the induction on `m` described in the file header: merge the first
block off, apply the two-block rank product, read the remaining factor through the
whole register, apply the induction hypothesis and close with `Fin.prod_univ_succ`. -/
theorem cutRank_indexedProductState_aux {n : ℕ} (m : ℕ) :
    ∀ (R : Fin m → Finset (Fin n)),
      (∀ i j, i ≠ j → Disjoint (R i) (R j)) →
      ∀ (φ : (i : Fin m) → (↥(R i) → Bool) → ℂ) (S : Finset (Fin n)),
        cutRank (indexedProductState R φ) S =
          ∏ i : Fin m, (cutMatrixOn (R i) (φ i) (S ∩ R i)).rank := by
  induction m with
  | zero =>
      intro R _hdisj φ S
      have hone : indexedProductState R φ = fun _ : BitString n => (1 : ℂ) := by
        funext x
        rw [indexedProductState_apply]
        simp
      rw [hone, cutRank_const_one]
      simp
  | succ m ih =>
      intro R hdisj φ S
      have hcover : R 0 ∪ (Finset.univ \ R 0) = (Finset.univ : Finset (Fin n)) :=
        Finset.union_sdiff_of_subset (Finset.subset_univ (R 0))
      -- the two-block form of the state, then the two-block rank product
      have hstep :
          cutRank (indexedProductState R φ) S =
            (cutMatrixOn (R 0) (φ 0) (S ∩ R 0)).rank *
              (cutMatrixOn (Finset.univ \ R 0)
                (indexedProductStateOn (Finset.univ \ R 0) (fun i : Fin m => R i.succ)
                  (fun i => subset_sdiff_univ_of_disjoint (hdisj 0 i.succ (zero_ne_fin_succ i)))
                  (fun i => φ i.succ))
                (S ∩ (Finset.univ \ R 0))).rank := by
        rw [indexedProductState_succ_eq_twoStripOn R hdisj φ]
        exact cutRank_twoBlock_product disjoint_sdiff_self_right hcover (φ 0) _ S
      -- the remaining factor is the `Fin m`-indexed product state of the rest
      have hrest :
          (cutMatrixOn (Finset.univ \ R 0)
            (indexedProductStateOn (Finset.univ \ R 0) (fun i : Fin m => R i.succ)
              (fun i => subset_sdiff_univ_of_disjoint (hdisj 0 i.succ (zero_ne_fin_succ i)))
              (fun i => φ i.succ))
            (S ∩ (Finset.univ \ R 0))).rank =
          ∏ i : Fin m, (cutMatrixOn (R i.succ) (φ i.succ) (S ∩ R i.succ)).rank := by
        show cutRankOn (Finset.univ \ R 0)
            (indexedProductStateOn (Finset.univ \ R 0) (fun i : Fin m => R i.succ)
              (fun i => subset_sdiff_univ_of_disjoint (hdisj 0 i.succ (zero_ne_fin_succ i)))
              (fun i => φ i.succ))
            (S ∩ (Finset.univ \ R 0)) =
          ∏ i : Fin m, (cutMatrixOn (R i.succ) (φ i.succ) (S ∩ R i.succ)).rank
        rw [cutRankOn_eq_cutRank_of_inflate _ _ (fun x => ?_) S]
        · exact ih (fun i : Fin m => R i.succ)
            (fun i j hij => hdisj i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)))
            (fun i => φ i.succ) S
        · rw [indexedProductState_apply, indexedProductStateOn_apply]
          exact Finset.prod_congr rfl (fun i _ =>
            congrArg (φ i.succ) (funext fun _ => rfl))
      rw [hstep, hrest, Fin.prod_univ_succ]

/-- **P9.139, first step: the cut-rank product over the blocks of a product state.**
For `m` blocks `R i` that are pairwise disjoint (and cover the register) and a state
that is the product of one factor `φ i` per block, the cut rank at `S` is the
product of the ranks of the local cut matrices. -/
theorem cutRank_indexedProductState {n : ℕ} {m : ℕ} {R : Fin m → Finset (Fin n)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (_hcover : (Finset.univ : Finset (Fin m)).biUnion R = Finset.univ)
    (φ : (i : Fin m) → (↥(R i) → Bool) → ℂ) (S : Finset (Fin n)) :
    cutRank (indexedProductState R φ) S =
      ∏ i : Fin m, (cutMatrixOn (R i) (φ i) (S ∩ R i)).rank :=
  cutRank_indexedProductState_aux m R hdisj φ S

/-- **P9.139, first step: one block already has cut rank at least two.** A product
of nonnegative local cut ranks that is at least `2` cannot have all factors at most
`1`, so some block `R i` has `cutMatrixOn (R i) (φ i) (S ∩ R i)` of rank at least
`2`. -/
theorem exists_block_rank_two_of_indexedProductState {n : ℕ} {m : ℕ}
    {R : Fin m → Finset (Fin n)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hcover : (Finset.univ : Finset (Fin m)).biUnion R = Finset.univ)
    (φ : (i : Fin m) → (↥(R i) → Bool) → ℂ) (S : Finset (Fin n))
    (h : 2 ≤ cutRank (indexedProductState R φ) S) :
    ∃ i : Fin m, 2 ≤ (cutMatrixOn (R i) (φ i) (S ∩ R i)).rank := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hle : cutRank (indexedProductState R φ) S ≤ 1 := by
    rw [cutRank_indexedProductState hdisj hcover φ S]
    refine Finset.prod_le_one (fun i _ => ?_)
    have := hcon i
    omega
  omega

end

end QuantumComplexityTheory.Shallow2DBoundary
