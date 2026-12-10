import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.StripRank

/-!

# shallow-2d formalization: the two-block cut-rank product (P9.139, first step)

Theorem P9.139 (product-block bound, source P35-1) says that if a state is a tensor
product of factors on blocks `R_1, …, R_B` and the cut rank at `S` is at least `2`,
then one block already carries a cut of rank at least `2` (and hence is a witness of
size at most that block). Its first linear-algebra step is the **rank product**

`cutRank ψ S = ∏_j cutRank (ψ restricted to R_j) (S ∩ R_j)`.

This file only formalizes that step for **two blocks**, in the exact form consumed by
the P9.139 argument:

* `cutRank_twoBlock_product`: for a state `ψ` that is the product of a factor on `R1`
  and a factor on `R2` (disjoint blocks covering the register), the cut rank at `S` is
  the product of the ranks of the two local cut matrices
  `cutMatrixOn R1 φ1 (S ∩ R1)` and `cutMatrixOn R2 φ2 (S ∩ R2)`;
* `exists_block_rank_two_of_two_le`: if that cut rank is at least `2`, then at least one
  of the two local cut matrices has rank at least `2`;
* `exists_block_cutRankOn_two_le_of_familyProductState`: the same factor argument for an
  arbitrary pairwise disjoint finite family of blocks, through the family form of the
  rank product (`StripRank.cutRank_familyProductState_general`).

## What is *not* claimed

Nothing here is the P9.139 statement itself. In particular this file does **not** touch

* `corr` (`Corr`, the cut being non-product at the level of reduced states) or the
  equivalence "local cut rank `≥ 2` ⟺ the whole block cut is non-product";
* the witness size `t_×`, its upper bound `t_× ≤ max_j |R_j|`, or any counting of the
  support `|A| + |B|`;
* normalization of the local factors, circuits, or any relation between `φ_j` and a
  circuit preparing the state.

Those are separate steps. The rank product is the only thing proved here.

## Relation to `StripRank.lean`

`StripRank.cutRank_twoStrip` already states the same identity, phrased with `cutRankOn`
(which is definitionally `(cutMatrixOn …).rank`). `cutRank_twoBlock_product` is the
consumer-facing restatement using the local cut matrices directly, proved along the
route recorded in the P9.139 proof: reindexing the cut matrix to a Kronecker product
(`StripRank.cutMatrix_twoStrip_reindex`), invariance of the rank under a bijective
reindexing (`Matrix.rank_submatrix`), and multiplicativity of the rank under the
Kronecker product (`StripRank.rank_kron`). It contains no new mathematics beyond that
restatement; the `2 ≤` splitting corollaries are the new content of this file.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### The rank product for two blocks -/

/-- **P9.139, first step (two blocks): the cut-rank product.** For a state that is the
product of a factor on `R1` and a factor on `R2`, with `R1` and `R2` disjoint and
covering the register, the cut rank at `S` is the product of the ranks of the two local
cut matrices. -/
theorem cutRank_twoBlock_product {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hdisj : Disjoint R1 R2) (hcover : R1 ∪ R2 = Finset.univ)
    (φ1 : (↥R1 → Bool) → ℂ) (φ2 : (↥R2 → Bool) → ℂ) (S : Finset (Fin n)) :
    cutRank (twoStripState R1 R2 φ1 φ2) S =
      (cutMatrixOn R1 φ1 (S ∩ R1)).rank * (cutMatrixOn R2 φ2 (S ∩ R2)).rank := by
  have hre := Matrix.rank_submatrix (cutMatrix (twoStripState R1 R2 φ1 φ2) S)
    (assignSplit hcover hdisj S).symm (assignSplitCompl hcover hdisj S).symm
  unfold cutRank
  rw [← hre, cutMatrix_twoStrip_reindex hdisj hcover φ1 φ2 S,
    rank_kron (cutMatrixOn R1 φ1 (S ∩ R1)) (cutMatrixOn R2 φ2 (S ∩ R2))]

/-- **P9.139, first step (two blocks): one block already has rank at least two.**
A cut rank of at least `2` cannot come from a product of two local ranks that are both
at most `1`. -/
theorem exists_block_rank_two_of_two_le {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hdisj : Disjoint R1 R2) (hcover : R1 ∪ R2 = Finset.univ)
    (φ1 : (↥R1 → Bool) → ℂ) (φ2 : (↥R2 → Bool) → ℂ) (S : Finset (Fin n))
    (h : 2 ≤ cutRank (twoStripState R1 R2 φ1 φ2) S) :
    2 ≤ (cutMatrixOn R1 φ1 (S ∩ R1)).rank ∨
      2 ≤ (cutMatrixOn R2 φ2 (S ∩ R2)).rank := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h1' : (cutMatrixOn R1 φ1 (S ∩ R1)).rank ≤ 1 := by omega
  have h2' : (cutMatrixOn R2 φ2 (S ∩ R2)).rank ≤ 1 := by omega
  have hprod : cutRank (twoStripState R1 R2 φ1 φ2) S ≤ 1 := by
    rw [cutRank_twoBlock_product hdisj hcover φ1 φ2 S]
    calc (cutMatrixOn R1 φ1 (S ∩ R1)).rank * (cutMatrixOn R2 φ2 (S ∩ R2)).rank
        ≤ 1 * 1 := Nat.mul_le_mul h1' h2'
      _ = 1 := by norm_num
  omega

/-- **P9.139, first step (a finite block family): one block already has rank at least
two.** Through the family form of the rank product, a cut rank of at least `2` forces
some block `A` of the family to have `cutRankOn A (φ A) (S ∩ A) ≥ 2`. -/
theorem exists_block_cutRankOn_two_le_of_familyProductState {n : ℕ}
    {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ) (S : Finset (Fin n))
    (h : 2 ≤ cutRank (familyProductState P φ) S) :
    ∃ A ∈ P, 2 ≤ cutRankOn A (φ A) (S ∩ A) := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hle : cutRank (familyProductState P φ) S ≤ 1 := by
    rw [cutRank_familyProductState_general P hdisj φ S]
    refine Finset.prod_le_one (fun A hA => ?_)
    have hA' : ¬ 2 ≤ cutRankOn A (φ A) (S ∩ A) := hcon A hA
    omega
  omega

end

end QuantumComplexityTheory.Shallow2DBoundary
