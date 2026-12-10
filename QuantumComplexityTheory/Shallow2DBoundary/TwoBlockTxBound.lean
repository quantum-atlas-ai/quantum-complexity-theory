import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.FamilyProduct
import QuantumComplexityTheory.Shallow2DBoundary.Rank
import QuantumComplexityTheory.Shallow2DBoundary.StripRank
import QuantumComplexityTheory.Shallow2DBoundary.Density
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactor
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactorNormalized
import QuantumComplexityTheory.Shallow2DBoundary.RealignmentRank
import QuantumComplexityTheory.Shallow2DBoundary.TensorWitness
import QuantumComplexityTheory.Shallow2DBoundary.TwoBlockRankProduct
import QuantumComplexityTheory.Shallow2DBoundary.TwoBlockWitness
import QuantumComplexityTheory.Shallow2DBoundary.SingleGateWitness

set_option autoImplicit false

/-!

# shallow-2d formalization: the two-block tensor-witness bound (P9.139, third step)

`TwoBlockRankProduct.lean` (first step) proved the block cut-rank product and that a
global cut rank `≥ 2` forces one local block cut rank `≥ 2`. `TwoBlockWitness.lean`
(second step) proved the block criterion: a local cut rank `≥ 2` makes the block
reduced state `|φ_j⟩⟨φ_j|`, split along the local cut, **not** a single Kronecker
product. This file supplies the **third step**, which joins the two into the P9.139
upper bound on the tensor witness `t_×`:

> for a normalised two-block product state `ψ = twoStripState R1 R2 φ1 φ2` and any cut
> `S`, a cut rank `≥ 2` gives `t_×(S) ≤ max |R1| |R2|`.

## Contents

* `eq_complFinset_of_disjoint_cover`: two disjoint blocks covering the register are
  complementary, `R2 = complFinset R1`;
* `rho_block_eq_smul_rhoOn` (**task item 1**):
  `rho ψ R1 = (∑ b, ‖φ2 b‖²) • rhoOn R1 φ1 R1`, the global reduced state of the
  two-block product state on `R1` is the block state of `φ1` scaled by the mass of
  `φ2`; this is `ReducedStateFactorNormalized.rho_twoStripState_eq_smul_rhoOn` with the
  complement identified. The companion `rho_block_right_eq_smul_rhoOn` is the same
  statement for `R2` with the scalar `∑ a, ‖φ1 a‖²`;
* `rho_block_eq_rhoOn_of_normalized` / `rho_block_right_eq_rhoOn_of_normalized`: under
  normalisation of the *other* factor the scalar is `1`, so the two reduced states
  coincide (`task item 1`, normalised form);
* `rhoOn_apply_of_eq_top`: the partial trace of a block state over an empty complement
  is `σ a * conj (σ b)`, stated at an arbitrary cut that covers the block; this is
  `TwoBlockWitness.rhoOn_self_apply` made stable under reindexing the block;
* `sdiffEquivRelCompl` / `sdiffPairMap`: the reindexing `R1 \ S ≃ relCompl R1 (S ∩ R1)`
  and its extension to pairs of assignments; it aligns the global split
  `TensorWitness.unionRhoRowEquiv` (rows indexed by assignments on `A = S ∩ R1` and
  `B = R1 \ S`) with the block split `TwoBlockWitness.assignRelSplit` (rows indexed by
  `A` and by `relCompl R1 A`);
* `unionRhoRowEquiv_symm_joinAssign`: evaluating the global row reindexing agrees,
  everywhere, with joining the two halves by `joinAssign`;
* `rhoUnionSplit_productState_eq_smul_rhoOnSplit`: **the alignment identity**,
  `rhoUnionSplit ψ S (S ∩ R1) (R1 \ S) = (∑ b, ‖φ2 b‖²) • (rhoOnSplit R1 φ1 (S ∩ R1))`
  after the reindexing `sdiffPairMap`;
* `submatrix_pairMap_kron`, `corr_submatrix_pairMap_iff`: `Corr` is invariant under
  reindexing one factor of a pair of assignments;
* `corr_real_smul_iff`: `Corr` is invariant under a nonzero **real** scalar multiple;
* `corr_global_of_block` (**task item 2**):
  `2 ≤ (cutMatrixOn R1 φ1 (S ∩ R1)).rank → CorrPair ψ S (S ∩ R1) (R1 \ S)`, the
  global correlated pair obtained from a local block cut of rank `≥ 2`; the companion
  `corr_global_of_block_right` is the `R2` version;
* `tx_le_max_block_two` (**task item 3**):
  `2 ≤ cutRank ψ S → t_×(S) ≤ max |R1| |R2|`, by feeding the correlated pair of size
  `|S ∩ R_j| + |R_j \ S| = |R_j|` into `TensorWitness.tx_le_of_corrPair`.

## Proof strategy

The only genuinely new work is the alignment identity. The reduced state of `ψ` on
`A ∪ B = R1` is the block state `|φ1⟩⟨φ1|` scaled by the mass of `φ2`
(`ReducedStateFactorNormalized.rho_twoStripState_eq_smul_rhoOn`). Reindexing
`ρ_{A ∪ B}` by `unionRhoRowEquiv` and reindexing `|φ1⟩⟨φ1|` by `assignRelSplit` are
two presentations of the same split of `R1`; the entrywise comparison uses
`SingleGateWitness.unionRhoRowEquiv_symm_apply_left/_right` for the global side and
`FamilyProduct.joinAssign` for the block side. Once the identity is available,
non-productness transfers by `corr_real_smul_iff` and `corr_submatrix_pairMap_iff`,
and the block criterion `TwoBlockWitness.corr_rhoOnSplit_iff_two_le_rank` finishes.

## Not claimed

This is the P9.139 upper bound for **two** blocks only. The general finite-family
statement (`B` blocks, `t_×(S) ≤ max_j |R_j|`), the lower bounds, the circuit-level
statements, the causal cone and any inventory row are not treated here. In
particular the two-block rank-product step is consumed as the black box proved in
`TwoBlockRankProduct.lean`; nothing about the `B`-block product formula is re-proved.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped ComplexConjugate BigOperators

noncomputable section

/-! ### Two disjoint blocks covering the register are complementary -/

/-- **The second block is the complement of the first.** If `R1` and `R2` are disjoint
and cover the register, then `R2 = complFinset R1`. -/
theorem eq_complFinset_of_disjoint_cover {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hdisj : Disjoint R1 R2) (hcover : R1 ∪ R2 = Finset.univ) :
    R2 = complFinset R1 := by
  ext q
  rw [mem_complFinset]
  constructor
  · intro hq2 hq1
    exact Finset.disjoint_left.mp hdisj hq1 hq2
  · intro hq1
    have hq : q ∈ R1 ∪ R2 := by rw [hcover]; exact Finset.mem_univ q
    rcases Finset.mem_union.mp hq with h | h
    · exact absurd h hq1
    · exact h

/-! ### The global reduced state versus the block reduced state

Task item 1: the reduced state of a two-block product state on a block is the block
state of the corresponding factor, scaled by the squared norm (the total mass) of the
other factor. Normalising the other factor makes the scalar `1`. -/

/-- **The global reduced state on the first block is a scaled block state.** For a
two-block product state `ψ = twoStripState R1 R2 φ1 φ2` on disjoint blocks covering the
register, the reduced state on `R1` is the block state of `φ1` on `R1` scaled by the
mass of `φ2`:
`rho ψ R1 = (∑ b, ‖φ2 b‖²) • rhoOn R1 φ1 R1`. -/
theorem rho_block_eq_smul_rhoOn {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hdisj : Disjoint R1 R2) (hcover : R1 ∪ R2 = Finset.univ)
    (φ1 : (↥R1 → Bool) → ℂ) (φ2 : (↥R2 → Bool) → ℂ) :
    rho (twoStripState R1 R2 φ1 φ2) R1 =
      (∑ b, Complex.normSq (φ2 b)) • rhoOn R1 φ1 R1 := by
  have hR2 : R2 = complFinset R1 := eq_complFinset_of_disjoint_cover hdisj hcover
  subst hR2
  exact rho_twoStripState_eq_smul_rhoOn (T := R1) (Finset.Subset.refl R1) rfl φ1 φ2

/-- **The global reduced state on the second block is a scaled block state.** The
`R2` companion of `rho_block_eq_smul_rhoOn`, with the scalar `∑ a, ‖φ1 a‖²`. -/
theorem rho_block_right_eq_smul_rhoOn {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hdisj : Disjoint R1 R2) (hcover : R1 ∪ R2 = Finset.univ)
    (φ1 : (↥R1 → Bool) → ℂ) (φ2 : (↥R2 → Bool) → ℂ) :
    rho (twoStripState R1 R2 φ1 φ2) R2 =
      (∑ a, Complex.normSq (φ1 a)) • rhoOn R2 φ2 R2 := by
  rw [twoStripState_comm]
  exact rho_block_eq_smul_rhoOn hdisj.symm
    (by rw [Finset.union_comm]; exact hcover) φ2 φ1

/-- **The normalised scalar is `1` on the first block.** If the factor on `R2` is
normalised, the reduced state on `R1` *is* the block state of `φ1`, with no scalar. -/
theorem rho_block_eq_rhoOn_of_normalized {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hdisj : Disjoint R1 R2) (hcover : R1 ∪ R2 = Finset.univ)
    (φ1 : (↥R1 → Bool) → ℂ) (φ2 : (↥R2 → Bool) → ℂ)
    (hφ2 : ∑ b, Complex.normSq (φ2 b) = 1) :
    rho (twoStripState R1 R2 φ1 φ2) R1 = rhoOn R1 φ1 R1 := by
  rw [rho_block_eq_smul_rhoOn hdisj hcover φ1 φ2, hφ2, one_smul]

/-- **The normalised scalar is `1` on the second block.** -/
theorem rho_block_right_eq_rhoOn_of_normalized {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hdisj : Disjoint R1 R2) (hcover : R1 ∪ R2 = Finset.univ)
    (φ1 : (↥R1 → Bool) → ℂ) (φ2 : (↥R2 → Bool) → ℂ)
    (hφ1 : ∑ a, Complex.normSq (φ1 a) = 1) :
    rho (twoStripState R1 R2 φ1 φ2) R2 = rhoOn R2 φ2 R2 := by
  rw [rho_block_right_eq_smul_rhoOn hdisj hcover φ1 φ2, hφ1, one_smul]

/-! ### The two sides of the split of a block along the cut `S`

For the block `R1` and the cut `S`, the inside piece is `A = S ∩ R1` and the outside
piece is `B = R1 \ S`. The lemmas below collect the finset identities that the
alignment proof needs. -/

/-- `R1 \ S` lies outside the cut `S`. -/
theorem sdiff_subset_complFinset {n : ℕ} {R1 S : Finset (Fin n)} :
    R1 \ S ⊆ complFinset S := by
  intro q hq
  exact mem_complFinset.mpr (Finset.mem_sdiff.mp hq).2

/-- The inside and outside pieces of `R1` along `S` are disjoint. -/
theorem disjoint_inter_sdiff {n : ℕ} {R1 S : Finset (Fin n)} :
    Disjoint (S ∩ R1) (R1 \ S) := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  exact (Finset.mem_sdiff.mp hq').2 (Finset.mem_inter.mp hq).1

/-- The two pieces of `R1` along `S` cover `R1`. -/
theorem union_inter_sdiff {n : ℕ} (R1 S : Finset (Fin n)) :
    (S ∩ R1) ∪ (R1 \ S) = R1 := by
  ext q
  constructor
  · intro hq
    rcases Finset.mem_union.mp hq with h | h
    · exact (Finset.mem_inter.mp h).2
    · exact (Finset.mem_sdiff.mp h).1
  · intro hq
    by_cases hqS : q ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hqS, hq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hq, hqS⟩)

/-- The two pieces of `R1` along `S` have total size `|R1|`. -/
theorem card_inter_add_card_sdiff_left {n : ℕ} (R1 S : Finset (Fin n)) :
    (S ∩ R1).card + (R1 \ S).card = R1.card := by
  rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]

/-! ### The block state on a cut that covers the block -/

/-- **The partial trace over an empty complement.** If the cut `T` covers the block
`C`, the reduced state `rhoOn C σ T` is the rank-one matrix `|σ⟩⟨σ|`: summing over the
(empty) complement leaves a single term, evaluated at any assignment on the complement.
This is `TwoBlockWitness.rhoOn_self_apply` in a form stable under reindexing `T`. -/
theorem rhoOn_apply_of_eq_top {n : ℕ} {C T : Finset (Fin n)} (hTC : T = C)
    (σ : (↥C → Bool) → ℂ) (a b : ↥T → Bool) (c : ↥(relCompl C T) → Bool) :
    rhoOn C σ T a b = σ (joinAssign C T a c) * star (σ (joinAssign C T b c)) := by
  classical
  have hEmpty : IsEmpty ↥(relCompl C T) :=
    ⟨fun x => by
      have hx := mem_relCompl.mp x.2
      exact hx.2 (hTC.symm ▸ hx.1)⟩
  have hUnique : Unique (↥(relCompl C T) → Bool) := Pi.uniqueOfIsEmpty _
  rw [rhoOn_apply, Fintype.sum_subsingleton _ c]

/-! ### Aligning the global split with the block split -/

/-- The reindexing of the outside piece `R1 \ S` of a block onto the `relCompl` form
`relCompl R1 (S ∩ R1)` used by `cutMatrixOn` and `assignRelSplit`. -/
def sdiffEquivRelCompl {n : ℕ} (R1 S : Finset (Fin n)) :
    (↥(R1 \ S) → Bool) ≃ (↥(relCompl R1 (S ∩ R1)) → Bool) :=
  bitFunEquivOfEq (R1 \ S) (relCompl R1 (S ∩ R1)) (relCompl_inter_self R1 S).symm

/-- The reindexing of `(S ∩ R1, R1 \ S)`-pairs of assignments to the pair form used by
`rhoOnSplit R1 φ1 (S ∩ R1)`. -/
def sdiffPairMap {n : ℕ} (R1 S : Finset (Fin n)) :
    ((↥(S ∩ R1) → Bool) × (↥(R1 \ S) → Bool)) →
      ((↥(S ∩ R1) → Bool) × (↥(relCompl R1 (S ∩ R1)) → Bool)) :=
  fun p => (p.1, sdiffEquivRelCompl R1 S p.2)

/-- **Evaluating the global row reindexing.** The assignment on `A ∪ B` obtained by
`unionRhoRowEquiv` from a pair `(a, b)` is the join of `a` and `b` on the block. -/
theorem unionRhoRowEquiv_symm_joinAssign {n : ℕ} {R1 S : Finset (Fin n)}
    (p : (↥(S ∩ R1) → Bool) × (↥(R1 \ S) → Bool))
    (c : ↥(relCompl R1 ((S ∩ R1) ∪ (R1 \ S))) → Bool) :
    joinAssign R1 ((S ∩ R1) ∪ (R1 \ S))
        ((unionRhoRowEquiv Finset.inter_subset_left sdiff_subset_complFinset
          disjoint_inter_sdiff).symm p) c =
      joinAssign R1 (S ∩ R1) p.1 (sdiffEquivRelCompl R1 S p.2) := by
  classical
  obtain ⟨a, b⟩ := p
  funext q
  by_cases hqA : (q : Fin n) ∈ S ∩ R1
  · have hqT : (q : Fin n) ∈ (S ∩ R1) ∪ (R1 \ S) := Finset.mem_union_left _ hqA
    rw [joinAssign, dite_eq_left hqT, joinAssign, dite_eq_left hqA,
      unionRhoRowEquiv_symm_apply_left Finset.inter_subset_left sdiff_subset_complFinset
        disjoint_inter_sdiff (a, b) ⟨q.1, hqT⟩ hqA]
  · have hqB : (q : Fin n) ∈ R1 \ S := by
      refine Finset.mem_sdiff.mpr ⟨q.2, fun hqS => hqA (Finset.mem_inter.mpr ⟨hqS, q.2⟩)⟩
    have hqT : (q : Fin n) ∈ (S ∩ R1) ∪ (R1 \ S) := Finset.mem_union_right _ hqB
    rw [joinAssign, dite_eq_left hqT, joinAssign, dite_eq_right hqA,
      unionRhoRowEquiv_symm_apply_right Finset.inter_subset_left sdiff_subset_complFinset
        disjoint_inter_sdiff (a, b) ⟨q.1, hqT⟩ hqB,
      sdiffEquivRelCompl, bitFunEquivOfEq_apply]

/-- **The alignment identity.** The reduced state of the two-block product state `ψ` on
`A ∪ B = R1`, reindexed by the global split `unionRhoRowEquiv`, is the scaled block
state `rhoOnSplit R1 φ1 (S ∩ R1)` reindexed by `sdiffPairMap`:
`rhoUnionSplit ψ S (S ∩ R1) (R1 \ S) = (∑ b, ‖φ2 b‖²) • (rhoOnSplit …).submatrix`. -/
theorem rhoUnionSplit_productState_eq_smul_rhoOnSplit {n : ℕ} {R1 : Finset (Fin n)}
    (φ1 : (↥R1 → Bool) → ℂ) (φ2 : (↥(complFinset R1) → Bool) → ℂ)
    (S : Finset (Fin n)) :
    rhoUnionSplit (productState R1 φ1 φ2) S (S ∩ R1) (R1 \ S)
        Finset.inter_subset_left sdiff_subset_complFinset disjoint_inter_sdiff =
      (∑ b, Complex.normSq (φ2 b)) •
        (rhoOnSplit R1 φ1 (S ∩ R1) Finset.inter_subset_right).submatrix
          (sdiffPairMap R1 S) (sdiffPairMap R1 S) := by
  classical
  funext p q
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  unfold rhoUnionSplit sdiffPairMap
  rw [show productState R1 φ1 φ2 =
      twoStripState R1 (complFinset R1) φ1 φ2 from rfl]
  rw [rho_twoStripState_eq_smul_rhoOn (R2 := complFinset R1)
    (T := (S ∩ R1) ∪ (R1 \ S)) (by rw [union_inter_sdiff]) rfl]
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Complex.real_smul]
  rw [rhoOn_apply_of_eq_top (c := default) (union_inter_sdiff R1 S)]
  rw [rhoOnSplit_apply, unionRhoRowEquiv_symm_joinAssign,
    unionRhoRowEquiv_symm_joinAssign]
  simp only [cutMatrixOn]

/-! ### Reindexing the second factor of a correlated pair -/

/-- **Reindexing the second factor of a Kronecker product.** Reindexing the second
factor of the row index by a map `u : δ → β` turns `kron X Y` into `kron X (Y.submatrix
u u)`. -/
theorem submatrix_pairMap_kron {α β δ : Type*} (u : δ → β)
    (X : Matrix α α ℂ) (Y : Matrix β β ℂ) :
    (kron X Y).submatrix (fun p : α × δ => (p.1, u p.2))
        (fun p : α × δ => (p.1, u p.2)) = kron X (Y.submatrix u u) := by
  funext p q
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  simp [Matrix.submatrix_apply, kron_apply]

/-- **`Corr` is invariant under a bijective reindexing of the second factor.** If
`u : δ → β` and `v : β → δ` are mutually inverse, then
`M.submatrix (p ↦ (p.1, u p.2))` is not a single Kronecker product exactly when `M` is
not: the property only sees the product structure of the two index blocks. -/
theorem corr_submatrix_pairMap_iff {α β δ : Type*} (u : δ → β) (v : β → δ)
    (huv : ∀ x, u (v x) = x) (M : Matrix (α × β) (α × β) ℂ) :
    Corr (M.submatrix (fun p : α × δ => (p.1, u p.2))
        (fun p : α × δ => (p.1, u p.2))) ↔ Corr M := by
  constructor
  · rintro h ⟨X, Y, hXY⟩
    exact h ⟨X, Y.submatrix u u, by rw [hXY, submatrix_pairMap_kron]⟩
  · rintro h ⟨X, Y, hXY⟩
    have hrestore : M = (M.submatrix (fun p : α × δ => (p.1, u p.2))
        (fun p : α × δ => (p.1, u p.2))).submatrix
        (fun p : α × β => (p.1, v p.2)) (fun p : α × β => (p.1, v p.2)) := by
      funext p q
      obtain ⟨a, b⟩ := p
      obtain ⟨a', b'⟩ := q
      simp [Matrix.submatrix_apply, huv]
    exact h ⟨X, Y.submatrix v v, by rw [hrestore, hXY, submatrix_pairMap_kron]⟩

/-- **`Corr` is invariant under a nonzero real scalar multiple.** -/
theorem corr_real_smul_iff {α α' β β' : Type*} (c : ℝ) (hc : c ≠ 0)
    (M : Matrix (α × β) (α' × β') ℂ) : Corr (c • M) ↔ Corr M := by
  have hcoe : (c • M) = ((c : ℂ) • M) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  rw [hcoe, corr_smul_iff _ (Complex.ofReal_ne_zero.mpr hc)]

/-! ### The global correlated pair from a local block cut -/

/-- **Task item 2, first block: a local cut of rank `≥ 2` gives a global correlated
pair.** If the block state `φ1` on `R1` has cut rank at least two at `S ∩ R1`, and the
factor on `R2` is normalised, then `(A, B) = (S ∩ R1, R1 \ S)` is a correlated pair of
the global state `ψ`. -/
theorem corr_global_of_block {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hdisj : Disjoint R1 R2) (hcover : R1 ∪ R2 = Finset.univ)
    (φ1 : (↥R1 → Bool) → ℂ) (φ2 : (↥R2 → Bool) → ℂ)
    (hφ2 : ∑ b, Complex.normSq (φ2 b) = 1) (S : Finset (Fin n))
    (h : 2 ≤ (cutMatrixOn R1 φ1 (S ∩ R1)).rank) :
    CorrPair (twoStripState R1 R2 φ1 φ2) S (S ∩ R1) (R1 \ S) := by
  have hR2 : R2 = complFinset R1 := eq_complFinset_of_disjoint_cover hdisj hcover
  subst hR2
  refine ⟨Finset.inter_subset_left, sdiff_subset_complFinset, disjoint_inter_sdiff, ?_⟩
  rw [← productState_eq_twoStripState]
  rw [rhoUnionSplit_productState_eq_smul_rhoOnSplit]
  rw [corr_real_smul_iff _ (by rw [hφ2]; norm_num)]
  refine (corr_submatrix_pairMap_iff (u := fun x => sdiffEquivRelCompl R1 S x)
    (v := fun x => (sdiffEquivRelCompl R1 S).symm x) (by intro x; simp) _).mpr ?_
  exact (corr_rhoOnSplit_iff_two_le_rank R1 φ1 (S ∩ R1)
    Finset.inter_subset_right).mpr h

/-- **Task item 2, second block: a local cut of rank `≥ 2` gives a global correlated
pair.** The `R2` companion of `corr_global_of_block`; the normalisation hypothesis is
now on `φ1`. -/
theorem corr_global_of_block_right {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hdisj : Disjoint R1 R2) (hcover : R1 ∪ R2 = Finset.univ)
    (φ1 : (↥R1 → Bool) → ℂ) (φ2 : (↥R2 → Bool) → ℂ)
    (hφ1 : ∑ a, Complex.normSq (φ1 a) = 1) (S : Finset (Fin n))
    (h : 2 ≤ (cutMatrixOn R2 φ2 (S ∩ R2)).rank) :
    CorrPair (twoStripState R1 R2 φ1 φ2) S (S ∩ R2) (R2 \ S) := by
  rw [twoStripState_comm]
  exact corr_global_of_block hdisj.symm (by rw [Finset.union_comm]; exact hcover)
    φ2 φ1 hφ1 S h

/-! ### The two-block tensor-witness bound -/

/-- **Task item 3: P9.139 for two blocks.** For a normalised two-block product state
`ψ = twoStripState R1 R2 φ1 φ2` and any cut `S`, a cut rank of at least two bounds the
tensor witness by the size of the larger block:
`t_×(S) ≤ max |R1| |R2|`.

The proof splits the global cut rank (`TwoBlockRankProduct.exists_block_rank_two_of_two_le`),
turns the surviving local cut rank into a global correlated pair
(`corr_global_of_block` / `corr_global_of_block_right`) of size
`|S ∩ R_j| + |R_j \ S| = |R_j|`, and applies the defining property of `t_×`
(`TensorWitness.tx_le_of_corrPair`). -/
theorem tx_le_max_block_two {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hdisj : Disjoint R1 R2) (hcover : R1 ∪ R2 = Finset.univ)
    (φ1 : (↥R1 → Bool) → ℂ) (φ2 : (↥R2 → Bool) → ℂ)
    (hφ1 : ∑ a, Complex.normSq (φ1 a) = 1) (hφ2 : ∑ b, Complex.normSq (φ2 b) = 1)
    (S : Finset (Fin n)) (h : 2 ≤ cutRank (twoStripState R1 R2 φ1 φ2) S) :
    tx (twoStripState R1 R2 φ1 φ2) S ≤ ((max R1.card R2.card : ℕ) : WithTop ℕ) := by
  rcases exists_block_rank_two_of_two_le hdisj hcover φ1 φ2 S h with h1 | h2
  · have hc : CorrPair (twoStripState R1 R2 φ1 φ2) S (S ∩ R1) (R1 \ S) :=
      corr_global_of_block hdisj hcover φ1 φ2 hφ2 S h1
    calc tx (twoStripState R1 R2 φ1 φ2) S
        ≤ (((S ∩ R1).card + (R1 \ S).card : ℕ) : WithTop ℕ) := tx_le_of_corrPair hc
      _ = (R1.card : WithTop ℕ) := by rw [card_inter_add_card_sdiff_left]
      _ ≤ ((max R1.card R2.card : ℕ) : WithTop ℕ) :=
          WithTop.coe_le_coe.mpr (Nat.le_max_left R1.card R2.card)
  · have hc : CorrPair (twoStripState R1 R2 φ1 φ2) S (S ∩ R2) (R2 \ S) :=
      corr_global_of_block_right hdisj hcover φ1 φ2 hφ1 S h2
    calc tx (twoStripState R1 R2 φ1 φ2) S
        ≤ (((S ∩ R2).card + (R2 \ S).card : ℕ) : WithTop ℕ) := tx_le_of_corrPair hc
      _ = (R2.card : WithTop ℕ) := by rw [card_inter_add_card_sdiff_left]
      _ ≤ ((max R1.card R2.card : ℕ) : WithTop ℕ) :=
          WithTop.coe_le_coe.mpr (Nat.le_max_right R1.card R2.card)

end

end QuantumComplexityTheory.Shallow2DBoundary
