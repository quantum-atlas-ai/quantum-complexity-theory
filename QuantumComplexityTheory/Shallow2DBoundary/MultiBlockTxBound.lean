import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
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
import QuantumComplexityTheory.Shallow2DBoundary.TwoBlockTxBound
import QuantumComplexityTheory.Shallow2DBoundary.MultiBlockProduct
import QuantumComplexityTheory.Shallow2DBoundary.MultiBlockRankProduct

set_option autoImplicit false

/-!

# shallow-2d formalization: the multi-block tensor-witness bound (P9.139, last step)

placeholder
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped ComplexConjugate BigOperators

noncomputable section

/-! ### Splitting a product over `Fin m` at one index -/

/-- **Splitting a product over `Fin m` at a single index.** -/
theorem prod_univ_eq_mul_prod_subtype_ne {m : ℕ} {M : Type*} [CommMonoid M]
    (i : Fin m) (f : Fin m → M) :
    (∏ j : Fin m, f j) = f i * ∏ j : {j : Fin m // j ≠ i}, f j := by
  conv_lhs => rw [Fintype.prod_eq_mul_prod_compl i f]
  congr 1
  rw [Finset.prod_subtype (s := ({i}ᶜ : Finset (Fin m))) (p := fun j => j ≠ i)
    (fun j => by simp)]

/-! ### Assembling an assignment on a block from the assignments of the blocks -/

/-- **Assembling an assignment on `C` from one assignment per block**, over a `Finset`
of indices. The induction adds one block at a time; at the new block the value is read
from the prescribed assignment, and at the other blocks disjointness leaves the
previous assembly untouched. -/
theorem exists_assign_of_blocks_aux {n : ℕ} {ι : Type*} [DecidableEq ι]
    {C : Finset (Fin n)}
    (R : ι → Finset (Fin n)) (hR : ∀ i, R i ⊆ C)
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j)) :
    ∀ (s : Finset ι) (w : (i : ι) → (↥(R i) → Bool)),
      ∃ y : ↥C → Bool, ∀ i ∈ s, (fun q : ↥(R i) => y ⟨q.1, hR i q.2⟩) = w i := by
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
      intro w
      exact ⟨fun _ => false, by intro i hi; exact absurd hi (Finset.notMem_empty i)⟩
  | insert i₀ s hi₀ ih =>
      intro w
      obtain ⟨y, hy⟩ := ih w
      refine ⟨fun q => if h : (q : Fin n) ∈ R i₀ then w i₀ ⟨q.1, h⟩
        else y ⟨q.1, q.2⟩, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · funext q
        show (if h : (q.1 : Fin n) ∈ R i then w i ⟨q.1, h⟩ else y ⟨q.1, _⟩) = w i q
        rw [dite_eq_left q.2]
      · have hne : i ≠ i₀ := fun h => hi₀ (h ▸ his)
        funext q
        have hq₀ : (q.1 : Fin n) ∉ R i₀ :=
          Finset.disjoint_left.mp (hdisj i i₀ hne) q.2
        show (if h : (q.1 : Fin n) ∈ R i₀ then w i₀ ⟨q.1, h⟩ else y ⟨q.1, _⟩) = w i q
        rw [dite_eq_right hq₀]
        exact congrFun (hy i his) q

/-- **Assembling an assignment on `C` from one assignment per block.** If the blocks
`R i` are pairwise disjoint subsets of `C` covering `C`, then any choice of one
assignment per block is the tuple of restrictions of a single assignment on `C`. -/
theorem exists_assign_of_blocks {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset (Fin n)}
    (R : ι → Finset (Fin n)) (hR : ∀ i, R i ⊆ C)
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (_hcover : (Finset.univ : Finset ι).biUnion R = C)
    (w : (i : ι) → (↥(R i) → Bool)) :
    ∃ y : ↥C → Bool, ∀ i, (fun q : ↥(R i) => y ⟨q.1, hR i q.2⟩) = w i := by
  obtain ⟨y, hy⟩ := exists_assign_of_blocks_aux R hR hdisj Finset.univ w
  exact ⟨y, fun i => hy i (Finset.mem_univ i)⟩

/-- **Two assignments on `C` with the same block restrictions are equal**, provided the
blocks cover `C`. -/
theorem eq_of_blocks_restrict {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset (Fin n)}
    (R : ι → Finset (Fin n)) (hR : ∀ i, R i ⊆ C)
    (hcover : (Finset.univ : Finset ι).biUnion R = C)
    {y y' : ↥C → Bool}
    (h : ∀ i, (fun q : ↥(R i) => y ⟨q.1, hR i q.2⟩) =
      (fun q : ↥(R i) => y' ⟨q.1, hR i q.2⟩)) :
    y = y' := by
  funext q
  obtain ⟨i, -, hqi⟩ := Finset.mem_biUnion.mp (by rw [hcover]; exact q.2)
  have hq := congrFun (h i) (⟨q.1, hqi⟩ : ↥(R i))
  have e1 : y ⟨q.1, hR i hqi⟩ = y q := congrArg y (Subtype.ext rfl)
  have e2 : y' ⟨q.1, hR i hqi⟩ = y' q := congrArg y' (Subtype.ext rfl)
  rw [e1, e2] at hq
  exact hq

/-! ### The total mass of a multi-block product state -/

/-- **The mass of a multi-block block state is the product of the local masses.** For
pairwise disjoint blocks `R i` covering `C`, the sum of `‖∏ i, φ i (y|R i)‖²` over all
assignments `y` on `C` is the product of the local masses `∑ x, ‖φ i x‖²`. -/
theorem sum_normSq_indexedProductStateOn {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset (Fin n)}
    (R : ι → Finset (Fin n)) (hR : ∀ i, R i ⊆ C)
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hcover : (Finset.univ : Finset ι).biUnion R = C)
    (φ : (i : ι) → (↥(R i) → Bool) → ℂ) :
    (∑ y : ↥C → Bool, Complex.normSq (indexedProductStateOn C R hR φ y)) =
      ∏ i : ι, ∑ x : ↥(R i) → Bool, Complex.normSq (φ i x) := by
  classical
  have hpt : ∀ y : ↥C → Bool,
      Complex.normSq (indexedProductStateOn C R hR φ y) =
        ∏ i : ι,
          Complex.normSq (φ i (fun q : ↥(R i) => y ⟨q.1, hR i q.2⟩)) := by
    intro y
    rw [indexedProductStateOn_apply]
    exact map_prod Complex.normSq
      (fun i => φ i (fun q : ↥(R i) => y ⟨q.1, hR i q.2⟩)) Finset.univ
  rw [Finset.sum_congr rfl (fun y _ => hpt y)]
  have hmain :
      (∑ y : ↥C → Bool,
          ∏ i : ι, Complex.normSq (φ i (fun q : ↥(R i) => y ⟨q.1, hR i q.2⟩))) =
        ∑ w ∈ Fintype.piFinset
            (fun i : ι => (Finset.univ : Finset (↥(R i) → Bool))),
          ∏ i : ι, Complex.normSq (φ i (w i)) := by
    refine Finset.sum_bij (fun y _ => fun i => (fun q : ↥(R i) => y ⟨q.1, hR i q.2⟩))
      ?_ ?_ ?_ ?_
    · intro y _
      rw [Fintype.mem_piFinset]
      exact fun i => Finset.mem_univ _
    · intro y₁ _ y₂ _ hy
      exact eq_of_blocks_restrict R hR hcover (fun i => congrFun hy i)
    · intro w _
      obtain ⟨y, hy⟩ := exists_assign_of_blocks R hR hdisj hcover w
      exact ⟨y, Finset.mem_univ y, funext hy⟩
    · intro y _
      rfl
  rw [hmain]
  exact (Finset.prod_univ_sum
    (fun i : ι => (Finset.univ : Finset (↥(R i) → Bool)))
    (fun i x => Complex.normSq (φ i x))).symm

/-! ### The remaining blocks on the complement of `R i` -/

/-- **The blocks other than `R i` are contained in the complement of `R i`.** -/
theorem biUnion_complFinset_of_cover {n m : ℕ} {R : Fin m → Finset (Fin n)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hcover : (Finset.univ : Finset (Fin m)).biUnion R = Finset.univ) (i : Fin m) :
    (Finset.univ : Finset {j : Fin m // j ≠ i}).biUnion (fun j => R j) =
      complFinset (R i) := by
  classical
  ext q
  rw [Finset.mem_biUnion, mem_complFinset]
  constructor
  · rintro ⟨j, -, hqj⟩ hqi
    exact Finset.disjoint_left.mp (hdisj i j.1 (Ne.symm j.2)) hqi hqj
  · intro hqi
    have hq : q ∈ (Finset.univ : Finset (Fin m)).biUnion R := by
      rw [hcover]; exact Finset.mem_univ q
    obtain ⟨j, -, hqj⟩ := Finset.mem_biUnion.mp hq
    exact ⟨⟨j, fun hji => hqi (hji ▸ hqj)⟩, Finset.mem_univ _, hqj⟩

/-- **The product of all blocks except `i`**, read as a state on the complement of
`R i`. -/
def indexedRestFactor {n m : ℕ} {R : Fin m → Finset (Fin n)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (φ : (i : Fin m) → (↥(R i) → Bool) → ℂ) (i : Fin m) :
    (↥(complFinset (R i)) → Bool) → ℂ :=
  indexedProductStateOn (complFinset (R i)) (fun j : {j : Fin m // j ≠ i} => R j.1)
    (fun j => subset_complFinset_of_disjoint (hdisj i j.1 (Ne.symm j.2)))
    (fun j => φ j.1)

/-- **The mass of the remaining factor** is the product of the local masses of the
blocks other than `R i`: the special case of
`sum_normSq_indexedProductStateOn` for the complement of `R i`. -/
theorem sum_normSq_indexedRestFactor {n m : ℕ} {R : Fin m → Finset (Fin n)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hcover : (Finset.univ : Finset (Fin m)).biUnion R = Finset.univ)
    (φ : (i : Fin m) → (↥(R i) → Bool) → ℂ) (i : Fin m) :
    (∑ b : ↥(complFinset (R i)) → Bool,
        Complex.normSq (indexedRestFactor hdisj φ i b)) =
      ∏ j : {j : Fin m // j ≠ i}, ∑ x : ↥(R j.1) → Bool, Complex.normSq (φ j.1 x) :=
  sum_normSq_indexedProductStateOn (fun j : {j : Fin m // j ≠ i} => R j.1)
    (fun j => subset_complFinset_of_disjoint (hdisj i j.1 (Ne.symm j.2)))
    (fun j k hjk => hdisj j.1 k.1 (fun h => hjk (Subtype.ext h)))
    (biUnion_complFinset_of_cover hdisj hcover i)
    (fun j => φ j.1)

/-! ### The multi-block state as a two-block state -/

/-- **Merge lemma: the product over all `Fin m` blocks is the two-block state on `R i`
and its complement**, whose second factor is the product of the remaining blocks. -/
theorem indexedProductState_eq_twoStrip_complFinset {n m : ℕ} {R : Fin m → Finset (Fin n)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (φ : (i : Fin m) → (↥(R i) → Bool) → ℂ) (i : Fin m) :
    indexedProductState R φ =
      twoStripState (R i) (complFinset (R i)) (φ i) (indexedRestFactor hdisj φ i) := by
  funext x
  rw [indexedProductState_apply, twoStripState, indexedRestFactor,
    indexedProductStateOn_apply,
    prod_univ_eq_mul_prod_subtype_ne i (fun j => φ j (restrictBits (R j) x))]
  refine congrArg (fun z => φ i (restrictBits (R i) x) * z) ?_
  refine Finset.prod_congr rfl (fun j _ => ?_)
  exact congrArg (φ j.1) (funext fun q => rfl)

/-! ### The global reduced state of a multi-block state on one block -/

/-- **The reduced state on one block of a multi-block product state.** The global
reduced state of `indexedProductState R φ` on `R i` is the block state
`|φ i⟩⟨φ i|` scaled by the masses of all the *other* blocks. Normalising the other
blocks makes the scalar `1`. -/
theorem rho_block_eq_smul_rhoOn_indexedProductState {n m : ℕ} {R : Fin m → Finset (Fin n)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hcover : (Finset.univ : Finset (Fin m)).biUnion R = Finset.univ)
    (φ : (i : Fin m) → (↥(R i) → Bool) → ℂ) (i : Fin m) :
    rho (indexedProductState R φ) (R i) =
      (∏ j : {j : Fin m // j ≠ i},
          ∑ x : ↥(R j.1) → Bool, Complex.normSq (φ j.1 x)) •
        rhoOn (R i) (φ i) (R i) := by
  rw [indexedProductState_eq_twoStrip_complFinset hdisj φ i,
    rho_block_eq_smul_rhoOn (disjoint_complFinset (R i)) (union_complFinset_eq_univ (R i))
      (φ i) (indexedRestFactor hdisj φ i)]
  rw [sum_normSq_indexedRestFactor hdisj hcover φ i]

/-- **The normalised form of the block reduced state.** If the masses of the other
blocks multiply to `1`, the global reduced state on `R i` *is* the block state. -/
theorem rho_block_eq_rhoOn_indexedProductState_of_normalized {n m : ℕ}
    {R : Fin m → Finset (Fin n)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hcover : (Finset.univ : Finset (Fin m)).biUnion R = Finset.univ)
    (φ : (i : Fin m) → (↥(R i) → Bool) → ℂ) (i : Fin m)
    (hnorm : (∏ j : {j : Fin m // j ≠ i},
      ∑ x : ↥(R j.1) → Bool, Complex.normSq (φ j.1 x)) = 1) :
    rho (indexedProductState R φ) (R i) = rhoOn (R i) (φ i) (R i) := by
  rw [rho_block_eq_smul_rhoOn_indexedProductState hdisj hcover φ i, hnorm, one_smul]

/-! ### The two-block correlated pair with a nonvanishing second factor -/

/-- **A local cut of rank `≥ 2` gives a global correlated pair, provided the other
factor does not vanish.** This is
`TwoBlockTxBound.corr_global_of_block` with the normalisation hypothesis weakened to
nonvanishing of the mass of `φ2`, which is all the scalar-invariance argument needs. -/
theorem corr_global_of_block_of_ne {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hdisj : Disjoint R1 R2) (hcover : R1 ∪ R2 = Finset.univ)
    (φ1 : (↥R1 → Bool) → ℂ) (φ2 : (↥R2 → Bool) → ℂ)
    (hφ2 : (∑ b, Complex.normSq (φ2 b)) ≠ 0) (S : Finset (Fin n))
    (h : 2 ≤ (cutMatrixOn R1 φ1 (S ∩ R1)).rank) :
    CorrPair (twoStripState R1 R2 φ1 φ2) S (S ∩ R1) (R1 \ S) := by
  have hR2 : R2 = complFinset R1 := eq_complFinset_of_disjoint_cover hdisj hcover
  subst hR2
  refine ⟨Finset.inter_subset_left, sdiff_subset_complFinset, disjoint_inter_sdiff, ?_⟩
  rw [← productState_eq_twoStripState]
  rw [rhoUnionSplit_productState_eq_smul_rhoOnSplit]
  rw [corr_real_smul_iff _ hφ2]
  refine (corr_submatrix_pairMap_iff (u := fun x => sdiffEquivRelCompl R1 S x)
    (v := fun x => (sdiffEquivRelCompl R1 S).symm x) (by intro x; simp) _).mpr ?_
  exact (corr_rhoOnSplit_iff_two_le_rank R1 φ1 (S ∩ R1)
    Finset.inter_subset_right).mpr h

/-! ### The multi-block correlated pair -/

/-- **P9.139, third step for many blocks: a local cut of rank `≥ 2` gives a global
correlated pair.** If the block state `φ i` on `R i` has local cut rank at least two
and the masses of all the other blocks are nonzero, then `(S ∩ R i, R i \ S)` is a
correlated pair of the global state.

The nonvanishing hypothesis is necessary, not an artefact of the proof: if some other
factor vanishes then the global state is zero and every reduced state is a Kronecker
product. -/
theorem corrPair_of_block_rank_two {n m : ℕ} {R : Fin m → Finset (Fin n)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hcover : (Finset.univ : Finset (Fin m)).biUnion R = Finset.univ)
    (φ : (i : Fin m) → (↥(R i) → Bool) → ℂ) (S : Finset (Fin n)) (i : Fin m)
    (h : 2 ≤ (cutMatrixOn (R i) (φ i) (S ∩ R i)).rank)
    (hmass : (∏ j : {j : Fin m // j ≠ i},
      ∑ x : ↥(R j.1) → Bool, Complex.normSq (φ j.1 x)) ≠ 0) :
    CorrPair (indexedProductState R φ) S (S ∩ R i) (R i \ S) := by
  rw [indexedProductState_eq_twoStrip_complFinset hdisj φ i]
  refine corr_global_of_block_of_ne (disjoint_complFinset (R i))
    (union_complFinset_eq_univ (R i)) (φ i) (indexedRestFactor hdisj φ i) ?_ S h
  rw [sum_normSq_indexedRestFactor hdisj hcover φ i]
  exact hmass

/-- **A block cut of rank `≥ 2` implies every local mass is nonzero.** A local cut
matrix of rank at least one is nonzero, hence the local factor is nonzero, hence its
mass is positive. -/
theorem sum_normSq_ne_zero_of_block_rank_two {n m : ℕ} {R : Fin m → Finset (Fin n)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hcover : (Finset.univ : Finset (Fin m)).biUnion R = Finset.univ)
    (φ : (i : Fin m) → (↥(R i) → Bool) → ℂ) (S : Finset (Fin n))
    (h : 2 ≤ cutRank (indexedProductState R φ) S) (j : Fin m) :
    (∑ x : ↥(R j) → Bool, Complex.normSq (φ j x)) ≠ 0 := by
  have hprod : 2 ≤ ∏ k : Fin m, (cutMatrixOn (R k) (φ k) (S ∩ R k)).rank := by
    rw [← cutRank_indexedProductState hdisj hcover φ S]
    exact h
  have hrankj : 1 ≤ (cutMatrixOn (R j) (φ j) (S ∩ R j)).rank := by
    have h0 : (cutMatrixOn (R j) (φ j) (S ∩ R j)).rank ≠ 0 := by
      intro hz
      have hzero : (∏ k : Fin m, (cutMatrixOn (R k) (φ k) (S ∩ R k)).rank) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hz
      omega
    omega
  have hMne : cutMatrixOn (R j) (φ j) (S ∩ R j) ≠ 0 :=
    Matrix.one_le_rank_iff_ne_zero.mp hrankj
  have hφne : φ j ≠ 0 := by
    intro h0
    apply hMne
    ext a b
    simp [cutMatrixOn, h0]
  intro hsum
  apply hφne
  funext x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => Complex.normSq_nonneg (φ j y))).mp hsum x (Finset.mem_univ x)
  exact Complex.normSq_eq_zero.mp hx

/-! ### The multi-block tensor-witness bound -/

/-- **P9.139, last step: the tensor-witness bound for many blocks.** For a product
state `ψ = indexedProductState R φ` of pairwise disjoint blocks covering the register,
a cut rank of at least two bounds the tensor witness by the size of the largest block:
`t_×(S) ≤ max_j |R_j|`, written as `Finset.univ.sup (fun j => |R j|)`.

The proof finds a block `i` with local cut rank `≥ 2`
(`MultiBlockRankProduct.exists_block_rank_two_of_indexedProductState`), derives that
all the *other* local masses are nonzero (a product of ranks `≥ 2` has no zero factor),
turns the local cut into the correlated pair `(S ∩ R i, R i \ S)` of size `|R i|`
(`corrPair_of_block_rank_two`) and applies the defining property of `t_×`
(`TensorWitness.tx_le_of_corrPair`). -/
theorem tx_le_max_block_indexed {n m : ℕ} {R : Fin m → Finset (Fin n)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hcover : (Finset.univ : Finset (Fin m)).biUnion R = Finset.univ)
    (φ : (i : Fin m) → (↥(R i) → Bool) → ℂ) (S : Finset (Fin n))
    (h : 2 ≤ cutRank (indexedProductState R φ) S) :
    tx (indexedProductState R φ) S ≤
      ((Finset.univ.sup fun j : Fin m => (R j).card : ℕ) : WithTop ℕ) := by
  classical
  obtain ⟨i, hi⟩ := exists_block_rank_two_of_indexedProductState hdisj hcover φ S h
  have hmass : (∏ j : {j : Fin m // j ≠ i},
      ∑ x : ↥(R j.1) → Bool, Complex.normSq (φ j.1 x)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact sum_normSq_ne_zero_of_block_rank_two hdisj hcover φ S h j.1
  have hc := corrPair_of_block_rank_two hdisj hcover φ S i hi hmass
  calc tx (indexedProductState R φ) S
      ≤ (((S ∩ R i).card + (R i \ S).card : ℕ) : WithTop ℕ) := tx_le_of_corrPair hc
    _ = ((R i).card : WithTop ℕ) := by rw [card_inter_add_card_sdiff_left]
    _ ≤ ((Finset.univ.sup fun j : Fin m => (R j).card : ℕ) : WithTop ℕ) :=
        WithTop.coe_le_coe.mpr
          (Finset.le_sup (f := fun j : Fin m => (R j).card) (Finset.mem_univ i))

end

end QuantumComplexityTheory.Shallow2DBoundary
