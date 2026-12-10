import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.HadamardMinorRank
import QuantumComplexityTheory.Shallow2DBoundary.RankMultiplicativity

/-!

# P9.135, second step: the tile kernel is a Kronecker product of edge kernels

Source: the research notes (inventory row `P9.135`, source
P34-4).  `SingleCrossing.lean` defines the matching kernel of a single crossing `CZ`
layer on the cut index sets,

`tileKernel S M hcross a b = ∏ i : Fin M.card, czKernel (a (edgeRowFin i)) (b (edgeColFin i))`,

and `StripRank`/`RankMultiplicativity` provide the rank multiplicativity of Kronecker
products.  This file proves the missing middle step: on a **product support**, the tile
is exactly the Kronecker product of the one-edge kernels, and the non-edge coordinates
do not contribute.

## Contents

* §1 restates the tile as an explicit product over edges and proves that it only reads
  the values at the edge endpoints (`tileKernel_eq_prod`, `tileKernel_eq_of_eq_on_edges`).
* §2 introduces the edge-restricted index types `EdgeRows`/`EdgeCols`, the restriction
  maps `edgeRowRestrict`/`edgeColRestrict`, and the supported tile matrix `tileMatrix`.
  Under the matching hypothesis the edge endpoints are injective
  (`edgeRowFin_injective`, `edgeColFin_injective`), and when every local support is
  nonempty the restrictions are surjective (`edgeRowRestrict_surjective`,
  `edgeColRestrict_surjective`).
* §3 is the decomposition itself: **`tileMatrix_eq_tensorSupp_submatrix`** — restricted
  to the product support, the tile matrix is the `SingleCrossing.tensorSupp` matrix of the
  one-edge blocks, i.e. the iterated Kronecker product of the edge kernels.
* §4 deduces **`rank_tileMatrix`**: the rank of the tile on the product support is the
  product of the ranks of the one-edge blocks (via
  `StripRank.rank_submatrix_of_surjective` and `SingleCrossing.rank_tensorSupp`).
* §5 spells out the two-edge case: with both endpoints of both edges free the tile is
  the `4 × 4` matrix `H2 ⊗ H2` (`tensorSupp_two_univ_eq_kron`,
  `tensorSupp_two_univ_eq_kron_submatrix`, `h2h2_eq_kron`), its rank is `4`
  (`rank_tensorSupp_two_univ`), and the concrete two-edge strip `S = {0, 2}`,
  `M = {(0,1), (2,3)}` has tile rank `4` (`rank_tileMatrix_twoEdge`).

## What is *not* proved here

* No `freeCount` and no main formula `rank B_S = 2 ^ free(M)`; the exponent form is left
  to `czBlock_rank` composed with `rank_tileMatrix` and is not assembled here.
* No state-level statement: the cut matrix of a product state and the removal of nonzero
  row/column scalings (`SingleCrossing.cutMatrix_tile`,
  `SingleCrossing.rank_diag_scale`) are not combined with §4 here.
* No general-matching numeric instance; §5 is the two-edge case only.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped Matrix

noncomputable section

variable {n : ℕ}

/-! ## 1. The tile as an explicit product over the edges

The definition of `tileKernel` is already a product over `Fin M.card`; the two lemmas
below record the definitional reading and the fact that no qubit outside the edge
endpoints is ever read. -/

/-- **The tile is the product of the one-edge kernels.**  Definitional restatement of
`tileKernel`, kept as a named rewriting rule. -/
lemma tileKernel_eq_prod (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    tileKernel S M hcross a b =
      ∏ i : Fin M.card,
        czKernel (a (edgeRowFin S M hcross i)) (b (edgeColFin S M hcross i)) :=
  rfl

/-- **Only the edge endpoints matter.**  Two cut assignments that agree on every edge
endpoint give the same tile value; the values at all other qubits (the "rest" of `S` and
of `Sᶜ`) do not appear. -/
lemma tileKernel_eq_of_eq_on_edges (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (a a' : ↥S → Bool) (b b' : ComplIndex S → Bool)
    (ha : ∀ i, a (edgeRowFin S M hcross i) = a' (edgeRowFin S M hcross i))
    (hb : ∀ i, b (edgeColFin S M hcross i) = b' (edgeColFin S M hcross i)) :
    tileKernel S M hcross a b = tileKernel S M hcross a' b' := by
  rw [tileKernel_eq_prod, tileKernel_eq_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [ha i, hb i]

/-! ## 2. The edge-restricted index types

The product support assigns one value at each edge endpoint.  `EdgeRows`/`EdgeCols` are
the index types of those assignments; the restriction maps forget the values at all
non-endpoint qubits, and `tileMatrix` is the tile seen as a matrix on a product support. -/

/-- **Edge-restricted rows**: a supported value at the `S`-endpoint of each edge. -/
abbrev EdgeRows (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (Pu : Fin n → Finset Bool) : Type :=
  (i : Fin M.card) → ↥(Pu (edgeRowFin S M hcross i).1)

/-- **Edge-restricted columns**: a supported value at the `Sᶜ`-endpoint of each edge. -/
abbrev EdgeCols (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (Pu : Fin n → Finset Bool) : Type :=
  (i : Fin M.card) → ↥(Pu (edgeColFin S M hcross i).1)

/-- The restriction of a supported row assignment to the edge rows. -/
def edgeRowRestrict (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (Pu : Fin n → Finset Bool) :
    CutRows S Pu → EdgeRows S M hcross Pu :=
  fun a i => ⟨a.1 (edgeRowFin S M hcross i), a.2 (edgeRowFin S M hcross i)⟩

/-- The restriction of a supported column assignment to the edge columns. -/
def edgeColRestrict (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (Pu : Fin n → Finset Bool) :
    CutCols S Pu → EdgeCols S M hcross Pu :=
  fun b i => ⟨b.1 (edgeColFin S M hcross i), b.2 (edgeColFin S M hcross i)⟩

@[simp]
lemma edgeRowRestrict_apply (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (Pu : Fin n → Finset Bool)
    (a : CutRows S Pu) (i : Fin M.card) :
    (edgeRowRestrict S M hcross Pu a i : Bool) = a.1 (edgeRowFin S M hcross i) := rfl

@[simp]
lemma edgeColRestrict_apply (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (Pu : Fin n → Finset Bool)
    (b : CutCols S Pu) (i : Fin M.card) :
    (edgeColRestrict S M hcross Pu b i : Bool) = b.1 (edgeColFin S M hcross i) := rfl

/-- **The supported tile matrix**: the matching kernel of the crossing layer, read on
the supported assignments of both sides of the cut. -/
def tileMatrix (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (Pu Pc : Fin n → Finset Bool) :
    Matrix (CutRows S Pu) (CutCols S Pc) ℂ :=
  fun a b => tileKernel S M hcross a.1 b.1

@[simp]
lemma tileMatrix_apply (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (Pu Pc : Fin n → Finset Bool)
    (a : CutRows S Pu) (b : CutCols S Pc) :
    tileMatrix S M hcross Pu Pc a b = tileKernel S M hcross a.1 b.1 := rfl

/-- **The edge rows are injective** under the matching hypothesis: the `i`-th row
endpoint determines the edge, and `M.equivFin` is a bijection. -/
lemma edgeRowFin_injective (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M) :
    Function.Injective (edgeRowFin S M hcross) := by
  intro i j h
  have h' : M.equivFin.symm i = M.equivFin.symm j :=
    edgeRow_injective S M hcross hmatch h
  exact M.equivFin.symm.injective h'

/-- **The edge columns are injective** under the matching hypothesis. -/
lemma edgeColFin_injective (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M) :
    Function.Injective (edgeColFin S M hcross) := by
  intro i j h
  have h' : M.equivFin.symm i = M.equivFin.symm j :=
    edgeCol_injective S M hcross hmatch h
  exact M.equivFin.symm.injective h'

/-- **Restriction is surjective on rows** when every local support is nonempty: the
values prescribed at the (injectively indexed) edge endpoints extend to a supported
assignment on all of `S`. -/
lemma edgeRowRestrict_surjective (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (Pu : Fin n → Finset Bool)
    (hP : Function.Injective (edgeRowFin S M hcross))
    (hPu : ∀ q : Fin n, (Pu q).Nonempty) :
    Function.Surjective (edgeRowRestrict S M hcross Pu) := by
  intro α
  obtain ⟨f, hf, hfα⟩ := exists_assign_of_injective S (edgeRowFin S M hcross) hP Pu
    (fun q => hPu q) (fun i => (α i : Bool)) (fun i => (α i).2)
  exact ⟨⟨f, hf⟩, funext fun i => Subtype.ext (hfα i)⟩

/-- **Restriction is surjective on columns** when every local support is nonempty.  The
column endpoints live in the complement index type, which is precisely the subtype of
`Finset.univ.filter (· ∉ S)`; `exists_assign_of_injective` is applied with that finset. -/
lemma edgeColRestrict_surjective (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (Pu : Fin n → Finset Bool)
    (hP : Function.Injective (edgeColFin S M hcross))
    (hPu : ∀ q : Fin n, (Pu q).Nonempty) :
    Function.Surjective (edgeColRestrict S M hcross Pu) := by
  classical
  intro α
  obtain ⟨f, hf, hfα⟩ := exists_assign_of_injective
    (Finset.univ.filter (fun q : Fin n => q ∉ S)) (edgeColFin S M hcross) hP Pu
    (fun q => hPu q) (fun i => (α i : Bool)) (fun i => (α i).2)
  exact ⟨⟨f, hf⟩, funext fun i => Subtype.ext (hfα i)⟩

/-! ## 3. The decomposition

The tile restricted to the product support is, entrywise, the product of the one-edge
kernels `czKernel`; this is exactly `SingleCrossing.tensorSupp` of the edge blocks, seen
through the restriction maps. -/

/-- **Kronecker decomposition of the tile on a product support.**  The supported tile
matrix equals the `tensorSupp` matrix of the one-edge blocks, precomposed with the
(edge-restricting) reindexing maps. -/
theorem tileMatrix_eq_tensorSupp_submatrix (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (Pu Pc : Fin n → Finset Bool) :
    tileMatrix S M hcross Pu Pc =
      (tensorSupp (fun i : Fin M.card => Pu (edgeRowFin S M hcross i).1)
        (fun i : Fin M.card => Pc (edgeColFin S M hcross i).1)).submatrix
        (edgeRowRestrict S M hcross Pu) (edgeColRestrict S M hcross Pc) := by
  ext a b
  simp only [tileMatrix, Matrix.submatrix_apply]
  rw [tileKernel_eq_prod]
  rfl

/-! ## 4. The rank of the supported tile

Repeated rows and columns do not change a rank (`StripRank.rank_submatrix_of_surjective`),
and the tensor product of the edge blocks has the product of their ranks
(`SingleCrossing.rank_tensorSupp`). -/

/-- **Rank of the tile on a product support.**  It is the product of the ranks of the
one-edge blocks `czBlock` at the edge endpoints. -/
theorem rank_tileMatrix (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (Pu Pc : Fin n → Finset Bool) (hPu : ∀ q : Fin n, (Pu q).Nonempty)
    (hPc : ∀ q : Fin n, (Pc q).Nonempty) :
    (tileMatrix S M hcross Pu Pc).rank =
      ∏ i : Fin M.card,
        (czBlock (Pu (edgeRowFin S M hcross i).1)
          (Pc (edgeColFin S M hcross i).1)).rank := by
  classical
  rw [tileMatrix_eq_tensorSupp_submatrix S M hcross Pu Pc]
  have h := rank_submatrix_of_surjective
    (tensorSupp (fun i : Fin M.card => Pu (edgeRowFin S M hcross i).1)
      (fun i : Fin M.card => Pc (edgeColFin S M hcross i).1))
    (edgeRowRestrict S M hcross Pu) (edgeColRestrict S M hcross Pc)
    (edgeRowRestrict_surjective S M hcross Pu (edgeRowFin_injective S M hcross hmatch) hPu)
    (edgeColRestrict_surjective S M hcross Pc (edgeColFin_injective S M hcross hmatch) hPc)
  rw [h]
  exact rank_tensorSupp _ _

/-! ## 5. The two-edge case: `H2 ⊗ H2`

With two edges and both endpoints free the product support is `{0,1}²` on each side, and
the tile is the `4 × 4` Kronecker product of two copies of the single-edge Hadamard
`!![1, 1; 1, -1]`.  This section records the entry formula, the explicit `4 × 4` matrix,
and a concrete two-edge strip. -/

/-- **Two-edge tile, entry formula.**  On the full product support the tile is the
Kronecker product `czKernelMat ⊗ czKernelMat = H2 ⊗ H2`, read through the canonical
identification `↥univ ≃ Bool` (whose value is the underlying bit). -/
lemma tensorSupp_two_univ_eq_kron
    (a b : (i : Fin 2) → ↥(Finset.univ : Finset Bool)) :
    tensorSupp (fun _ : Fin 2 => (Finset.univ : Finset Bool))
        (fun _ : Fin 2 => (Finset.univ : Finset Bool)) a b =
      kron czKernelMat czKernelMat ((a 0).1, (a 1).1) ((b 0).1, (b 1).1) := by
  simp [tensorSupp, kron_apply, czKernelMat, Fin.prod_univ_two]

/-- **Two-edge tile, matrix form.**  As a matrix, the two-edge tile is the Kronecker
product `H2 ⊗ H2` up to the reindexing by the two endpoint reads. -/
theorem tensorSupp_two_univ_eq_kron_submatrix :
    tensorSupp (fun _ : Fin 2 => (Finset.univ : Finset Bool))
        (fun _ : Fin 2 => (Finset.univ : Finset Bool)) =
      (kron czKernelMat czKernelMat).submatrix
        (fun a : (i : Fin 2) → ↥(Finset.univ : Finset Bool) => ((a 0).1, (a 1).1))
        (fun b : (i : Fin 2) → ↥(Finset.univ : Finset Bool) => ((b 0).1, (b 1).1)) := by
  ext a b
  exact tensorSupp_two_univ_eq_kron a b

/-- The bit pair `(b₁, b₂)` read as the index `2 b₁ + b₂` of a `4 × 4` matrix. -/
def boolPairToFin : Bool × Bool → Fin 4
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 3

/-- **`H2 ⊗ H2` written out**: the `4 × 4` matrix with index `2 b₁ + b₂`. -/
def h2h2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

/-- The Kronecker square of the single-edge Hadamard is the explicit `4 × 4` matrix. -/
theorem kron_eq_h2h2_submatrix :
    kron czKernelMat czKernelMat = h2h2.submatrix boolPairToFin boolPairToFin := by
  ext p q
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;>
    simp [h2h2, boolPairToFin, kron_apply, czKernelMat, czKernel]

/-- **The two-edge tile is the explicit `H2 ⊗ H2`.** -/
theorem tensorSupp_two_univ_eq_h2h2_submatrix :
    tensorSupp (fun _ : Fin 2 => (Finset.univ : Finset Bool))
        (fun _ : Fin 2 => (Finset.univ : Finset Bool)) =
      h2h2.submatrix
        (fun a : (i : Fin 2) → ↥(Finset.univ : Finset Bool) =>
          boolPairToFin ((a 0).1, (a 1).1))
        (fun b : (i : Fin 2) → ↥(Finset.univ : Finset Bool) =>
          boolPairToFin ((b 0).1, (b 1).1)) := by
  rw [tensorSupp_two_univ_eq_kron_submatrix, kron_eq_h2h2_submatrix,
    Matrix.submatrix_submatrix]
  rfl

/-- **The two-edge tile has rank `4`.** -/
theorem rank_tensorSupp_two_univ :
    (tensorSupp (fun _ : Fin 2 => (Finset.univ : Finset Bool))
      (fun _ : Fin 2 => (Finset.univ : Finset Bool))).rank = 4 := by
  rw [rank_tensorSupp (fun _ : Fin 2 => (Finset.univ : Finset Bool))
    (fun _ : Fin 2 => (Finset.univ : Finset Bool))]
  have h2 : (czBlock (Finset.univ : Finset Bool) (Finset.univ : Finset Bool)).rank = 2 := by
    rw [czBlock_rank _ _ ⟨false, Finset.mem_univ _⟩ ⟨false, Finset.mem_univ _⟩]
    simp
  calc (∏ i : Fin 2, (czBlock (Finset.univ : Finset Bool) (Finset.univ : Finset Bool)).rank)
      = ∏ _i : Fin 2, (2 : ℕ) := Finset.prod_congr rfl (fun i _ => h2)
    _ = 4 := by simp

/-! ### The concrete two-edge strip

`S = {0, 2}` on a `4`-qubit register, crossed by the matching `M = {(0,1), (2,3)}`; the
four endpoints `0, 1, 2, 3` are pairwise distinct. -/

/-- The concrete two-edge cut. -/
def twoEdgeCut : Finset (Fin 4) := {0, 2}

/-- The concrete two-edge matching `{(0,1), (2,3)}`. -/
def twoEdgeMatching : Finset (Fin 4 × Fin 4) := {(0, 1), (2, 3)}

/-- Both edges of `twoEdgeMatching` cross `twoEdgeCut | twoEdgeCutᶜ`. -/
lemma twoEdgeMatching_cross :
    ∀ e ∈ twoEdgeMatching, e.1 ∈ twoEdgeCut ∧ e.2 ∉ twoEdgeCut := by
  intro e he
  simp only [twoEdgeMatching, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> decide

/-- `twoEdgeMatching` is a matching: the four endpoints are pairwise distinct. -/
lemma twoEdgeMatching_matching : Matching twoEdgeMatching := by
  intro e he f hf h
  simp only [twoEdgeMatching, Finset.mem_insert, Finset.mem_singleton] at he hf
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> simp_all

/-- **The concrete two-edge strip has tile rank `4`**: on the full product support the
tile is `H2 ⊗ H2`. -/
theorem rank_tileMatrix_twoEdge :
    (tileMatrix twoEdgeCut twoEdgeMatching twoEdgeMatching_cross
      (fun _ => (Finset.univ : Finset Bool))
      (fun _ => (Finset.univ : Finset Bool))).rank = 4 := by
  rw [rank_tileMatrix twoEdgeCut twoEdgeMatching twoEdgeMatching_cross
    twoEdgeMatching_matching (fun _ => (Finset.univ : Finset Bool))
    (fun _ => (Finset.univ : Finset Bool))
    (fun _ => ⟨false, Finset.mem_univ _⟩) (fun _ => ⟨false, Finset.mem_univ _⟩)]
  have hcard : twoEdgeMatching.card = 2 := by decide
  rw [hcard]
  have h2 : (czBlock (Finset.univ : Finset Bool) (Finset.univ : Finset Bool)).rank = 2 := by
    rw [czBlock_rank _ _ ⟨false, Finset.mem_univ _⟩ ⟨false, Finset.mem_univ _⟩]
    simp
  calc (∏ i : Fin 2, (czBlock ((fun _ => (Finset.univ : Finset Bool))
        (edgeRowFin twoEdgeCut twoEdgeMatching twoEdgeMatching_cross i).1)
        ((fun _ => (Finset.univ : Finset Bool))
        (edgeColFin twoEdgeCut twoEdgeMatching twoEdgeMatching_cross i).1)).rank)
      = ∏ _i : Fin 2, (2 : ℕ) := Finset.prod_congr rfl (fun i _ => h2)
    _ = 4 := by simp

/-- **Two blocks split off as a Kronecker product.**  For an arbitrary two-edge family,
`tensorSupp` is the Kronecker product of the two `czBlock`s, read through the pair of
edge coordinates. -/
theorem tensorSupp_two_eq_kron_submatrix {L R : Fin 2 → Finset Bool} :
    tensorSupp L R =
      (kron (czBlock (L 0) (R 0)) (czBlock (L 1) (R 1))).submatrix
        (fun a : (i : Fin 2) → ↥(L i) => (a 0, a 1))
        (fun b : (i : Fin 2) → ↥(R i) => (b 0, b 1)) := by
  ext a b
  simp [tensorSupp, kron_apply, czBlock, Fin.prod_univ_two]
