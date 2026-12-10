import QuantumComplexityTheory.Shallow2DBoundary.TileSplit

/-!

# P9.135, fourth step: the tile matrix and its one-edge Kronecker induction

Source: the research notes (inventory row `P9.135`, source
P34-4).  `TileSplit.lean` proved that deleting one edge `e` of the crossing layer
splits the matching kernel as the `CZ` kernel of that edge times the tile of the
remaining edges, and that under the matching hypothesis the remaining edges miss both
endpoints of `e`.  This file turns that product identity into a **matrix identity** and
runs the resulting **rank induction**.

* §1 the **full tile matrix** `tileMatrixFull S M hcross`, whose entries are
  `tileKernel S M hcross a b` on the *full* cut index sets `↥S → Bool` and
  `ComplIndex S → Bool` (no support restriction), together with the invariance of the
  kernel under changing the crossing proofs.
* §2 the **erased tile matrix** `tileMatrixErase`, indexed by the split index sets
  `↥(S.erase e.1) → Bool` and `↥(((complIdx S).erase e.2)) → Bool`, whose entries are
  the tile of `M.erase e` read at the two erased coordinates with the fixed bit `false`.
* §3 the **matrix identity**
  `tileMatrixFull S M hcross
     = (kron (tileMatrixErase S M hcross e he) czKernelMat).reindex
         (splitAt S ⟨e.1, _⟩).symm (splitAt (complIdx S) ⟨e.2, _⟩).symm`:
  the full tile is the Kronecker product of the two `Bool` coordinates of the edge
  `e` (the `2 × 2` Hadamard `czKernelMat`) with the tile of the remaining edges.
* §4 the **projection identity**: the tile of `M.erase e` on the full cut index sets is
  the erased tile read through the (surjective) first components of `splitAt`, i.e. it
  does not depend on the bits at the two endpoints of `e`.
* §5 the **rank induction**: for a matching `M`,
  `rank (tileMatrixFull S M hcross) = 2 ^ M.card`, by induction on `M` using §3,
  `rank_kron`, `rank_submatrix_of_surjective` and §4.
* §6 the **support-restricted exponent form**: for the supported tile matrix
  `TileKronecker.tileMatrix`, the rank is
  `2 ^ #{e ∈ M | #(P e.1) = 2 ∧ #(Q e.2) = 2}`, i.e. `2 ^ free` with the free count
  taken over the edge set.  This route composes the existing `rank_tileMatrix` with
  `czBlock_rank` and `prod_ite_two`; it does **not** rerun the Kronecker induction of §5
  on a restricted support.

## What is *not* proved here

* The rank induction of §5 is for the **full** cut index sets, i.e. every endpoint counts
  as free; the support-restricted exponent form §6 is proved by the already available
  product formula over `czBlock`s, not by restricting the index sets inside the §3
  identity.  A single induction that covers both the support restriction and the
  Kronecker split is not carried out here.
* §6 counts free edges by the support sizes `#(P q) = 2`, not by `SingleCrossing.freeCount`
  of a product state; identifying the two is not attempted (that is the job of the
  state-level `cutMatrix` reduction).
* No state-level statement (`cutMatrix_tile`, `rowAmp`, `colAmp`, `rank_diag_scale`) is
  combined with the split; this file only treats the tile kernel itself.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped Matrix

noncomputable section

variable {n : ℕ}

/-- The finset underlying the complement index type `ComplIndex S`, written as the filter
that `StripRank.mem_complFilter` mentions, so that the membership proofs of the column
endpoints match syntactically. -/
abbrev complIdx (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun q : Fin n => q ∉ S)

/-! ## 1. The full tile matrix

The tile kernel of `SingleCrossing.lean` is a function of a row assignment `↥S → Bool`
and a column assignment `ComplIndex S → Bool`.  We read it as a matrix on those full
index sets; no support restriction is imposed in this file. -/

/-- **The full tile matrix**: the matching kernel of the crossing layer, read as a
matrix on the full cut index sets. -/
def tileMatrixFull (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) :
    Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ :=
  fun a b => tileKernel S M hcross a b

@[simp]
lemma tileMatrixFull_apply (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    tileMatrixFull S M hcross a b = tileKernel S M hcross a b := rfl

/-- The `S`-endpoint of the `i`-th edge does not depend on the crossing proof. -/
lemma edgeRowFin_congr (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross hcross' : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (i : Fin M.card) :
    edgeRowFin S M hcross i = edgeRowFin S M hcross' i :=
  Subtype.ext rfl

/-- The `Sᶜ`-endpoint of the `i`-th edge does not depend on the crossing proof. -/
lemma edgeColFin_congr (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross hcross' : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (i : Fin M.card) :
    edgeColFin S M hcross i = edgeColFin S M hcross' i :=
  Subtype.ext rfl

/-- **The tile kernel does not depend on the crossing proof.** -/
lemma tileKernel_congr_cross (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross hcross' : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    tileKernel S M hcross a b = tileKernel S M hcross' a b := by
  unfold tileKernel
  exact Finset.prod_congr rfl fun i _ => by
    rw [edgeRowFin_congr S M hcross hcross' i, edgeColFin_congr S M hcross hcross' i]

/-- **The full tile matrix does not depend on the crossing proof.** -/
lemma tileMatrixFull_congr_cross (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross hcross' : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) :
    tileMatrixFull S M hcross = tileMatrixFull S M hcross' := by
  ext a b
  exact tileKernel_congr_cross S M hcross hcross' a b

/-- **The full tile matrix only depends on the edge set.** -/
lemma tileMatrixFull_eq_of_finset_eq (S : Finset (Fin n))
    {M₁ M₂ : Finset (Fin n × Fin n)} (h : M₁ = M₂)
    (hc₁ : ∀ e ∈ M₁, e.1 ∈ S ∧ e.2 ∉ S) (hc₂ : ∀ e ∈ M₂, e.1 ∈ S ∧ e.2 ∉ S) :
    tileMatrixFull S M₁ hc₁ = tileMatrixFull S M₂ hc₂ := by
  cases h
  exact tileMatrixFull_congr_cross S _ hc₁ hc₂

/-! ## 2. The erased tile matrix

Deleting one edge replaces the two cut index sets by the sets with the two endpoints
removed.  The remaining tile is evaluated with the removed bits fixed at `false`; §3–§4
show that this choice is harmless. -/

/-- **The erased tile matrix**: the tile of `M.erase e`, read on the split index sets
that forget the two endpoints of `e`. -/
def tileMatrixErase (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (e : Fin n × Fin n) (he : e ∈ M) :
    Matrix (↥(S.erase e.1) → Bool) (↥((complIdx S).erase e.2) → Bool) ℂ :=
  fun a b =>
    tileKernel S (M.erase e) (crossErase S M hcross e)
      ((splitAt S ⟨e.1, (hcross e he).1⟩).symm (a, false))
      ((splitAt (complIdx S) ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩).symm
        (b, false))

/-! ## 3. The one-edge matrix identity

Entrywise, the split identity of `TileSplit.tileKernel_eq_czKernel_mul_erase` says that
the full tile at the assignments `(a, x)` and `(b, y)` is `czKernel x y` times the erased
tile at `(a, b)`.  This is exactly a Kronecker product with the `2 × 2` Hadamard read
through `Matrix.reindex` and `splitAt`. -/

/-- **Entrywise splitting, split-input form.**  The full tile at the assignments produced
by `splitAt` from `(a, x)` and `(b, y)` is the `CZ` kernel of the bit pair times the
erased tile at `(a, b)`. -/
theorem tileKernel_split_aux (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (e : Fin n × Fin n) (he : e ∈ M)
    (a : ↥(S.erase e.1) → Bool) (b : ↥((complIdx S).erase e.2) → Bool)
    (x y : Bool) :
    tileKernel S M hcross
        ((splitAt S ⟨e.1, (hcross e he).1⟩).symm (a, x))
        ((splitAt (complIdx S) ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩).symm
          (b, y))
      = czKernel x y * tileMatrixErase S M hcross e he a b := by
  classical
  rw [tileKernel_eq_czKernel_mul_erase S M hcross e he]
  have hrow : ∀ i : Fin (M.erase e).card,
      ((splitAt S ⟨e.1, (hcross e he).1⟩).symm (a, x))
          (edgeRowFin S (M.erase e) (crossErase S M hcross e) i)
        = ((splitAt S ⟨e.1, (hcross e he).1⟩).symm (a, false))
          (edgeRowFin S (M.erase e) (crossErase S M hcross e) i) := by
    intro i
    have hne := edgeRowFin_erase_val_ne S M hcross hmatch e he i
    rw [splitAt_symm_apply_of_ne S ⟨e.1, (hcross e he).1⟩ _ hne,
      splitAt_symm_apply_of_ne S ⟨e.1, (hcross e he).1⟩ _ hne]
  have hcol : ∀ i : Fin (M.erase e).card,
      ((splitAt (complIdx S) ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩).symm
          (b, y))
          (edgeColFin S (M.erase e) (crossErase S M hcross e) i)
        = ((splitAt (complIdx S) ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩).symm
            (b, false))
          (edgeColFin S (M.erase e) (crossErase S M hcross e) i) := by
    intro i
    have hne := edgeColFin_erase_val_ne S M hcross hmatch e he i
    rw [splitAt_symm_apply_of_ne (complIdx S)
        ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩ _ hne,
      splitAt_symm_apply_of_ne (complIdx S)
        ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩ _ hne]
  rw [splitAt_symm_apply_self, splitAt_symm_apply_self]
  congr 1
  exact tileKernel_eq_of_eq_on_edges S (M.erase e) (crossErase S M hcross e) _ _ _ _
    hrow hcol

/-- **Entrywise splitting.**  The full tile at an assignment pair is the `CZ` kernel of
the two bits at the endpoints of `e` times the erased tile read at the components of
`splitAt` that forget those endpoints. -/
theorem tileKernel_split (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (e : Fin n × Fin n) (he : e ∈ M)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    tileKernel S M hcross a b =
      czKernel ((splitAt S ⟨e.1, (hcross e he).1⟩ a).2)
          ((splitAt (complIdx S) ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩ b).2) *
        tileMatrixErase S M hcross e he
          (splitAt S ⟨e.1, (hcross e he).1⟩ a).1
          (splitAt (complIdx S) ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩ b).1 := by
  have h := tileKernel_split_aux S M hcross hmatch e he
    ((splitAt S ⟨e.1, (hcross e he).1⟩ a).1)
    ((splitAt (complIdx S) ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩ b).1)
    ((splitAt S ⟨e.1, (hcross e he).1⟩ a).2)
    ((splitAt (complIdx S) ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩ b).2)
  simpa using h

/-- **The one-edge matrix identity.**  The full tile matrix of the crossing layer is the
Kronecker product of the `2 × 2` `CZ` kernel (the two `Bool` coordinates of the edge `e`)
with the erased tile matrix, read through the coordinate split `splitAt` at the two
endpoints of `e`. -/
theorem tileMatrixFull_eq_reindex_kron (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (e : Fin n × Fin n) (he : e ∈ M) :
    tileMatrixFull S M hcross =
      (kron (tileMatrixErase S M hcross e he) czKernelMat).reindex
        (splitAt S ⟨e.1, (hcross e he).1⟩).symm
        (splitAt (complIdx S) ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩).symm := by
  classical
  ext a b
  show tileKernel S M hcross a b =
    kron (tileMatrixErase S M hcross e he) czKernelMat
      ((splitAt S ⟨e.1, (hcross e he).1⟩ a).1,
        (splitAt S ⟨e.1, (hcross e he).1⟩ a).2)
      ((splitAt (complIdx S) ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩ b).1,
        (splitAt (complIdx S) ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩ b).2)
  rw [kron_apply, tileKernel_split S M hcross hmatch e he]
  exact mul_comm _ _

/-! ## 4. The erased tile does not read the two deleted coordinates

Projecting the split at the two endpoints of `e` recovers the tile of `M.erase e` on the
full cut index sets: the erased tile is constant in the bits at `e.1` and `e.2`. -/

/-- **Projection identity.**  The tile of `M.erase e` on the full cut index sets is the
erased tile read through the first components of `splitAt` at the two endpoints of
`e`. -/
theorem tileMatrixFull_erase_eq_submatrix (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (hmatch : Matching M) (e : Fin n × Fin n) (he : e ∈ M) :
    tileMatrixFull S (M.erase e) (crossErase S M hcross e) =
      (tileMatrixErase S M hcross e he).submatrix
        (fun a : ↥S → Bool => (splitAt S ⟨e.1, (hcross e he).1⟩ a).1)
        (fun b : ComplIndex S → Bool =>
          (splitAt (complIdx S) ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩ b).1) := by
  classical
  ext a b
  rw [tileMatrixFull_apply, Matrix.submatrix_apply]
  refine tileKernel_eq_of_eq_on_edges S (M.erase e) (crossErase S M hcross e) a _ b _ ?_ ?_
  · intro i
    exact (splitAt_symm_fst_apply S ⟨e.1, (hcross e he).1⟩ a false
      (edgeRowFin_erase_val_ne S M hcross hmatch e he i)).symm
  · intro i
    exact (splitAt_symm_fst_apply (complIdx S)
      ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩ b false
      (edgeColFin_erase_val_ne S M hcross hmatch e he i)).symm

/-! ## 5. The rank induction

`rank_kron` multiplies the rank by `2` at each edge, and §4 identifies the erased tile
with the tile of the remaining matching; induction on the edge set gives
`2 ^ M.card`. -/

/-- The first component of `splitAt` at a coordinate of `S` is surjective. -/
lemma splitAt_fst_surjective (S : Finset (Fin n)) (x : ↥S) :
    Function.Surjective (fun a : ↥S → Bool => (splitAt S x a).1) := by
  intro a'
  exact ⟨(splitAt S x).symm (a', false), by simp⟩

/-- **The tile matrix of the empty layer is the all-ones matrix**, of rank one. -/
lemma rank_tileMatrixFull_empty (S : Finset (Fin n))
    (hcross : ∀ e ∈ (∅ : Finset (Fin n × Fin n)), e.1 ∈ S ∧ e.2 ∉ S) :
    (tileMatrixFull S ∅ hcross).rank = 1 := by
  classical
  have hmat : tileMatrixFull S ∅ hcross =
      Matrix.vecMulVec (fun _ : (↥S → Bool) => (1 : ℂ))
        (fun _ : (ComplIndex S → Bool) => (1 : ℂ)) := by
    ext a b
    rw [tileMatrixFull_apply, Matrix.vecMulVec_apply, tileKernel_eq_prod, mul_one]
    exact Finset.prod_eq_one (fun i _ => Fin.elim0 i)
  rw [hmat, rank_vecMulVec_eq_one]
  · intro h
    exact one_ne_zero (congrFun h (fun _ => false))
  · intro h
    exact one_ne_zero (congrFun h (fun _ => false))

/-- **Rank of the full tile matrix.**  For a matching crossing layer, the rank of the
tile on the full cut index sets is `2 ^ M.card`. -/
theorem rank_tileMatrixFull (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M) :
    (tileMatrixFull S M hcross).rank = 2 ^ M.card := by
  classical
  revert hcross hmatch
  refine Finset.induction_on M ?_ ?_
  · intro hcross hmatch
    rw [rank_tileMatrixFull_empty, Finset.card_empty, pow_zero]
  · intro a M' ha ih hcross hmatch
    have hmatch' : Matching M' := fun e he f hf h =>
      hmatch e (Finset.mem_insert_of_mem he) f (Finset.mem_insert_of_mem hf) h
    have he : a ∈ insert a M' := Finset.mem_insert_self a M'
    -- the erased tile has the rank of the tile of `M'`
    have hsurjRow : Function.Surjective
        (fun x : ↥S → Bool => (splitAt S ⟨a.1, (hcross a he).1⟩ x).1) :=
      splitAt_fst_surjective S ⟨a.1, (hcross a he).1⟩
    have hsurjCol : Function.Surjective
        (fun x : ComplIndex S → Bool =>
          (splitAt (complIdx S) ⟨a.2, mem_complFilter.mpr (hcross a he).2⟩ x).1) :=
      splitAt_fst_surjective (complIdx S)
        ⟨a.2, mem_complFilter.mpr (hcross a he).2⟩
    have h1 : (tileMatrixErase S (insert a M') hcross a he).rank =
        (tileMatrixFull S ((insert a M').erase a)
          (crossErase S (insert a M') hcross a)).rank := by
      rw [tileMatrixFull_erase_eq_submatrix S (insert a M') hcross hmatch a he,
        rank_submatrix_of_surjective _ _ _ hsurjRow hsurjCol]
    have h2 : tileMatrixFull S ((insert a M').erase a)
          (crossErase S (insert a M') hcross a) =
        tileMatrixFull S M' (fun f hf => hcross f (Finset.mem_insert_of_mem hf)) :=
      tileMatrixFull_eq_of_finset_eq S (Finset.erase_insert ha) _ _
    rw [tileMatrixFull_eq_reindex_kron S (insert a M') hcross hmatch a he,
      Matrix.rank_reindex, rank_kron, czKernelMat_rank, h1, h2, ih _ hmatch',
      Finset.card_insert_of_notMem ha, pow_succ]

/-! ## 6. The support-restricted tile: the exponent form of the rank

The induction above is for the *full* cut index sets.  For the support-restricted tile
matrix `TileKronecker.tileMatrix` the product formula `rank_tileMatrix` is already
available; combining it with `czBlock_rank` and `SingleCrossing.prod_ite_two` turns the
product into a single power of two.  The exponent counts the edges whose two endpoints
both carry a two-dimensional support (the support-side analogue of
`SingleCrossing.freeCount`, which counts the same thing through the local supports of a
product state). -/

/-- **The support-restricted tile rank in exponent form.**  The rank is `2` to the number
of edges at whose two endpoints the support is the full `{false, true}`. -/
theorem rank_tileMatrix_eq_two_pow (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (Pu Pc : Fin n → Finset Bool) (hPu : ∀ q : Fin n, (Pu q).Nonempty)
    (hPc : ∀ q : Fin n, (Pc q).Nonempty) :
    (tileMatrix S M hcross Pu Pc).rank =
      2 ^ ((Finset.univ : Finset (Fin M.card)).filter
        (fun i => (Pu (edgeRowFin S M hcross i).1).card = 2 ∧
          (Pc (edgeColFin S M hcross i).1).card = 2)).card := by
  classical
  rw [rank_tileMatrix S M hcross hmatch Pu Pc hPu hPc]
  rw [← prod_ite_two (Finset.univ : Finset (Fin M.card))
    (fun i => (Pu (edgeRowFin S M hcross i).1).card = 2 ∧
      (Pc (edgeColFin S M hcross i).1).card = 2)]
  exact Finset.prod_congr rfl fun i _ => czBlock_rank _ _ (hPu _) (hPc _)

/-- **The exponent as an edge count.**  The `Fin M.card`-indexed filter of
`rank_tileMatrix_eq_two_pow` is the filter over the edge set `M` itself: the endpoints of
the edge `M.equivFin.symm i` are the `i`-th endpoints. -/
lemma filter_card_edge_eq (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (Pu Pc : Fin n → Finset Bool) :
    ((Finset.univ : Finset (Fin M.card)).filter
        (fun i => (Pu (edgeRowFin S M hcross i).1).card = 2 ∧
          (Pc (edgeColFin S M hcross i).1).card = 2)).card
      = (M.filter (fun e => (Pu e.1).card = 2 ∧ (Pc e.2).card = 2)).card := by
  classical
  have himg : ((Finset.univ : Finset (Fin M.card)).filter
        (fun i => (Pu (edgeRowFin S M hcross i).1).card = 2 ∧
          (Pc (edgeColFin S M hcross i).1).card = 2)).image
        (fun i => (M.equivFin.symm i : Fin n × Fin n))
      = M.filter (fun e => (Pu e.1).card = 2 ∧ (Pc e.2).card = 2) := by
    ext e
    constructor
    · intro he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      have hrow : (Pu (edgeRowFin S M hcross i).1) = Pu ((M.equivFin.symm i : Fin n × Fin n)).1 :=
        rfl
      have hcol : (Pc (edgeColFin S M hcross i).1) = Pc ((M.equivFin.symm i : Fin n × Fin n)).2 :=
        rfl
      refine Finset.mem_filter.mpr ⟨(M.equivFin.symm i).2, ?_⟩
      rw [← hrow, ← hcol]
      exact (Finset.mem_filter.mp hi).2
    · intro he
      obtain ⟨hM, hfree⟩ := Finset.mem_filter.mp he
      refine Finset.mem_image.mpr ⟨M.equivFin ⟨e, hM⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hrow : (Pu (edgeRowFin S M hcross (M.equivFin ⟨e, hM⟩)).1) = Pu e.1 := by
          show Pu (M.equivFin.symm (M.equivFin ⟨e, hM⟩)).1.1 = Pu e.1
          rw [M.equivFin.symm_apply_apply]
        have hcol : (Pc (edgeColFin S M hcross (M.equivFin ⟨e, hM⟩)).1) = Pc e.2 := by
          show Pc (M.equivFin.symm (M.equivFin ⟨e, hM⟩)).1.2 = Pc e.2
          rw [M.equivFin.symm_apply_apply]
        rw [hrow, hcol]
        exact hfree
      · exact congrArg Subtype.val (M.equivFin.symm_apply_apply ⟨e, hM⟩)
  rw [← himg]
  exact (Finset.card_image_of_injective _
    (fun i j h => M.equivFin.symm.injective (Subtype.ext h))).symm

/-- **The support-restricted tile rank as `2 ^ free`.**  Same statement as
`rank_tileMatrix_eq_two_pow`, with the exponent counted on the edge set `M`. -/
theorem rank_tileMatrix_eq_two_pow_free (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (hmatch : Matching M) (Pu Pc : Fin n → Finset Bool)
    (hPu : ∀ q : Fin n, (Pu q).Nonempty) (hPc : ∀ q : Fin n, (Pc q).Nonempty) :
    (tileMatrix S M hcross Pu Pc).rank =
      2 ^ (M.filter (fun e => (Pu e.1).card = 2 ∧ (Pc e.2).card = 2)).card := by
  rw [rank_tileMatrix_eq_two_pow S M hcross hmatch Pu Pc hPu hPc,
    filter_card_edge_eq S M hcross Pu Pc]

/-! ## 7. The concrete two-edge strip

A sanity instance on the four-qubit register: the cut `twoEdgeCut = {0, 2}` crossed by
the matching `twoEdgeMatching = {(0,1), (2,3)}` of `TileKronecker`.  Both of its edges
contribute a factor `2`, so the full tile has rank `4`. -/

/-- **The concrete two-edge strip on the full index sets has tile rank `4`.** -/
theorem rank_tileMatrixFull_twoEdge :
    (tileMatrixFull twoEdgeCut twoEdgeMatching twoEdgeMatching_cross).rank = 4 := by
  rw [rank_tileMatrixFull twoEdgeCut twoEdgeMatching twoEdgeMatching_cross
    twoEdgeMatching_matching]
  have hcard : twoEdgeMatching.card = 2 := by decide
  rw [hcard]
  norm_num

/-- **The same strip in the support-restricted exponent form**: with the full support on
both sides, the free count is the number of edges, `2`, and the rank is `4`. -/
theorem rank_tileMatrix_twoEdge_free :
    (tileMatrix twoEdgeCut twoEdgeMatching twoEdgeMatching_cross
      (fun _ => (Finset.univ : Finset Bool))
      (fun _ => (Finset.univ : Finset Bool))).rank = 4 := by
  rw [rank_tileMatrix_eq_two_pow_free twoEdgeCut twoEdgeMatching twoEdgeMatching_cross
    twoEdgeMatching_matching (fun _ => (Finset.univ : Finset Bool))
    (fun _ => (Finset.univ : Finset Bool))
    (fun _ => ⟨false, Finset.mem_univ _⟩) (fun _ => ⟨false, Finset.mem_univ _⟩)]
  have hfilter : (twoEdgeMatching.filter
      (fun e => ((Finset.univ : Finset Bool)).card = 2 ∧
        ((Finset.univ : Finset Bool)).card = 2)).card = 2 := by decide
  rw [hfilter]
  norm_num

end

end QuantumComplexityTheory.Shallow2DBoundary
