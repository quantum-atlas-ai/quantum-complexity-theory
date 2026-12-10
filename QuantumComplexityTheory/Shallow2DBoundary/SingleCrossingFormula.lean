import QuantumComplexityTheory.Shallow2DBoundary.TileKroneckerInduction

/-!

# P9.135, fifth step: assembly of the main rank formula

Source: the research notes (inventory row `P9.135`, source
P34-4).  `SingleCrossing.lean` proved that the cut matrix of the crossing `CZ` layer on a
product input is the row amplitude times the matching kernel times the column amplitude
(`cutMatrix_tile`), `TileKronecker.lean` read the kernel on the product support as a
matrix (`tileMatrix`), and `TileKroneckerInduction.lean` computed its rank in exponent
form (`rank_tileMatrix_eq_two_pow_free`).  This file **assembles the three** into the
main formula of P9.135,

`rank B_S = 2 ^ free(M)`,  `free(M) = #{e = (u,v) ∈ M : |P_u| = |P_v| = 2}`,

for a crossing `CZ` layer on a matching and an arbitrary product input.

## Contents

* §1 the local support `Pu u q = localSupp (u q) = {b | u q b ≠ 0}` and the free count
  `freeCountPu u M = #{e ∈ M : #(Pu e.1) = 2 ∧ #(Pu e.2) = 2}`, with
  `freeCountPu_eq_freeCount : freeCountPu u M = freeCount u M` (they are the same
  definition).
* §2 the **supported index maps**: a row (column) with nonzero `rowAmp` (`colAmp`)
  restricts to a supported assignment `CutRows S (Pu u)` (`CutCols S (Pu u)`); both maps
  are surjective (`suppRowOfNeZero_surjective`, `suppColOfNeZero_surjective`).
* §3 **deleting the zero rows and columns** (`rank_cutMatrix_eq_rank_scaledTile`): by
  `cutMatrix_tile`, the cut matrix vanishes off the supported rows and columns, so
  `rank_submatrix_of_support` reduces it to the supported block, which is the
  `tileMatrix` block times the nonzero scalings `rowAmp`, `colAmp`.
* §4 **removing the nonzero scalings** (`rank_scaledTile_eq_rank_tileMatrix`):
  `rank_diag_scale` strips `rowAmp`/`colAmp`, and `rank_submatrix_of_surjective` removes
  the supported index maps, leaving `rank (tileMatrix S M hcross Pu Pu)`.
* §5 the **main formula** `rank_cutMatrix_applyCZLayer_localProduct`, its `freeCount`
  restatement `rank_cutMatrix_applyCZLayer_localProduct_freeCount`, the `cutRank` form,
  the **rank-one criterion** `rank_cutMatrix_eq_one_iff`, and the full-support corollary
  `rank_cutMatrix_applyCZLayer_localProduct_of_fullSupport` (`rank = 2 ^ M.card`),
  together with the concrete two-edge instance `rank_cutMatrix_twoEdge_allPlus`
  (rank `4`).

## What is *not* proved here

* The state entering the crossing layer is assumed to be the product input
  `⊗_q u q`.  The reduction from the source's "all `1q` layers below are `Z`-diagonal"
  and "no other `CZ` layer crosses" is not formalized here.
* Rank invariance under the layers *above* the crossing layer (local invertible `1q`
  layers and non-crossing `CZ` layers) is not formalized here.
* The support hypothesis `∀ q, (Pu u q).Nonempty` is kept as an explicit hypothesis; it
  holds for the source's `L_0 |0^n⟩` when `L_0` is invertible, but that instance is not
  constructed here.
* Nothing here asserts P9.135 for arbitrary `4 + 3` layer states; only the single
  crossing layer on a product input is covered.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped Matrix

noncomputable section

variable {n : ℕ}

/-! ## 1. The local support and the free count -/

/-- **The local support of the product input**, written `P_u(q)` in the source:
`Pu u q = {b | u q b ≠ 0}`. -/
abbrev Pu {n : ℕ} (u : (q : Fin n) → Bool → ℂ) : Fin n → Finset Bool :=
  fun q => localSupp (u q)

/-- **The free count of P9.135**: crossing edges whose two endpoints both carry a
two-dimensional local support. -/
def freeCountPu {n : ℕ} (u : (q : Fin n) → Bool → ℂ)
    (M : Finset (Fin n × Fin n)) : ℕ :=
  (M.filter (fun e => (Pu u e.1).card = 2 ∧ (Pu u e.2).card = 2)).card

/-- The `Pu`-form of the free count is the repository definition `freeCount`. -/
lemma freeCountPu_eq_freeCount {n : ℕ} (u : (q : Fin n) → Bool → ℂ)
    (M : Finset (Fin n × Fin n)) : freeCountPu u M = freeCount u M := rfl

/-! ## 2. The supported index maps

`rowAmp S u a ≠ 0` says exactly that `a` lies in the product support, so the nonzero
rows are the supported assignments `CutRows S (Pu u)`.  The two index maps forget the
proof of nonzero amplitude. -/

/-- A row with nonzero amplitude is a supported assignment. -/
def suppRowOfNeZero (S : Finset (Fin n)) (u : (q : Fin n) → Bool → ℂ) :
    {a : ↥S → Bool // rowAmp S u a ≠ 0} → CutRows S (Pu u) :=
  fun a => ⟨a.1, (rowAmp_ne_zero_iff S u a.1).mp a.2⟩

/-- A column with nonzero amplitude is a supported assignment. -/
def suppColOfNeZero (S : Finset (Fin n)) (u : (q : Fin n) → Bool → ℂ) :
    {b : ComplIndex S → Bool // colAmp S u b ≠ 0} → CutCols S (Pu u) :=
  fun b => ⟨b.1, (colAmp_ne_zero_iff S u b.1).mp b.2⟩

@[simp]
lemma suppRowOfNeZero_apply (S : Finset (Fin n)) (u : (q : Fin n) → Bool → ℂ)
    (a : {a : ↥S → Bool // rowAmp S u a ≠ 0}) :
    (suppRowOfNeZero S u a).1 = a.1 := rfl

@[simp]
lemma suppColOfNeZero_apply (S : Finset (Fin n)) (u : (q : Fin n) → Bool → ℂ)
    (b : {b : ComplIndex S → Bool // colAmp S u b ≠ 0}) :
    (suppColOfNeZero S u b).1 = b.1 := rfl

/-- The supported rows exhaust the nonzero rows. -/
lemma suppRowOfNeZero_surjective (S : Finset (Fin n)) (u : (q : Fin n) → Bool → ℂ) :
    Function.Surjective (suppRowOfNeZero S u) := by
  intro a
  exact ⟨⟨a.1, (rowAmp_ne_zero_iff S u a.1).mpr a.2⟩, Subtype.ext rfl⟩

/-- The supported columns exhaust the nonzero columns. -/
lemma suppColOfNeZero_surjective (S : Finset (Fin n)) (u : (q : Fin n) → Bool → ℂ) :
    Function.Surjective (suppColOfNeZero S u) := by
  intro b
  exact ⟨⟨b.1, (colAmp_ne_zero_iff S u b.1).mpr b.2⟩, Subtype.ext rfl⟩

/-! ## 3. Deleting the zero rows and columns

By `cutMatrix_tile` an entry of the cut matrix is `rowAmp a * tileKernel a b *
colAmp b`, so it vanishes whenever `rowAmp a = 0` or `colAmp b = 0`.
`rank_submatrix_of_support` therefore reduces the cut matrix to its supported block. -/

/-- **Step 1 of the assembly.**  The rank of the cut matrix is the rank of its block on
the supported rows and columns, which is the `tileMatrix` block scaled by `rowAmp` and
`colAmp`. -/
lemma rank_cutMatrix_eq_rank_scaledTile (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (u : (q : Fin n) → Bool → ℂ)
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) :
    (cutMatrix (applyCZLayer M (localProductState u)) S).rank
      = Matrix.rank ((fun (a : {a : ↥S → Bool // rowAmp S u a ≠ 0})
             (b : {b : ComplIndex S → Bool // colAmp S u b ≠ 0}) =>
           rowAmp S u a.1 *
             (tileMatrix S M hcross (Pu u) (Pu u)).submatrix
               (suppRowOfNeZero S u) (suppColOfNeZero S u) a b *
           colAmp S u b.1) : Matrix {a : ↥S → Bool // rowAmp S u a ≠ 0}
             {b : ComplIndex S → Bool // colAmp S u b ≠ 0} ℂ) := by
  classical
  have hp : ∀ (a : ↥S → Bool), ¬ (rowAmp S u a ≠ 0) → ∀ b,
      cutMatrix (applyCZLayer M (localProductState u)) S a b = 0 := by
    intro a ha b
    rw [cutMatrix_tile S M u hcross a b, not_not.mp ha, zero_mul, zero_mul]
  have hq : ∀ (b : ComplIndex S → Bool), ¬ (colAmp S u b ≠ 0) → ∀ a,
      cutMatrix (applyCZLayer M (localProductState u)) S a b = 0 := by
    intro b hb a
    rw [cutMatrix_tile S M u hcross a b, not_not.mp hb, mul_zero]
  rw [rank_submatrix_of_support
    (A := cutMatrix (applyCZLayer M (localProductState u)) S)
    (p := fun a : ↥S → Bool => rowAmp S u a ≠ 0)
    (q := fun b : ComplIndex S → Bool => colAmp S u b ≠ 0) hp hq]
  congr 1
  ext a b
  rw [Matrix.submatrix_apply, cutMatrix_tile S M u hcross a.1 b.1]
  simp only [Matrix.submatrix_apply, tileMatrix_apply, suppRowOfNeZero_apply,
    suppColOfNeZero_apply]

/-! ## 4. Removing the nonzero scalings and the supported index maps

The scalings `rowAmp`, `colAmp` are nonzero on the supported block, so
`rank_diag_scale` removes them; the supported index maps are surjective, so
`rank_submatrix_of_surjective` removes them as well. -/

/-- **Step 2 of the assembly.**  The nonzero diagonal scalings and the supported index
maps do not change the rank: the scaled block has the rank of `tileMatrix`. -/
lemma rank_scaledTile_eq_rank_tileMatrix (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (u : (q : Fin n) → Bool → ℂ)
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) :
    Matrix.rank ((fun (a : {a : ↥S → Bool // rowAmp S u a ≠ 0})
        (b : {b : ComplIndex S → Bool // colAmp S u b ≠ 0}) =>
      rowAmp S u a.1 *
        (tileMatrix S M hcross (Pu u) (Pu u)).submatrix
          (suppRowOfNeZero S u) (suppColOfNeZero S u) a b *
      colAmp S u b.1) : Matrix {a : ↥S → Bool // rowAmp S u a ≠ 0}
        {b : ComplIndex S → Bool // colAmp S u b ≠ 0} ℂ)
      = (tileMatrix S M hcross (Pu u) (Pu u)).rank := by
  classical
  refine (rank_diag_scale
    (A := (tileMatrix S M hcross (Pu u) (Pu u)).submatrix
      (suppRowOfNeZero S u) (suppColOfNeZero S u))
    (d := fun a : {a : ↥S → Bool // rowAmp S u a ≠ 0} => rowAmp S u a.1)
    (e := fun b : {b : ComplIndex S → Bool // colAmp S u b ≠ 0} => colAmp S u b.1)
    (fun a => a.2) (fun b => b.2)).trans ?_
  exact rank_submatrix_of_surjective _ _ _ (suppRowOfNeZero_surjective S u)
    (suppColOfNeZero_surjective S u)

/-! ## 5. The main formula

Composing §3, §4 with the support-restricted exponent form
`rank_tileMatrix_eq_two_pow_free` gives `rank B_S = 2 ^ free(M)`. -/

/-- **P9.135, main formula for a single crossing layer on a product input.**  For a `CZ`
layer on a matching `M` whose edges all cross the cut `S | Sᶜ`, and a product input whose
local supports `Pu u q` are all nonempty, the cut matrix has rank `2 ^ freeCount`. -/
theorem rank_cutMatrix_applyCZLayer_localProduct (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (u : (q : Fin n) → Bool → ℂ)
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (hu : ∀ q, (Pu u q).Nonempty) :
    (cutMatrix (applyCZLayer M (localProductState u)) S).rank = 2 ^ freeCountPu u M := by
  rw [rank_cutMatrix_eq_rank_scaledTile S M u hcross,
    rank_scaledTile_eq_rank_tileMatrix S M u hcross,
    rank_tileMatrix_eq_two_pow_free S M hcross hmatch (Pu u) (Pu u) hu hu]
  rfl

/-- **The main formula in the repository notation `freeCount`.** -/
theorem rank_cutMatrix_applyCZLayer_localProduct_freeCount (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (u : (q : Fin n) → Bool → ℂ)
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (hu : ∀ q, (Pu u q).Nonempty) :
    (cutMatrix (applyCZLayer M (localProductState u)) S).rank = 2 ^ freeCount u M := by
  rw [rank_cutMatrix_applyCZLayer_localProduct S M u hcross hmatch hu,
    freeCountPu_eq_freeCount]

/-- **The main formula for the cut rank** (`cutRank` is the rank of `cutMatrix`). -/
theorem cutRank_applyCZLayer_localProduct_Pu (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (u : (q : Fin n) → Bool → ℂ)
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (hu : ∀ q, (Pu u q).Nonempty) :
    cutRank (applyCZLayer M (localProductState u)) S = 2 ^ freeCountPu u M :=
  rank_cutMatrix_applyCZLayer_localProduct S M u hcross hmatch hu

/-- **Rank-one criterion.**  The cut rank is one exactly when no crossing edge has both
endpoints free. -/
theorem rank_cutMatrix_eq_one_iff (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (u : (q : Fin n) → Bool → ℂ)
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (hu : ∀ q, (Pu u q).Nonempty) :
    (cutMatrix (applyCZLayer M (localProductState u)) S).rank = 1 ↔
      ∀ e ∈ M, ¬ ((Pu u e.1).card = 2 ∧ (Pu u e.2).card = 2) := by
  rw [rank_cutMatrix_applyCZLayer_localProduct S M u hcross hmatch hu,
    Nat.pow_eq_one, freeCountPu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- A single-qubit vector with no zero entry has full local support. -/
lemma localSupp_eq_univ_of_ne_zero (u : Bool → ℂ) (hu : ∀ b, u b ≠ 0) :
    localSupp u = Finset.univ := by
  ext b
  simp [localSupp, hu b]

/-- **Full-support corollary.**  When the product input has no zero amplitude, every
crossing edge is free and the cut rank is `2 ^ #M`. -/
theorem rank_cutMatrix_applyCZLayer_localProduct_of_fullSupport
    (S : Finset (Fin n)) (M : Finset (Fin n × Fin n)) (u : (q : Fin n) → Bool → ℂ)
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (hu : ∀ q b, u q b ≠ 0) :
    (cutMatrix (applyCZLayer M (localProductState u)) S).rank = 2 ^ M.card := by
  classical
  have hPu : ∀ q, (Pu u q).Nonempty := fun q => by
    have h : Pu u q = Finset.univ := localSupp_eq_univ_of_ne_zero (u q) (hu q)
    rw [h]
    exact ⟨true, Finset.mem_univ _⟩
  rw [rank_cutMatrix_applyCZLayer_localProduct S M u hcross hmatch hPu]
  congr 1
  simp only [freeCountPu, Pu]
  rw [Finset.filter_true_of_mem]
  intro e _
  rw [localSupp_eq_univ_of_ne_zero (u e.1) (hu e.1),
    localSupp_eq_univ_of_ne_zero (u e.2) (hu e.2)]
  norm_num

/-- **The concrete two-edge strip with the all-ones product input**: the cut rank is
`4`. -/
theorem rank_cutMatrix_twoEdge_allPlus :
    (cutMatrix (applyCZLayer twoEdgeMatching
      (localProductState (fun (_ : Fin 4) (_ : Bool) => (1 : ℂ)))) twoEdgeCut).rank = 4 := by
  rw [rank_cutMatrix_applyCZLayer_localProduct_of_fullSupport twoEdgeCut twoEdgeMatching _
    twoEdgeMatching_cross twoEdgeMatching_matching (fun _ _ => one_ne_zero)]
  have hcard : twoEdgeMatching.card = 2 := by decide
  rw [hcard]
  norm_num

end

end QuantumComplexityTheory.Shallow2DBoundary
