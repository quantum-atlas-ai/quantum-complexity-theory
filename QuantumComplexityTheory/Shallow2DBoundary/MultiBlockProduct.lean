import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.Rank
import QuantumComplexityTheory.Shallow2DBoundary.FamilyProduct
import QuantumComplexityTheory.Shallow2DBoundary.StripRank

/-!

# shallow-2d formalization: multi-block product states and their two-block form

`FamilyProduct.lean` indexes the blocks of a product state by a `Finset` of blocks,
`P : Finset (Finset (Fin n))`, so the amplitude is `∏ A ∈ P, φ A (x|A)`.
`StripRank.lean` defines the two-block state `twoStripState R1 R2 φ1 φ2` whose
amplitude is `φ1 (x|R1) * φ2 (x|R2)`.

This file introduces the **index-indexed** product state

`indexedProductState R φ : x ↦ ∏ i, φ i (x|R i)`

for an arbitrary finite index type `ι` and a block map `R : ι → Finset (Fin n)`,
and proves the **merge lemma** that collapses two levels of such a product into a
single `twoStripState`: when the index type is `Option κ`, the product over all
`i : Option κ` equals the two-block state on `R none` and on the complementary
block `univ \ R none`, whose second factor is itself the product over `κ`.

## Contents

* `indexedProductState`: the product state of a finite family of local factors
  indexed by an arbitrary `Fintype`;
* `indexedProductState_apply`: its pointwise unfolding;
* `indexedProductStateOn`: the same state on a block `C`, for blocks `R i ⊆ C`,
  which is the shape of the merged factor in `twoStripState`;
* `mem_sdiff_univ_of_disjoint`, `subset_sdiff_univ_of_disjoint`: membership
  bookkeeping for the complementary block `univ \ R none` (a point of another
  block is outside `R none`);
* `indexedProductState_option_eq_twoStrip`: **the merge lemma**, by
  `Fintype.prod_option`; only pairwise disjointness of the blocks is used, the
  covering hypothesis is not needed;
* `indexedProductState_option_eq_twoStrip_of_cover`: the same statement with the
  covering hypothesis carried along, so it can be passed to results that assume a
  partition of the register;
* `indexedProductState_option_eq_twoStripOn`: the merge lemma with the remaining
  blocks stated as the block-local product state on `univ \ R none`, the form in
  which the lemma can be iterated;
* `indexedProductStateOn_univ_apply`: on the whole register the block-local state
  is the global product state;
* `familyProductState_eq_indexedProductState`: the `Finset`-indexed product state
  of `FamilyProduct.lean` is the index-indexed state along `P.attach`;
* `indexedProductState_two_eq_twoStrip`: the two-block state is the
  index-indexed state over the two-element index type `Bool`.

## What this file does not do

Nothing here mentions cut matrices, cut ranks, `t_×`, or any circuit. The merge
lemma is a purely pointwise identity between two ways of writing the same
amplitude; it is the bridge that lets a many-block product state be read as a
two-block state with the remaining blocks merged into one factor. No counting,
no rank statement, and no claim about the source document's bounds is made.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### The index-indexed product state -/

/-- **The multi-block product state.** Given a finite index type `ι`, a block
`R i` of the register for each `i`, and a local factor `φ i` on the block `R i`,
the amplitude of a bit string is the product over `i` of the local factor at the
restriction of the string to `R i`.

Pairwise disjointness of the blocks and the covering hypothesis are not needed to
state the definition; they are hypotheses of the theorems below. In particular
`indexedProductState` is defined for any block map `R`. -/
def indexedProductState {n : ℕ} {ι : Type*} [Fintype ι]
    (R : ι → Finset (Fin n))
    (φ : (i : ι) → (↥(R i) → Bool) → ℂ) : State n :=
  fun x => ∏ i, φ i (restrictBits (R i) x)

/-- `indexedProductState` evaluated on a bit string. -/
lemma indexedProductState_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (R : ι → Finset (Fin n))
    (φ : (i : ι) → (↥(R i) → Bool) → ℂ) (x : BitString n) :
    indexedProductState R φ x = ∏ i, φ i (restrictBits (R i) x) :=
  rfl

/-! ### Bookkeeping for the complementary block

The two-block form of a product over `Option κ` is the state on the block
`R none` together with the state on its complement `univ \ R none`. A point of
another block `R (some i)` therefore has to be recognized as a point of
`univ \ R none`, which is exactly disjointness from `R none`. -/

/-- A point of a block disjoint from `R0` lies in the complementary block
`univ \ R0`. -/
lemma mem_sdiff_univ_of_disjoint {n : ℕ} {R0 S : Finset (Fin n)}
    (h : Disjoint R0 S) {q : Fin n} (hq : q ∈ S) : q ∈ Finset.univ \ R0 :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, Finset.disjoint_right.mp h hq⟩

/-- Restricting a bit string to the complementary block `univ \ R0` and then
evaluating at a point of a disjoint block `S` gives the same bit as restricting
to `S` directly. -/
lemma restrictBits_sdiff_univ_apply {n : ℕ} {R0 S : Finset (Fin n)}
    (h : Disjoint R0 S) (x : BitString n) (q : ↥S) :
    restrictBits (Finset.univ \ R0) x ⟨q.1, mem_sdiff_univ_of_disjoint h q.2⟩ =
      restrictBits S x q :=
  rfl

/-- A block disjoint from `R0` is contained in the complementary block. -/
lemma subset_sdiff_univ_of_disjoint {n : ℕ} {R0 S : Finset (Fin n)}
    (h : Disjoint R0 S) : S ⊆ Finset.univ \ R0 :=
  fun _ hq => mem_sdiff_univ_of_disjoint h hq

/-! ### Product states on a block

The merged factor of the merge lemma lives on the complementary block
`univ \ R none`, not on the whole register, and that is exactly the shape the
second argument of `twoStripState` expects. The block-local product state below
is the same definition with the ambient block made explicit. -/

/-- **The block-local multi-block product state.** The local factors sit on
sub-blocks `R i ⊆ C` of a block `C`, and an assignment on `C` is restricted to
each of them. -/
def indexedProductStateOn {n : ℕ} {ι : Type*} [Fintype ι]
    (C : Finset (Fin n)) (R : ι → Finset (Fin n)) (hR : ∀ i, R i ⊆ C)
    (φ : (i : ι) → (↥(R i) → Bool) → ℂ) : (↥C → Bool) → ℂ :=
  fun y => ∏ i, φ i (fun q : ↥(R i) => y ⟨q.1, hR i q.2⟩)

/-- `indexedProductStateOn` evaluated on an assignment of the block. -/
lemma indexedProductStateOn_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (C : Finset (Fin n)) (R : ι → Finset (Fin n)) (hR : ∀ i, R i ⊆ C)
    (φ : (i : ι) → (↥(R i) → Bool) → ℂ) (y : ↥C → Bool) :
    indexedProductStateOn C R hR φ y = ∏ i, φ i (fun q : ↥(R i) => y ⟨q.1, hR i q.2⟩) :=
  rfl

/-- Evaluating the block-local state on the whole register at the assignment
carried by a bit string gives the global product state. -/
lemma indexedProductStateOn_univ_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (R : ι → Finset (Fin n)) (φ : (i : ι) → (↥(R i) → Bool) → ℂ)
    (x : BitString n) :
    indexedProductStateOn (Finset.univ : Finset (Fin n)) R
      (fun i => Finset.subset_univ (R i)) φ (fun q => x q.1) =
      indexedProductState R φ x :=
  rfl

/-! ### The merge lemma

Splitting the product over `Option κ` at `none` with `Fintype.prod_option` leaves
the factor on `R none` and the product over the remaining blocks. The remaining
blocks are disjoint from `R none`, so their restrictions can be read inside the
complementary block `univ \ R none`; the second factor of the two-block state is
therefore the product over `κ`. -/

/-- **The merge lemma for multi-block product states.** A product state indexed by
`Option κ` is the two-block state on `R none` and on `univ \ R none`, whose second
factor is the product over the remaining blocks `κ`. -/
theorem indexedProductState_option_eq_twoStrip {n : ℕ} {κ : Type*} [Fintype κ]
    (R : Option κ → Finset (Fin n))
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (φ : (i : Option κ) → (↥(R i) → Bool) → ℂ) :
    indexedProductState R φ =
      twoStripState (R none) (Finset.univ \ R none) (φ none)
        (fun y : (↥(Finset.univ \ R none) → Bool) =>
          ∏ i : κ, φ (some i) (fun q : ↥(R (some i)) =>
            y ⟨q.1, mem_sdiff_univ_of_disjoint
              (hdisj none (some i) (by simp)) q.2⟩)) := by
  funext x
  rw [indexedProductState, twoStripState, Fintype.prod_option]
  refine congrArg (fun z => φ none (restrictBits (R none) x) * z) ?_
  refine Finset.prod_congr rfl ?_
  intro i _
  refine congrArg (φ (some i)) ?_
  funext q
  rfl

/-- The merge lemma with the covering hypothesis carried along. The hypothesis is
not used by the identity itself; it is accepted so that callers working with a
partition of the register can pass their cover directly. -/
theorem indexedProductState_option_eq_twoStrip_of_cover {n : ℕ} {κ : Type*}
    [Fintype κ] (R : Option κ → Finset (Fin n))
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (_hcover : (Finset.univ : Finset (Option κ)).biUnion R = Finset.univ)
    (φ : (i : Option κ) → (↥(R i) → Bool) → ℂ) :
    indexedProductState R φ =
      twoStripState (R none) (Finset.univ \ R none) (φ none)
        (fun y : (↥(Finset.univ \ R none) → Bool) =>
          ∏ i : κ, φ (some i) (fun q : ↥(R (some i)) =>
            y ⟨q.1, mem_sdiff_univ_of_disjoint
              (hdisj none (some i) (by simp)) q.2⟩)) :=
  indexedProductState_option_eq_twoStrip R hdisj φ

/-- **The merge lemma, with the remaining blocks stated as a product state on the
complementary block.** The second factor of the two-block state is the
block-local product state of the remaining blocks on `univ \ R none`; this is the
form in which the lemma can be iterated, since that factor now has the same shape
as a product state on a smaller block. -/
theorem indexedProductState_option_eq_twoStripOn {n : ℕ} {κ : Type*} [Fintype κ]
    (R : Option κ → Finset (Fin n))
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (φ : (i : Option κ) → (↥(R i) → Bool) → ℂ) :
    indexedProductState R φ =
      twoStripState (R none) (Finset.univ \ R none) (φ none)
        (indexedProductStateOn (Finset.univ \ R none) (fun i : κ => R (some i))
          (fun i => subset_sdiff_univ_of_disjoint (hdisj none (some i) (by simp)))
          (fun i => φ (some i))) := by
  rw [indexedProductState_option_eq_twoStrip R hdisj φ]
  -- the two sides differ only in the proofs of membership in `univ \ R none`,
  -- and those proofs are irrelevant
  congr 1

/-! ### Relation to the `Finset`-indexed product state

`FamilyProduct.familyProductState` indexes the blocks by a `Finset` of blocks and
takes the product over its elements; that is the same state as the index-indexed
family along the attached subtype `P.attach`. -/

/-- The `Finset`-indexed product state is the index-indexed product state along
`P.attach`. -/
theorem familyProductState_eq_indexedProductState {n : ℕ}
    (P : Finset (Finset (Fin n)))
    (φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ) :
    familyProductState P φ =
      indexedProductState (fun A : ↥P => (A : Finset (Fin n))) (fun A => φ A.1) := by
  funext x
  rw [familyProductState, indexedProductState]
  exact (Finset.prod_attach P (fun A => φ A (restrictBits A x))).symm

/-! ### Two blocks as the base case of the merge

`twoStripState` is the index-indexed product state over the two-element index type
`Bool`; the merge lemma is the `Option`-shaped form of the same identity that is
used when stripping one block off a family. -/

/-- The index-indexed state over the two-element index type `Bool` is the two-block
state of its two blocks, with `true` selecting `R1` and `false` selecting `R2`.
Neither disjointness nor a cover is needed for this identity. -/
theorem indexedProductState_two_eq_twoStrip {n : ℕ} {R1 R2 : Finset (Fin n)}
    (φ : (i : Bool) → (↥(if i then R1 else R2) → Bool) → ℂ) :
    indexedProductState (fun i : Bool => if i then R1 else R2) φ =
      twoStripState R1 R2 (φ true) (φ false) := by
  funext x
  rw [indexedProductState, twoStripState, Fintype.prod_bool]
  rfl

end

end QuantumComplexityTheory.Shallow2DBoundary
