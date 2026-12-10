import QuantumComplexityTheory.Shallow2DBoundary.MarginalProd2

set_option autoImplicit false

/-!

# `L9.52` (general `J`): the product distribution of `J` independent blocks

Inventory row `L9.52` (source `P20-5`, quoted in `PAPER-STRUCTURED-v20.md` §9.26.8) is
stated for a finite family of independent components: if `p = ⊗_j p_j` and the regions
`A`, `B`, `C` decompose along the components, `A_j = A ∩ Q_j` etc., then
`I_p(A : C | B) = ∑_j I_{p_j}(A_j : C_j | B_j)`.

`ProductDist.lean` and `MarginalProd2.lean` set up the general-partition machinery
(`prodDist`, `gMarginal_prodDist`) and the two-block case; `CMIAdditivity2.lean` proves
the two-block additivity `gCMI_prod2`.  This file supplies the general-`J` interface used
by `CMIAdditivityFam.lean`:

* `prodFam Q q`, the product distribution of a `Fin J`-indexed family of blocks
  `Q : Fin J → Finset ι`, i.e. `prodDist` at a `Fin J`-indexed block family;
* `existsUnique_of_pairwiseDisjoint_cover`, the translation of "the blocks are pairwise
  disjoint and cover everything" (the form `L9.52` is stated in) into the unique-block
  hypothesis `∀ i, ∃! j, i ∈ Q j` consumed by `ProductDist.lean`;
* the `J+1` splitting bridge `prodFam_split`: the product of `J+1` blocks is the two-block
  product (`prod2`) of the first block against the union `tailUnion Q` of the remaining
  ones, the block distributions of the tail being read on `↥(tailUnion Q)` by
  `subRestrict`.

Scope.  Nothing here proves the additivity itself; `gCMI_prodFam` is in
`CMIAdditivityFam.lean`.  Nothing here touches the shallow-2d problem.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### 1. The product distribution of a `Fin J`-indexed family of blocks -/

/-- **The product distribution of `J` independent blocks.**  Each block `Q j` contributes
its own factor `q j` evaluated at the restriction of the configuration to that block.
This is `prodDist` (`ProductDist.lean`) at a `Fin J`-indexed block family. -/
def prodFam {J : ℕ} (Q : Fin J → Finset ι) (q : (j : Fin J) → Conf ↥(Q j) → ℝ) :
    Conf ι → ℝ :=
  fun z => ∏ j, q j (gRestrict (Q j) z)

omit [Fintype ι] [DecidableEq ι] in
/-- **Evaluation of the product distribution of `J` blocks.** -/
theorem prodFam_apply {J : ℕ} (Q : Fin J → Finset ι)
    (q : (j : Fin J) → Conf ↥(Q j) → ℝ) (z : Conf ι) :
    prodFam Q q z = ∏ j, q j (gRestrict (Q j) z) := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- **`prodFam` is `prodDist` at a `Fin J`-indexed family.** -/
theorem prodFam_eq_prodDist {J : ℕ} (Q : Fin J → Finset ι)
    (q : (j : Fin J) → Conf ↥(Q j) → ℝ) : prodFam Q q = prodDist Q q := rfl

/-! ### 2. From pairwise disjoint covering blocks to the unique-block hypothesis

`L9.52` is stated for blocks that are pairwise disjoint and cover the sites.  The
machinery of `ProductDist.lean` is phrased with the equivalent hypothesis that every site
lies in exactly one block.  The following lemma converts the former into the latter. -/

/-- **A pairwise disjoint covering family gives the unique-block hypothesis.**  If the
blocks `Q j` are pairwise disjoint and their union is `univ`, then every site lies in
exactly one block. -/
theorem existsUnique_of_pairwiseDisjoint_cover {J : Type*} [Fintype J] {Q : J → Finset ι}
    (hdisj : ∀ j j' : J, j ≠ j' → Disjoint (Q j) (Q j'))
    (hcover : Finset.univ.biUnion Q = Finset.univ) (i : ι) : ∃! j : J, i ∈ Q j := by
  classical
  obtain ⟨j, -, hij⟩ := Finset.mem_biUnion.mp (by rw [hcover]; exact Finset.mem_univ i)
  refine ⟨j, hij, fun j' hj' => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj j' j hne) hj' hij

/-! ### 3. Restriction to a sub-finset of a block -/

/-- **Restricting a configuration of `T` to a sub-finset `S ⊆ T`.**  This is the
transcription of `gRestrict S` to the block index type `↥T`: it only reads the sites that
already belong to `T`. -/
def subRestrict {S T : Finset ι} (h : S ⊆ T) (w : Conf ↥T) : Conf ↥S :=
  fun i => w ⟨i.1, h i.2⟩

omit [Fintype ι] [DecidableEq ι] in
/-- **Restriction to a sub-finset, in two steps.**  Restricting a global configuration to
`S ⊆ T` is the same as restricting to `T` first and then to `S`. -/
theorem gRestrict_eq_subRestrict {S T : Finset ι} (h : S ⊆ T) (z : Conf ι) :
    gRestrict S z = subRestrict h (gRestrict T z) := rfl

/-! ### 4. The `J+1` split: the first block against the union of the rest -/

variable {J : ℕ}

/-- **The union of the blocks other than the first.** -/
def tailUnion (Q : Fin (J + 1) → Finset ι) : Finset ι :=
  Finset.univ.biUnion (fun j : Fin J => Q j.succ)

omit [Fintype ι] in
/-- **Every tail block is contained in the tail union.** -/
theorem tailUnion_subset (Q : Fin (J + 1) → Finset ι) (j : Fin J) :
    Q j.succ ⊆ tailUnion Q :=
  fun _ hi => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩

/-- **The family of the remaining blocks, read on the tail union.**  The `j`-th tail
factor is `q j.succ` evaluated at the restriction of a configuration of `↥(tailUnion Q)`
to the sub-finset `Q j.succ`. -/
def tailFam (Q : Fin (J + 1) → Finset ι) (q : (j : Fin (J + 1)) → Conf ↥(Q j) → ℝ) :
    Conf ↥(tailUnion Q) → ℝ :=
  fun w => ∏ j : Fin J, q j.succ (subRestrict (tailUnion_subset Q j) w)

omit [Fintype ι] [DecidableEq ι] in
/-- **Splitting a product of `J+1` factors after the first.**  The product over
`Fin (J+1)` is the first factor times the product over the tail `Fin J`, with the tail
blocks reindexed by `Fin.succ`. -/
theorem prodFam_succ_apply (Q : Fin (J + 1) → Finset ι)
    (q : (j : Fin (J + 1)) → Conf ↥(Q j) → ℝ) (z : Conf ι) :
    prodFam Q q z = q 0 (gRestrict (Q 0) z) * ∏ j : Fin J, q j.succ (gRestrict (Q j.succ) z) := by
  rw [prodFam, Fin.prod_univ_succ]

omit [Fintype ι] in
/-- **The `J+1` splitting bridge.**  The product distribution of `J+1` blocks is the
two-block product (`prod2`) of the first block `Q 0` against the union `tailUnion Q` of the
remaining blocks; the tail distribution `tailFam` reads each tail factor on the tail
union.

This is the structural step of the inductive route to `L9.52`: it reduces `J+1` blocks to
two blocks.  `CMIAdditivityFam.lean` proves the additivity directly instead (through the
blockwise splitting of assignments on a region), so this bridge is not needed for the main
theorem, but it records the reduction and the shape of the tail distribution. -/
theorem prodFam_split (Q : Fin (J + 1) → Finset ι)
    (q : (j : Fin (J + 1)) → Conf ↥(Q j) → ℝ) (z : Conf ι) :
    prodFam Q q z = prod2 (Q 0) (tailUnion Q) (q 0) (tailFam Q q) z := by
  rw [prodFam_succ_apply]
  unfold prod2 tailFam
  refine congrArg (fun t => q 0 (gRestrict (Q 0) z) * t) ?_
  exact Finset.prod_congr rfl (fun j _ =>
    congrArg (q j.succ) (gRestrict_eq_subRestrict (tailUnion_subset Q j) z))

/-! ### 5. `blockRegion` is `partIn` -/

omit [Fintype ι] in
/-- **The block region of a general partition is the `partIn` of the two-block API.**
Both are the transcription of `S ∩ Q j` to the block's own index type. -/
theorem blockRegion_eq_partIn {J : Type*} (Q : J → Finset ι) (S : Finset ι) (j : J) :
    blockRegion Q S j = partIn (Q j) S := rfl

end

end QuantumComplexityTheory.Shallow2DBoundary
