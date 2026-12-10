import QuantumComplexityTheory.Shallow2DBoundary.Rank

/-!

# shallow-2d formalization: the block decomposition of the cut family (parts 1 and 2)

`Rank.lean` proves that the family `cutFamily ψ = {S | IsRankOneCut ψ S}` of
rank-one cuts of a nonzero state is closed under the Boolean operations. This
file develops the **block decomposition** of P30-1(3).

For a site `x`, the *block* `blockOf ψ x` is the intersection of all rank-one
cuts through `x`:

`blockOf ψ x = ⋂ S ∈ cutFamilyAt ψ x, S`,  `cutFamilyAt ψ x = {S | x ∈ S ∧ S ∈ cutFamily ψ}`.

The file proves:

* finite intersection closure of the cut family (`isRankOneCut_biInter`,
  `isRankOneCut_biInter_of_nonempty`), which is what makes the intersection
  defining a block again a rank-one cut;
* the basic properties of a block: it contains `x` (`mem_blockOf_self`), it is
  itself a rank-one cut (`blockOf_mem_cutFamily`), and two blocks are either
  equal or disjoint (`blockOf_eq_or_disjoint`);
* the block decomposition of a cut: every rank-one cut is the union of the
  blocks of its sites (`cutFamily_eq_biUnion_blockOf`), and conversely any union
  of blocks is a rank-one cut (`isRankOneCut_biUnion_blockOf`), so the cut
  family is exactly the family of unions of blocks
  (`cutFamily_eq_setOf_biUnion_blockOf`).

The second part packages the blocks as a finite family `blocks ψ` and proves
that it partitions the register:

* each block is nonempty (`blocks_nonempty`);
* two blocks are equal or disjoint (`eq_or_disjoint_of_mem_blocks`);
* the blocks cover the register (`blocks_biUnion_id`).

It then studies the map `blocksToCut` sending a finite family of blocks to the
union of its members, and proves the **bijection** between subsets of `blocks ψ`
and rank-one cuts: the cut family is the image of the power set of `blocks ψ`
under `blocksToCut` (`cutFamily_eq_image_blocksToCut`) and `blocksToCut` is
injective there (`blocksToCut_injOn`). The resulting cardinality statement is
P30-1(3)'s `|F| = 2^b`: the rank-one cuts of a nonzero state are counted by
`card_cutFamilyFinset_eq_two_pow` (finite form on
`cutFamilyFinset ψ = univ.filter (IsRankOneCut ψ ·)`) and by
`ncard_cutFamily_eq_two_pow` / `card_toFinset_cutFamily_eq_two_pow` (set-level
forms).

The third part turns to the atoms of the cut family. A boundary set is an atom
when it is a nonempty rank-one cut admitting no proper nonempty rank-one
subcut (`IsAtom`). The file proves that blocks are atoms (`blockOf_isAtom`), that
the atoms are exactly the blocks (`isAtom_iff_mem_blocks`), that a nonempty cut
inside a block is the block itself (`eq_blockOf_of_subset`), and the
block-membership criterion `blockOf_eq_iff`. This yields the **uniqueness of the
block decomposition**: any family of pairwise disjoint nonempty cuts that
generates the whole cut family under finite unions is the family of blocks
(`eq_blocks_of_generates`).

Not claimed here: any statement about the tensor decomposition
`ψ = ⨂_j ψ_{A_j}` of the state along the blocks, and the identification of
`|F| = 2^b` with a Boolean-algebra cardinality beyond the count in the second
part.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### Finite intersections of rank-one cuts

Mathlib 4.35.0 no longer has a `Finset.biInter`; the finite intersection of a
family of finsets is `Finset.inf`. The remaining statements of this file use it
under the name `biInter`, mirroring the existing `isRankOneCut_biUnion`.

As for finite unions, the empty index finset forces a nonzero-state hypothesis:
`∅.inf f = univ` and the full cut is rank one exactly for a nonzero state
(`isRankOneCut_univ_iff`).
-/

/-- **P30-1(2): finite intersection.** If every member of a finite family of
cuts is rank one, so is their intersection. The nonzero-state hypothesis is
needed for the empty index finset, where the intersection is the full cut. -/
theorem isRankOneCut_biInter {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0)
    {α : Type*} (s : Finset α) (f : α → Finset (Fin n))
    (h : ∀ i ∈ s, IsRankOneCut ψ (f i)) :
    IsRankOneCut ψ (s.inf f) := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [Finset.inf_empty]
      exact isRankOneCut_univ hψ
  | insert a s ha ih =>
      rw [Finset.inf_insert, Finset.inf_eq_inter]
      exact isRankOneCut_inter (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Finite intersection over a nonempty index finset.** A nonempty family of
rank-one cuts already forces `ψ ≠ 0`, so the hypothesis of
`isRankOneCut_biInter` is implicit here. -/
theorem isRankOneCut_biInter_of_nonempty {n : ℕ} {ψ : State n}
    {α : Type*} {s : Finset α} {f : α → Finset (Fin n)}
    (hne : s.Nonempty) (h : ∀ i ∈ s, IsRankOneCut ψ (f i)) :
    IsRankOneCut ψ (s.inf f) := by
  obtain ⟨i, hi⟩ := hne
  exact isRankOneCut_biInter (ne_zero_of_isRankOneCut (h i hi)) s f h

/-! ### Blocks

The block of a site is the intersection of the finite family of rank-one cuts
through that site. Since `cutFamily ψ` contains the full cut and `x ∈ univ`,
this family is nonempty as soon as `ψ ≠ 0`, so the intersection is meaningful
and contains `x`.
-/

/-- The finite family of rank-one cuts through a site `x`. -/
noncomputable def cutFamilyAt {n : ℕ} (ψ : State n) (x : Fin n) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun S => x ∈ S ∧ S ∈ cutFamily ψ)

@[simp] lemma mem_cutFamilyAt {n : ℕ} {ψ : State n} {x : Fin n}
    {S : Finset (Fin n)} :
    S ∈ cutFamilyAt ψ x ↔ x ∈ S ∧ S ∈ cutFamily ψ := by
  classical
  simp [cutFamilyAt]

/-- The family of rank-one cuts through a site is nonempty: the full cut
contains every site and is a rank-one cut for a nonzero state. -/
theorem cutFamilyAt_nonempty {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) (x : Fin n) :
    (cutFamilyAt ψ x).Nonempty :=
  ⟨Finset.univ, mem_cutFamilyAt.mpr ⟨Finset.mem_univ x, isRankOneCut_univ hψ⟩⟩

/-- **The block of a site**: the intersection of all rank-one cuts through it. -/
noncomputable def blockOf {n : ℕ} (ψ : State n) (x : Fin n) : Finset (Fin n) :=
  (cutFamilyAt ψ x).inf id

lemma blockOf_def {n : ℕ} (ψ : State n) (x : Fin n) :
    blockOf ψ x = (cutFamilyAt ψ x).inf id := rfl

/-- Membership in a block: `y` lies in the block of `x` exactly when every
rank-one cut through `x` contains `y`. -/
@[simp] theorem mem_blockOf {n : ℕ} {ψ : State n} {x y : Fin n} :
    y ∈ blockOf ψ x ↔ ∀ S ∈ cutFamilyAt ψ x, y ∈ S := by
  classical
  rw [blockOf_def, Finset.mem_inf]
  rfl

/-- A block is contained in every rank-one cut through its site. -/
theorem blockOf_subset_of_mem_cutFamilyAt {n : ℕ} {ψ : State n} {x : Fin n}
    {S : Finset (Fin n)} (hS : S ∈ cutFamilyAt ψ x) :
    blockOf ψ x ⊆ S := by
  classical
  have h := Finset.inf_le (f := id) hS
  simpa [blockOf_def] using h

/-- The block of a site is the least rank-one cut through that site: every
rank-one cut containing `x` contains the whole block. -/
theorem blockOf_subset_of_mem_cutFamily {n : ℕ} {ψ : State n} {x : Fin n}
    {S : Finset (Fin n)} (hx : x ∈ S) (hS : S ∈ cutFamily ψ) :
    blockOf ψ x ⊆ S :=
  blockOf_subset_of_mem_cutFamilyAt (mem_cutFamilyAt.mpr ⟨hx, hS⟩)

/-- The block of a site contains that site. The nonzero-state hypothesis of
`cutFamilyAt_nonempty` is not needed: every member of the family contains `x`,
and the intersection of an empty family is the full cut. -/
theorem mem_blockOf_self {n : ℕ} {ψ : State n} (x : Fin n) :
    x ∈ blockOf ψ x := by
  classical
  rw [mem_blockOf]
  intro S hS
  exact (mem_cutFamilyAt.mp hS).1

/-- **A block is a rank-one cut**: the intersection of the rank-one cuts
through `x` is again one, by finite intersection closure. -/
theorem blockOf_mem_cutFamily {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) (x : Fin n) :
    blockOf ψ x ∈ cutFamily ψ :=
  isRankOneCut_biInter hψ (cutFamilyAt ψ x) id
    (fun _ hS => (mem_cutFamilyAt.mp hS).2)

/-- If two blocks share a point, then the site of the first block lies in the
second block. The proof is the separation argument: a cut `S` through `y` that
misses `x` would have a complementary cut `Sᶜ` through `x`, and the shared point
cannot lie on both sides. -/
theorem mem_blockOf_of_mem_blockOf {n : ℕ} {ψ : State n} {x y z : Fin n}
    (hzx : z ∈ blockOf ψ x) (hzy : z ∈ blockOf ψ y) : x ∈ blockOf ψ y := by
  classical
  rw [mem_blockOf]
  intro S hS
  obtain ⟨hyS, hScut⟩ := mem_cutFamilyAt.mp hS
  by_contra hxS
  have hcompl : Sᶜ ∈ cutFamilyAt ψ x :=
    mem_cutFamilyAt.mpr ⟨by simpa using hxS, isRankOneCut_compl hScut⟩
  have hzScompl : z ∈ Sᶜ := blockOf_subset_of_mem_cutFamilyAt hcompl hzx
  have hzS : z ∈ S := blockOf_subset_of_mem_cutFamilyAt hS hzy
  exact (by simpa using hzScompl : z ∉ S) hzS

/-- Each site block is nonempty, including for the zero state. -/
theorem blockOf_nonempty {n : ℕ} {ψ : State n} (x : Fin n) :
    (blockOf ψ x).Nonempty :=
  ⟨x, mem_blockOf_self x⟩

/-- Membership between the site blocks is symmetric. -/
theorem mem_blockOf_comm {n : ℕ} {ψ : State n} {x y : Fin n} :
    y ∈ blockOf ψ x ↔ x ∈ blockOf ψ y :=
  ⟨fun hy => mem_blockOf_of_mem_blockOf hy (mem_blockOf_self y),
    fun hx => mem_blockOf_of_mem_blockOf hx (mem_blockOf_self x)⟩

/-- The block of a site belonging to another site's block is contained in it. -/
theorem blockOf_subset_of_mem {n : ℕ} {ψ : State n} {x y : Fin n}
    (hy : y ∈ blockOf ψ x) : blockOf ψ y ⊆ blockOf ψ x := by
  intro z hz
  exact mem_blockOf_of_mem_blockOf (mem_blockOf_comm.mp hz) hy

/-- Sites in the same block have the same site block. -/
theorem blockOf_eq_of_mem {n : ℕ} {ψ : State n} {x y : Fin n}
    (hy : y ∈ blockOf ψ x) : blockOf ψ y = blockOf ψ x :=
  Finset.Subset.antisymm (blockOf_subset_of_mem hy)
    (blockOf_subset_of_mem (mem_blockOf_comm.mp hy))

/-- Site blocks are equal or disjoint for every state. -/
theorem blockOf_eq_or_disjoint_all {n : ℕ} (ψ : State n) (x y : Fin n) :
    blockOf ψ x = blockOf ψ y ∨ Disjoint (blockOf ψ x) (blockOf ψ y) := by
  by_cases h : blockOf ψ x = blockOf ψ y
  · exact Or.inl h
  · refine Or.inr (Finset.disjoint_left.mpr ?_)
    intro z hzx hzy
    exact h ((blockOf_eq_of_mem hzx).symm.trans (blockOf_eq_of_mem hzy))

/-- **Two blocks are either equal or disjoint.** -/
theorem blockOf_eq_or_disjoint {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) (x y : Fin n) :
    blockOf ψ x = blockOf ψ y ∨ Disjoint (blockOf ψ x) (blockOf ψ y) := by
  classical
  by_cases hd : Disjoint (blockOf ψ x) (blockOf ψ y)
  · exact Or.inr hd
  left
  obtain ⟨z, hzx, hzy⟩ := Finset.not_disjoint_iff.mp hd
  have hxy : x ∈ blockOf ψ y := mem_blockOf_of_mem_blockOf hzx hzy
  have hyx : y ∈ blockOf ψ x := mem_blockOf_of_mem_blockOf hzy hzx
  have h1 : blockOf ψ x ⊆ blockOf ψ y :=
    blockOf_subset_of_mem_cutFamilyAt
      (mem_cutFamilyAt.mpr ⟨hxy, blockOf_mem_cutFamily hψ y⟩)
  have h2 : blockOf ψ y ⊆ blockOf ψ x :=
    blockOf_subset_of_mem_cutFamilyAt
      (mem_cutFamilyAt.mpr ⟨hyx, blockOf_mem_cutFamily hψ x⟩)
  exact Finset.Subset.antisymm h1 h2

/-! ### The block decomposition of a cut -/

/-- **Every rank-one cut is the union of the blocks of its sites.** -/
theorem cutFamily_eq_biUnion_blockOf {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (hS : S ∈ cutFamily ψ) :
    S = S.biUnion (fun x => blockOf ψ x) := by
  classical
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · intro hxS
    exact ⟨x, hxS, mem_blockOf_self x⟩
  · rintro ⟨y, hyS, hxy⟩
    exact blockOf_subset_of_mem_cutFamilyAt (mem_cutFamilyAt.mpr ⟨hyS, hS⟩) hxy

/-- **Any union of blocks is a rank-one cut**, by finite union closure. -/
theorem isRankOneCut_biUnion_blockOf {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0)
    (T : Finset (Fin n)) :
    IsRankOneCut ψ (T.biUnion (fun x => blockOf ψ x)) :=
  isRankOneCut_biUnion hψ T (fun x => blockOf ψ x)
    (fun x _ => blockOf_mem_cutFamily hψ x)

/-- **The cut family is generated by the blocks**: the rank-one cuts are exactly
the unions of blocks. This packages the two previous statements; it is only the
generation half of P30-1(3), and says nothing about the number of blocks, their
uniqueness or their atomicity. -/
theorem cutFamily_eq_setOf_biUnion_blockOf {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) :
    cutFamily ψ = {S : Finset (Fin n) |
      ∃ T : Finset (Fin n), S = T.biUnion (fun x => blockOf ψ x)} := by
  ext S
  constructor
  · intro hS
    exact ⟨S, cutFamily_eq_biUnion_blockOf hS⟩
  · rintro ⟨T, rfl⟩
    exact isRankOneCut_biUnion_blockOf hψ T

/-! ### The finite family of blocks

`blocks ψ` collects the distinct blocks of the sites of the register, i.e. the
image of the map `x ↦ blockOf ψ x`. It is a partition of the register: every
member is nonempty, two members are equal or disjoint, and the union of all
members is everything.
-/

/-- **The finite family of blocks** of a state: the image of the map
`x ↦ blockOf ψ x` over all sites. -/
noncomputable def blocks {n : ℕ} (ψ : State n) : Finset (Finset (Fin n)) :=
  Finset.univ.image (blockOf ψ)

@[simp] lemma mem_blocks {n : ℕ} {ψ : State n} {B : Finset (Fin n)} :
    B ∈ blocks ψ ↔ ∃ x, blockOf ψ x = B := by
  classical
  simp [blocks]

/-- **Every block is nonempty**: it contains its own site. -/
theorem blocks_nonempty {n : ℕ} {ψ : State n} {B : Finset (Fin n)}
    (hB : B ∈ blocks ψ) : B.Nonempty := by
  obtain ⟨x, rfl⟩ := mem_blocks.mp hB
  exact ⟨x, mem_blockOf_self x⟩

/-- **Two blocks are either equal or disjoint**, in the packaged form over the
finite family `blocks ψ`. -/
theorem eq_or_disjoint_of_mem_blocks {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0)
    {B C : Finset (Fin n)} (hB : B ∈ blocks ψ) (hC : C ∈ blocks ψ) :
    B = C ∨ Disjoint B C := by
  obtain ⟨x, rfl⟩ := mem_blocks.mp hB
  obtain ⟨y, rfl⟩ := mem_blocks.mp hC
  exact blockOf_eq_or_disjoint hψ x y

/-- **The blocks cover the register**: the union of all blocks is `univ`, since
every site lies in its own block. -/
theorem blocks_biUnion_id {n : ℕ} (ψ : State n) :
    (blocks ψ).biUnion id = (Finset.univ : Finset (Fin n)) := by
  classical
  ext x
  constructor
  · intro _
    exact Finset.mem_univ x
  · intro _
    exact Finset.mem_biUnion.mpr
      ⟨blockOf ψ x, mem_blocks.mpr ⟨x, rfl⟩, mem_blockOf_self x⟩

/-! ### The Boolean algebra of unions of blocks

`blocksToCut` maps a finite family of blocks to the union of its members. The
results below say that the cut family is exactly the image of the power set of
`blocks ψ` under this map, so that the rank-one cuts of a nonzero state are
indexed by the subfamilies of the block partition.
-/

/-- **The union of a family of blocks.** -/
noncomputable def blocksToCut {n : ℕ} (T : Finset (Finset (Fin n))) :
    Finset (Fin n) :=
  T.biUnion id

lemma blocksToCut_def {n : ℕ} (T : Finset (Finset (Fin n))) :
    blocksToCut T = T.biUnion id := rfl

/-- The union of the image of a family of finsets is the union over the family;
in particular `blocksToCut (S.image (blockOf ψ)) = ⋃ x ∈ S, blockOf ψ x`. -/
lemma biUnion_image_id {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) : (s.image f).biUnion id = s.biUnion f := by
  classical
  ext b
  simp [Finset.mem_biUnion]

/-- **Every subfamily of blocks has a rank-one union**, by finite-union closure
(`isRankOneCut_biUnion`) applied to the blocks themselves. -/
theorem isRankOneCut_blocksToCut {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0)
    {T : Finset (Finset (Fin n))} (hT : T ⊆ blocks ψ) :
    IsRankOneCut ψ (blocksToCut T) := by
  classical
  refine isRankOneCut_biUnion hψ T id (fun B hB => ?_)
  obtain ⟨x, hx⟩ := mem_blocks.mp (hT hB)
  exact hx ▸ blockOf_mem_cutFamily hψ x

/-- **The cuts are exactly the unions of blocks**: a boundary set is a rank-one
cut iff it is the union of a subfamily of `blocks ψ`. -/
theorem mem_image_blocksToCut_iff {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0)
    {S : Finset (Fin n)} :
    S ∈ (blocks ψ).powerset.image blocksToCut ↔ IsRankOneCut ψ S := by
  classical
  constructor
  · intro h
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h
    exact isRankOneCut_blocksToCut hψ (Finset.mem_powerset.mp hT)
  · intro hS
    refine Finset.mem_image.mpr ⟨S.image (blockOf ψ), Finset.mem_powerset.mpr ?_, ?_⟩
    · intro B hB
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB
      exact mem_blocks.mpr ⟨x, rfl⟩
    · rw [blocksToCut_def, biUnion_image_id]
      exact (cutFamily_eq_biUnion_blockOf hS).symm

/-- **The cut family is the image of the power set of the blocks** under
`blocksToCut`. Together with `blocksToCut_injOn` this is the bijection between
the subfamilies of the block partition and the rank-one cuts. -/
theorem cutFamily_eq_image_blocksToCut {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) :
    cutFamily ψ = blocksToCut '' ((blocks ψ).powerset : Set (Finset (Finset (Fin n)))) := by
  classical
  have hcoe : ∀ S : Finset (Fin n),
      (S ∈ blocksToCut '' ((blocks ψ).powerset : Set (Finset (Finset (Fin n)))))
        ↔ S ∈ (blocks ψ).powerset.image blocksToCut := by
    intro S
    simp [Set.mem_image, Finset.mem_image]
  ext S
  rw [mem_cutFamily, hcoe S, mem_image_blocksToCut_iff hψ]

/-- **`blocksToCut` is injective on the subfamilies of blocks**: two subfamilies
of the block partition with the same union coincide. The proof uses that a block
is nonempty (so it has a point `x`, which then lies in exactly one member of the
other subfamily) and that two blocks are equal or disjoint. -/
theorem blocksToCut_injOn {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) :
    Set.InjOn blocksToCut ((blocks ψ).powerset : Set (Finset (Finset (Fin n)))) := by
  classical
  intro T₁ hT₁ T₂ hT₂ hEq
  have hT₁' : T₁ ⊆ blocks ψ := Finset.mem_powerset.mp (by simpa using hT₁)
  have hT₂' : T₂ ⊆ blocks ψ := Finset.mem_powerset.mp (by simpa using hT₂)
  ext B
  constructor
  · intro hB
    have hBblocks : B ∈ blocks ψ := hT₁' hB
    obtain ⟨x, hxB⟩ := blocks_nonempty hBblocks
    have hx : x ∈ blocksToCut T₂ := by
      rw [← hEq, blocksToCut_def]
      exact Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩
    rw [blocksToCut_def] at hx
    obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
    rcases eq_or_disjoint_of_mem_blocks hψ hBblocks (hT₂' hC) with h | hd
    · rw [h]
      exact hC
    · exact absurd hxC (Finset.disjoint_left.mp hd hxB)
  · intro hB
    have hBblocks : B ∈ blocks ψ := hT₂' hB
    obtain ⟨x, hxB⟩ := blocks_nonempty hBblocks
    have hx : x ∈ blocksToCut T₁ := by
      rw [hEq, blocksToCut_def]
      exact Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩
    rw [blocksToCut_def] at hx
    obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
    rcases eq_or_disjoint_of_mem_blocks hψ hBblocks (hT₁' hC) with h | hd
    · rw [h]
      exact hC
    · exact absurd hxC (Finset.disjoint_left.mp hd hxB)

/-! ### The cardinality `|F| = 2 ^ b`

The bijection above turns into a count: if `b = (blocks ψ).card` is the number
of blocks, the cut family of a nonzero state has exactly `2 ^ b` members. The
set-level family `cutFamily ψ` is converted to a finite set with
`Finset.univ.filter`, the definition `cutFamilyFinset`.
-/

/-- The cut family of a state as a finite set of boundary sets, obtained from
the set-level `cutFamily ψ` by filtering the universal finite set. -/
noncomputable def cutFamilyFinset {n : ℕ} (ψ : State n) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun S => IsRankOneCut ψ S)

@[simp] lemma mem_cutFamilyFinset {n : ℕ} {ψ : State n} {S : Finset (Fin n)} :
    S ∈ cutFamilyFinset ψ ↔ IsRankOneCut ψ S := by
  classical
  simp [cutFamilyFinset]

/-- The finite cut family is the image of the power set of the blocks. -/
theorem cutFamilyFinset_eq_image_blocksToCut {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) :
    cutFamilyFinset ψ = (blocks ψ).powerset.image blocksToCut := by
  classical
  ext S
  rw [mem_cutFamilyFinset, mem_image_blocksToCut_iff hψ]

/-- The finite cut family coerces back to the set-level family `cutFamily ψ`. -/
theorem coe_cutFamilyFinset {n : ℕ} (ψ : State n) :
    ((cutFamilyFinset ψ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) = cutFamily ψ := by
  classical
  ext S
  rw [Finset.mem_coe, mem_cutFamilyFinset, mem_cutFamily]

/-- **P30-1(3): `|F| = 2 ^ b`.** The number of rank-one cuts of a nonzero state
is `2 ^ b`, where `b = (blocks ψ).card` is the number of blocks of the block
partition. -/
theorem card_cutFamilyFinset_eq_two_pow {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) :
    (cutFamilyFinset ψ).card = 2 ^ (blocks ψ).card := by
  classical
  rw [cutFamilyFinset_eq_image_blocksToCut hψ,
    Finset.card_image_of_injOn (blocksToCut_injOn hψ), Finset.card_powerset]

/-- **`|F| = 2 ^ b` for the set-level cut family**, in the form of its natural
cardinality `Set.ncard`. -/
theorem ncard_cutFamily_eq_two_pow {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) :
    (cutFamily ψ).ncard = 2 ^ (blocks ψ).card := by
  rw [← coe_cutFamilyFinset ψ, Set.ncard_coe_finset]
  exact card_cutFamilyFinset_eq_two_pow hψ

/-- **`|F| = 2 ^ b` for `Set.toFinset`.** The instance argument
`[Fintype ↥(cutFamily ψ)]` is what `Set.toFinset` asks for; it is produced
automatically in a `classical` context, so the hypothesis is not a mathematical
restriction. -/
theorem card_toFinset_cutFamily_eq_two_pow {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0)
    [Fintype ↥(cutFamily ψ)] :
    (cutFamily ψ).toFinset.card = 2 ^ (blocks ψ).card := by
  classical
  have h : (cutFamily ψ).toFinset = cutFamilyFinset ψ := by
    ext S
    rw [Set.mem_toFinset, mem_cutFamily, mem_cutFamilyFinset]
  rw [h, card_cutFamilyFinset_eq_two_pow hψ]

/-! ### Atoms of the cut family

P30-1(3) also asserts that the blocks are the **atoms** of the Boolean algebra of
rank-one cuts: no block can be strictly refined by another nonempty rank-one
cut, so the block decomposition is the finest decomposition of the register into
cuts. This section defines atoms, proves that the blocks are exactly the atoms,
and derives the uniqueness of the block decomposition.

The notion of atom used here is the minimality of a nonempty member of the cut
family with respect to inclusion:

`IsAtom ψ A ↔ A ∈ cutFamily ψ ∧ A.Nonempty ∧ ∀ B ∈ cutFamily ψ, B ⊆ A → B.Nonempty → B = A`.

`ψ ≠ 0` is needed throughout: for the zero state the cut family is empty, so
there are no atoms, while each block is the full cut.
-/

/-- **Atoms of the cut family**: a nonempty rank-one cut that has no proper
nonempty rank-one subcut. -/
def IsAtom {n : ℕ} (ψ : State n) (A : Finset (Fin n)) : Prop :=
  A ∈ cutFamily ψ ∧ A.Nonempty ∧
    ∀ B ∈ cutFamily ψ, B ⊆ A → B.Nonempty → B = A

/-- **The block-membership criterion.** Two blocks coincide exactly when each
site lies in the block of the other. The forward direction is the trivial
membership `y ∈ blockOf ψ y`; the backward direction combines the separation
lemma `mem_blockOf_of_mem_blockOf` with minimality of blocks among the cuts
through a site. -/
theorem blockOf_eq_iff {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) (x y : Fin n) :
    blockOf ψ x = blockOf ψ y ↔ y ∈ blockOf ψ x := by
  classical
  constructor
  · intro h
    rw [h]
    exact mem_blockOf_self y
  · intro hy
    have hxy : x ∈ blockOf ψ y := mem_blockOf_of_mem_blockOf hy (mem_blockOf_self y)
    refine Finset.Subset.antisymm ?_ ?_
    · exact blockOf_subset_of_mem_cutFamilyAt
        (mem_cutFamilyAt.mpr ⟨hxy, blockOf_mem_cutFamily hψ y⟩)
    · exact blockOf_subset_of_mem_cutFamilyAt
        (mem_cutFamilyAt.mpr ⟨hy, blockOf_mem_cutFamily hψ x⟩)

/-- **A nonempty rank-one cut inside a block is that block.** Equivalently, no
rank-one cut strictly refines a block: blocks are the minimal nonempty cuts. -/
theorem eq_blockOf_of_subset {n : ℕ} {ψ : State n} {x : Fin n}
    {S : Finset (Fin n)} (hS : S ∈ cutFamily ψ) (hne : S.Nonempty)
    (hsub : S ⊆ blockOf ψ x) : S = blockOf ψ x := by
  classical
  have hψ : ψ ≠ 0 := ne_zero_of_isRankOneCut (mem_cutFamily.mp hS)
  obtain ⟨y, hyS⟩ := hne
  have hbl : blockOf ψ x = blockOf ψ y :=
    (blockOf_eq_iff hψ x y).mpr (hsub hyS)
  have hsub' : blockOf ψ y ⊆ S := blockOf_subset_of_mem_cutFamily hyS hS
  exact Finset.Subset.antisymm hsub (by rw [hbl]; exact hsub')

/-- **P30-1(3): every block is an atom of the cut family.** A nonempty rank-one
cut `B` inside `blockOf ψ x` contains some site `y`; then `blockOf ψ y ⊆ B`, and
`y ∈ blockOf ψ x` forces `blockOf ψ y = blockOf ψ x`, so `B` is the whole
block. -/
theorem blockOf_isAtom {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) (x : Fin n) :
    IsAtom ψ (blockOf ψ x) := by
  classical
  refine ⟨blockOf_mem_cutFamily hψ x, ⟨x, mem_blockOf_self x⟩, ?_⟩
  intro B hB hBA hBne
  obtain ⟨y, hyB⟩ := hBne
  have h1 : blockOf ψ y ⊆ B := blockOf_subset_of_mem_cutFamily hyB hB
  have h2 : y ∈ blockOf ψ x := hBA hyB
  have h3 : blockOf ψ x = blockOf ψ y := (blockOf_eq_iff hψ x y).mpr h2
  exact Finset.Subset.antisymm hBA (by rw [h3]; exact h1)

/-- **Every atom of the cut family is a block.** An atom `A` is a nonempty
rank-one cut, so it contains a site `x`; minimality of `A` applied to the block
`blockOf ψ x ⊆ A` gives `A = blockOf ψ x`. -/
theorem mem_blocks_of_isAtom {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0)
    {A : Finset (Fin n)} (hA : IsAtom ψ A) : A ∈ blocks ψ := by
  classical
  obtain ⟨hAcut, hxA, hAmin⟩ := hA
  obtain ⟨x, hxA'⟩ := hxA
  have hsub : blockOf ψ x ⊆ A := blockOf_subset_of_mem_cutFamily hxA' hAcut
  have hbl : blockOf ψ x = A :=
    hAmin (blockOf ψ x) (blockOf_mem_cutFamily hψ x) hsub ⟨x, mem_blockOf_self x⟩
  exact mem_blocks.mpr ⟨x, hbl⟩

/-- **The atoms of the cut family are exactly the blocks.** -/
theorem isAtom_iff_mem_blocks {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0)
    {A : Finset (Fin n)} : IsAtom ψ A ↔ A ∈ blocks ψ := by
  constructor
  · exact mem_blocks_of_isAtom hψ
  · intro hA
    obtain ⟨x, rfl⟩ := mem_blocks.mp hA
    exact blockOf_isAtom hψ x

/-- **Generation by blocks, in subfamily form**: every rank-one cut is the union
of a subfamily of `blocks ψ`. This is the hypothesis `hgen` of
`eq_blocks_of_generates` instantiated at `P = blocks ψ`, so the hypotheses of the
uniqueness theorem are satisfiable. No nonzero-state hypothesis is needed: a cut
`S ∈ cutFamily ψ` already forces `ψ ≠ 0`, and the statement is vacuous
otherwise. -/
theorem exists_subset_blocks_biUnion {n : ℕ} {ψ : State n}
    {S : Finset (Fin n)} (hS : S ∈ cutFamily ψ) :
    ∃ T : Finset (Finset (Fin n)), T ⊆ blocks ψ ∧ S = T.biUnion id := by
  classical
  refine ⟨S.image (blockOf ψ), ?_, ?_⟩
  · intro B hB
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB
    exact mem_blocks.mpr ⟨x, rfl⟩
  · rw [biUnion_image_id]
    exact cutFamily_eq_biUnion_blockOf hS

/-- **Uniqueness of the block decomposition (P30-1(3)).** Let `P` be a family of
pairwise disjoint nonempty rank-one cuts of a nonzero state such that every
rank-one cut is a union of members of `P`. Then `P` is exactly the family of
blocks.

Indeed, such a member of `P` is itself an atom (any nonempty cut `C ⊆ B` is a
union of members of `P`, one of which must be `B` by disjointness), and the atoms
are the blocks (`isAtom_iff_mem_blocks`). Conversely, each block `B` is an atom
and equals a union of members of `P`, so one of those members must be `B`.

The hypotheses are non-vacuous: `P = blocks ψ` satisfies them, by
`blocks_nonempty`, `eq_or_disjoint_of_mem_blocks`, `blockOf_mem_cutFamily` and
`exists_subset_blocks_biUnion`. The converse closure condition ("unions of
members of `P` are cuts") is automatic from `hPF`, since the cut family is
closed under finite unions (`isRankOneCut_biUnion`). -/
theorem eq_blocks_of_generates {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0)
    {P : Finset (Finset (Fin n))}
    (hPne : ∀ B ∈ P, B.Nonempty)
    (hPF : ∀ B ∈ P, B ∈ cutFamily ψ)
    (hPdisj : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C)
    (hgen : ∀ S ∈ cutFamily ψ,
      ∃ T : Finset (Finset (Fin n)), T ⊆ P ∧ S = T.biUnion id) :
    P = blocks ψ := by
  classical
  have hPB : P ⊆ blocks ψ := by
    intro B hB
    -- every member of `P` is an atom
    refine mem_blocks_of_isAtom hψ ⟨hPF B hB, hPne B hB, ?_⟩
    intro C hC hCB hCne
    obtain ⟨y, hyC⟩ := hCne
    obtain ⟨T, hT, hCT⟩ := hgen C hC
    have hy : y ∈ T.biUnion id := by rw [← hCT]; exact hyC
    obtain ⟨D, hD, _hyD⟩ := Finset.mem_biUnion.mp hy
    have hDC : D ⊆ C := by
      intro z hz
      rw [hCT]
      exact Finset.mem_biUnion.mpr ⟨D, hD, hz⟩
    have hDB : D ⊆ B := fun z hz => hCB (hDC hz)
    rcases eq_or_ne D B with hDB' | hne
    · -- `D = B` gives `B ⊆ C`
      have hBC : B ⊆ C := by rw [← hDB']; exact hDC
      exact Finset.Subset.antisymm hCB hBC
    · -- disjointness would make the nonempty `D ⊆ B` empty
      exfalso
      have hDempty : D = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
        exact (Finset.disjoint_left.mp (hPdisj D (hT hD) B hB hne)) hz (hDB hz)
      exact (hPne D (hT hD)).ne_empty hDempty
  have hBP : blocks ψ ⊆ P := by
    intro B hB
    obtain ⟨x, rfl⟩ := mem_blocks.mp hB
    obtain ⟨T, hT, hBT⟩ := hgen (blockOf ψ x) (blockOf_mem_cutFamily hψ x)
    have hx : x ∈ T.biUnion id := by rw [← hBT]; exact mem_blockOf_self x
    obtain ⟨D, hD, _hxD⟩ := Finset.mem_biUnion.mp hx
    have hDB : D ⊆ blockOf ψ x := by
      intro z hz
      rw [hBT]
      exact Finset.mem_biUnion.mpr ⟨D, hD, hz⟩
    have hDeq : D = blockOf ψ x :=
      (blockOf_isAtom hψ x).2.2 D (hPF D (hT hD)) hDB (hPne D (hT hD))
    rw [← hDeq]
    exact hT hD
  exact Finset.Subset.antisymm hPB hBP

end

end QuantumComplexityTheory.Shallow2DBoundary
