/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.Block

set_option autoImplicit false

/-!

# shallow-2d formalization: P9.106a, deciding `rank1` is computing the blocks

Source: the research draft,
corollary P9.106a (inventory line `P9.106a`, source doc P30-1a), which follows
P30-1(3) (paper theorem P9.105):

> **Corollary P9.106a.** Fixing the circuit, "decide `rank1` for all `S`" and
> "compute the unique finest block decomposition `{A_j}`" are equivalent: the
> answer for each `S` is read off once from the block decomposition, and
> conversely intersecting the rank-one cuts through `x` recovers the block of
> `x`.

`Block.lean` already proves all the mathematical ingredients for a nonzero
state: the cut family is the family of unions of blocks
(`cutFamily_eq_image_blocksToCut`, `mem_image_blocksToCut_iff`), the blocks are
exactly the atoms of the cut family (`isAtom_iff_mem_blocks`), any generating
family of pairwise disjoint nonempty cuts is the family of blocks
(`eq_blocks_of_generates`), and `|F| = 2^b` (`ncard_cutFamily_eq_two_pow`).
This file states the equivalence those lemmas amount to, without reproving any
of them:

* `BlockDecomp ψ := blocks ψ` is the (unique finest) block decomposition, and
  `BlockDecomp_def` exposes it as `blocks ψ`;
* **decisions from the decomposition** (`mem_BlockDecomp_of_isRankOneCut`,
  `mem_cutFamily_iff_exists_block_decomp`): a boundary set is a rank-one cut iff
  it is the union of a subfamily of `BlockDecomp ψ`;
* **the decomposition as unions** (`cutFamily_eq_unions_of_blocks`): the cut
  family is exactly `{⋃ T | T ⊆ BlockDecomp ψ}`, the set-level form of the same
  statement;
* **the decomposition from the decisions** (`blockOf_congr`, `blocks_congr`):
  the block of a site, and hence the whole block decomposition, is a function of
  the rank-one cut family alone;
* **the decomposition as atoms** (`blocks_eq_atoms`,
  `blocks_eq_setOf_minimal_nonempty_cuts`): the blocks are the nonempty cuts with
  no proper nonempty subcut, i.e. exactly the minimal elements of `F \ {∅}`;
* **the count** (`ncard_BlockDecomp_eq_two_pow`): `|F| = 2 ^ #blocks`;
* **the packaged equivalence**
  (`decide_all_cuts_iff_block_decomposition`): deciding `cutRank = 1` for every
  `S`, writing `F` as the unions of the blocks, the uniqueness of any generating
  family of disjoint nonempty cuts, and the count `|F| = 2^b`, in one theorem.

**Boundary.** This is an equivalence at the level of *sets and structures*, not
an algorithmic equivalence with a cost model: the file says nothing about the
cost of listing all `2^n` cuts, nor about the cost of computing the blocks from
the circuit, and proves no complexity statement. The paper's "fixing the
circuit" is represented only by fixing the state `ψ` (the map from a circuit to
its output state is not formalized here). The uniqueness statement is the one of
`eq_blocks_of_generates`, phrased for families of pairwise disjoint nonempty
rank-one cuts generating `cutFamily ψ` under finite unions; it is not a claim
about arbitrary generating families, nor about the tensor decomposition
`ψ = ⨂_j ψ_{A_j}` of the state along the blocks, which is not formalized in
`Block.lean` either. The nonzero hypothesis `ψ ≠ 0` is needed throughout: for the
zero state the cut family is empty and every site block is the full cut.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### The block decomposition

`blocks ψ` is the finite family of distinct site blocks of `Block.lean`. This
file introduces the descriptive name `BlockDecomp` for it and records the
membership interface; no new mathematics is hidden in the definition.
-/

/-- **The block decomposition of a state**: the finite family of its site blocks.
This is definitionally `blocks ψ`; see `BlockDecomp_def`. -/
def BlockDecomp {n : ℕ} (ψ : State n) : Finset (Finset (Fin n)) :=
  blocks ψ

/-- `BlockDecomp ψ` is the family `blocks ψ` of site blocks. -/
theorem BlockDecomp_def {n : ℕ} (ψ : State n) : BlockDecomp ψ = blocks ψ :=
  rfl

@[simp] lemma mem_BlockDecomp {n : ℕ} {ψ : State n} {B : Finset (Fin n)} :
    B ∈ BlockDecomp ψ ↔ B ∈ blocks ψ :=
  Iff.rfl

/-! ### Deciding `rank1` from the block decomposition

Knowing the blocks is enough to answer the `rank1` question for every boundary
set: the rank-one cuts are exactly the unions of subfamilies of blocks.
-/

/-- **The decision is read off from the blocks.** A boundary set is a rank-one
cut exactly when it is the union of a subfamily of `BlockDecomp ψ`. This is the
"decomposition ⇒ all decisions" half of P9.106a, a restatement of
`mem_image_blocksToCut_iff`. -/
theorem mem_cutFamily_iff_exists_block_decomp {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0)
    {S : Finset (Fin n)} :
    S ∈ cutFamily ψ ↔
      ∃ T : Finset (Finset (Fin n)), T ⊆ BlockDecomp ψ ∧ S = blocksToCut T := by
  rw [mem_cutFamily, ← mem_image_blocksToCut_iff hψ, Finset.mem_image]
  constructor
  · rintro ⟨T, hT, hTS⟩
    exact ⟨T, by simpa [BlockDecomp_def] using Finset.mem_powerset.mp hT, hTS.symm⟩
  · rintro ⟨T, hT, hST⟩
    exact ⟨T, Finset.mem_powerset.mpr (by simpa [BlockDecomp_def] using hT), hST.symm⟩

/-- `IsRankOneCut` form of `mem_cutFamily_iff_exists_block_decomp`. -/
theorem isRankOneCut_iff_exists_block_decomp {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0)
    {S : Finset (Fin n)} :
    IsRankOneCut ψ S ↔
      ∃ T : Finset (Finset (Fin n)), T ⊆ BlockDecomp ψ ∧ S = blocksToCut T :=
  mem_cutFamily_iff_exists_block_decomp hψ

/-- **The cut family is exactly the family of unions of subfamilies of blocks.**
This is P9.106a's `F = {块的并}` in set form: the set-level union `⋃ T` of a
finite family of blocks `T ⊆ BlockDecomp ψ`, written as a set of sites, matches
the finset union `blocksToCut T`. -/
theorem cutFamily_eq_unions_of_blocks {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) :
    cutFamily ψ = {S : Finset (Fin n) |
      ∃ T : Finset (Finset (Fin n)), T ⊆ BlockDecomp ψ ∧
        (S : Set (Fin n)) = ⋃ B ∈ T, (B : Set (Fin n))} := by
  classical
  ext S
  rw [mem_cutFamily_iff_exists_block_decomp hψ]
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T, hT, by simp [blocksToCut_def]⟩
  · rintro ⟨T, hT, hS⟩
    refine ⟨T, hT, ?_⟩
    have hcoe : (S : Set (Fin n)) = (blocksToCut T : Set (Fin n)) := by
      rw [hS]
      simp [blocksToCut_def]
    exact Finset.coe_injective hcoe

/-! ### Recovering the block decomposition from the decisions

Conversely, the block decomposition is determined by the rank-one cut family.
`blockOf ψ x` is by definition the intersection of the cut family at `x`, so two
states with the same rank-one cut family have the same site blocks and hence the
same block decomposition. This is P9.106a's "intersecting the cut family
recovers the block", in the precise form available without reproving
`Block.lean`.
-/

/-- The cuts through a site only depend on the cut family. -/
theorem cutFamilyAt_congr {n : ℕ} {ψ φ : State n}
    (h : cutFamily ψ = cutFamily φ) (x : Fin n) :
    cutFamilyAt ψ x = cutFamilyAt φ x := by
  classical
  simp only [cutFamilyAt, h]

/-- **The block of a site is a function of the cut family alone.** -/
theorem blockOf_congr {n : ℕ} {ψ φ : State n}
    (h : cutFamily ψ = cutFamily φ) (x : Fin n) :
    blockOf ψ x = blockOf φ x := by
  simp only [blockOf_def, cutFamilyAt_congr h x]

/-- **The block decomposition is a function of the cut family alone**: two states
with the same rank-one cut family have the same blocks. This is the
"decisions ⇒ decomposition" half of P9.106a. -/
theorem blocks_congr {n : ℕ} {ψ φ : State n}
    (h : cutFamily ψ = cutFamily φ) : blocks ψ = blocks φ := by
  have hfun : blockOf ψ = blockOf φ := funext (blockOf_congr h)
  unfold blocks
  rw [hfun]

/-- `BlockDecomp` version of `blocks_congr`. -/
theorem BlockDecomp_congr {n : ℕ} {ψ φ : State n}
    (h : cutFamily ψ = cutFamily φ) : BlockDecomp ψ = BlockDecomp φ :=
  blocks_congr h

/-! ### The blocks as the minimal nonempty cuts

The block decomposition is also the atom decomposition of the cut family: the
blocks are exactly the nonempty cuts admitting no proper nonempty subcut.
-/

/-- **The blocks are exactly the atoms of the cut family** (P30-1(3)), in the
`IsAtom` packaging of `Block.lean`. -/
theorem blocks_eq_atoms {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) :
    (blocks ψ : Set (Finset (Fin n))) = {A | IsAtom ψ A} := by
  ext A
  simp [isAtom_iff_mem_blocks hψ]

/-- **The blocks are the minimal nonempty cuts**: `A` is a block iff `A ≠ ∅`,
`A` is a rank-one cut, and every rank-one subcut of `A` is `∅` or `A` itself.
This is the raw form of the atom statement used in the paper's proof of
P9.106a. -/
theorem blocks_eq_setOf_minimal_nonempty_cuts {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) :
    (blocks ψ : Set (Finset (Fin n))) =
      {A : Finset (Fin n) | A ≠ ∅ ∧ A ∈ cutFamily ψ ∧
        ∀ B ∈ cutFamily ψ, B ⊆ A → B = ∅ ∨ B = A} := by
  classical
  rw [blocks_eq_atoms hψ]
  ext A
  constructor
  · rintro ⟨hAcut, hAne, hAmin⟩
    refine ⟨hAne.ne_empty, hAcut, ?_⟩
    intro B hB hBA
    by_cases hB0 : B = ∅
    · exact Or.inl hB0
    · exact Or.inr (hAmin B hB hBA (Finset.nonempty_iff_ne_empty.mpr hB0))
  · rintro ⟨hA0, hAcut, hAmin⟩
    refine ⟨hAcut, Finset.nonempty_iff_ne_empty.mpr hA0, ?_⟩
    intro B hB hBA hBne
    rcases hAmin B hB hBA with hB0 | hBA'
    · exact absurd hB0 hBne.ne_empty
    · exact hBA'

/-! ### The count `|F| = 2 ^ b`

The number of rank-one cuts is `2` to the number of blocks. This is
`ncard_cutFamily_eq_two_pow` of `Block.lean`, restated for `BlockDecomp`.
-/

/-- **P30-1(3): `|F| = 2 ^ b`** with `b = #BlockDecomp ψ`. -/
theorem ncard_BlockDecomp_eq_two_pow {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) :
    (cutFamily ψ).ncard = 2 ^ (BlockDecomp ψ).card := by
  simpa [BlockDecomp_def] using ncard_cutFamily_eq_two_pow hψ

/-- The finite-cardinality form of `|F| = 2 ^ b` for `BlockDecomp`. -/
theorem card_cutFamilyFinset_eq_two_pow_blockDecomp {n : ℕ} {ψ : State n}
    (hψ : ψ ≠ 0) :
    (cutFamilyFinset ψ).card = 2 ^ (BlockDecomp ψ).card := by
  simpa [BlockDecomp_def] using card_cutFamilyFinset_eq_two_pow hψ

/-! ### The packaged equivalence (P9.106a)

Deciding `rank1` for every boundary set, writing the cut family as the unions of
the blocks, the uniqueness of a generating family of pairwise disjoint nonempty
cuts, and the count `|F| = 2^b`, collected in one statement.
-/

/-- **Corollary P9.106a, packaged.** For a nonzero state `ψ`:

1. for every boundary set `S`, `cutRank ψ S = 1` iff `S ∈ cutFamily ψ` (the
   question being decided);
2. `cutFamily ψ` is the image of the power set of `BlockDecomp ψ = blocks ψ`
   under `blocksToCut` (every decision is read off from the decomposition);
3. any family `P` of pairwise disjoint nonempty rank-one cuts whose unions
   generate the whole cut family is exactly `blocks ψ` (uniqueness, so the
   decomposition is determined by the decisions);
4. `|cutFamily ψ| = 2 ^ #blocks`.

The conjunction is a statement about sets and structures, not about algorithms
or their cost; see the module docstring for the precise boundary. -/
theorem decide_all_cuts_iff_block_decomposition {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) :
    (∀ S : Finset (Fin n), cutRank ψ S = 1 ↔ S ∈ cutFamily ψ) ∧
    cutFamily ψ =
      blocksToCut '' ((blocks ψ).powerset : Set (Finset (Finset (Fin n)))) ∧
    (∀ P : Finset (Finset (Fin n)),
      (∀ B ∈ P, B.Nonempty) →
      (∀ B ∈ P, B ∈ cutFamily ψ) →
      (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) →
      (∀ S ∈ cutFamily ψ,
        ∃ T : Finset (Finset (Fin n)), T ⊆ P ∧ S = blocksToCut T) →
      P = blocks ψ) ∧
    (cutFamily ψ).ncard = 2 ^ (blocks ψ).card := by
  refine ⟨fun S => ?_, cutFamily_eq_image_blocksToCut hψ, ?_,
    ncard_cutFamily_eq_two_pow hψ⟩
  · rw [mem_cutFamily]
    rfl
  · intro P hPne hPF hPdisj hgen
    exact eq_blocks_of_generates hψ hPne hPF hPdisj hgen

end

end QuantumComplexityTheory.Shallow2DBoundary
