import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.Frontier
import QuantumComplexityTheory.Shallow2DBoundary.FamilyProduct
import QuantumComplexityTheory.Shallow2DBoundary.RowPairDecomp
import QuantumComplexityTheory.Shallow2DBoundary.RowPairStrip
import QuantumComplexityTheory.Shallow2DBoundary.StripFactor
import QuantumComplexityTheory.Shallow2DBoundary.StripRank

/-!

# shallow-2d formalization: the square-grid specialization of the strip rank product (T9.19)

Source: `PAPER-STRUCTURED-v18.md` §9.21.2, theorem T9.19 (inventory row `T9.19`,
"方阵特化的条带归约"). For the standard depth-3 `H, V, H` layout with `V = V_pair`
the two-qubit gate graph falls apart along the row pairs `(2j, 2j+1)` into
disjoint `2 × s` strips `R_j`, `j = 0, …, ⌈s/2⌉ - 1`. For a product input with **no
gate crossing a strip** the prepared state factors as `|ψ⟩ = ⨂_j |ψ_j⟩`, hence for
**every** `S ⊆ [s²]`

`B_S = ⨂_j B_{S ∩ R_j}`, `rank(B_S) = ∏_j rank(B_{S ∩ R_j})`, and
`rank(B_S) = 1 ↔ ∀ j, rank(B_{S ∩ R_j}) = 1`.

T9.19 is a **specialization of T9.7**, not a new theorem: the proof is T9.7's
(`StripRank.cutRank_familyProductState_general`) and the source document says so
("证明即 v12 定理 T9.7；方阵只改参数"). What this file adds is only the
*instantiation* and the *numbering alignment*:

* `squareN s = s * s`, the qubit count of the `s × s` square;
* the two numberings: `squareStripEquiv s : Fin s × Fin s ≃ Fin (squareN s)` is
  Mathlib's row-major `finProdFinEquiv` (`(row, column) ↦ row * s + column`), and
  `gridVertexEquiv s : GridVertex s ≃ Fin (squareN s)` is the same map read on the
  grid vertices `GridVertex s = Fin s × Fin s` of `Frontier.lean`, which are ordered
  `(column, row)`. So the vertex `(w, h)` is the qubit `h * s + w`, and `q / s` is
  the row of the qubit `q`;
* the **square strips** `squareStrip s j = {q | q / s / 2 = j}` (i.e.
  `RowPairDecomp.gridStripRows s s j`), the index set `squareStripIndexSet s` and
  the family `squareStripFamily s = RowPairDecomp.gridStripFamily s s`, with the
  partition properties inherited from `RowPairDecomp.lean`;
* the **alignment lemma** `squareStrip_eq_image_strip`: under `gridVertexEquiv` the
  square strip `squareStrip s j` is the image of `Frontier.strip s j`, the grid row
  pair `{(w, h) | h / 2 = j}` — this is what makes the register-side strips of the
  formula literally the strips `R_j` of the source document;
* the sizes `squareStrip_card_full` (`2 * s` qubits for a full row pair) and
  `squareStrip_card_last` (`s` qubits for the last strip of an odd `s`), taken
  from `RowPairStrip.stripCells_card` / `stripCells_card_last` through the
  alignment lemma;
* the rank product `squareStrip_rank_product` for a circuit all of whose gates lie
  inside a square strip, its state-level form `squareStrip_familyProduct_rank`, the
  rank-one criterion `squareStrip_rank_one_iff`, the vertex-level form
  `squareStrip_rank_product_vertex` (with `S` a set of grid vertices and the product
  indexed by strip labels `j`), the same for the explicit `V_even` brickwork
  circuit `squareStrip_rank_product_evenCircuit`, and the literal instance
  `squareStrip_rank_product_abstractStrips` of T9.7 at `n = s * s`.

**What "specialization" does and does not mean here.** The formula of T9.19 is
about the *grid* strips `R_j` (two rows of `s` qubits each). `StripFactor`'s
abstract strips `stripRows n j = {q | q / 2 = j}` are pairs of *consecutive index
values*; under the square numbering they are horizontal pairs of adjacent qubits,
not row pairs. Hence the grid statement is not the literal `n = s * s` instance of
`StripRank.cutRank_stripProduct`: it is the same underlying theorem
`cutRank_familyProductState_general`, applied to the family of grid strips
`squareStripFamily s` that `RowPairDecomp.lean` already supplies. The literal
`stripFamily (s * s)` instance is also recorded
(`squareStrip_rank_product_abstractStrips`), and both are instances of the same
T9.7 lemma.

Not claimed here: the identification of the local factors with the states of the
individual strip sub-circuits (the factors are existential, as in T9.7), the
`2^{O(√n)}` decision bound C9.20 that T9.19 feeds, the graph-state rank formula
T9.24, the extrapolation counterexample T9.30, and anything about the alternative
`V_alt` layout. See `README.md` (阶段 2bs) for the precise residual list.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### The square register and its two numberings -/

/-- The number of qubits of the `s × s` square grid: `s * s`. -/
abbrev squareN (s : ℕ) : ℕ := s * s

/-- **The square numbering** `(row, column) ↦ row * s + column`: Mathlib's
row-major `finProdFinEquiv` at `m = n = s`. -/
def squareStripEquiv (s : ℕ) : Fin s × Fin s ≃ Fin (squareN s) :=
  finProdFinEquiv

/-- The index of the cell `(r, c)` of the row-major numbering. -/
@[simp] lemma squareStripEquiv_apply_val {s : ℕ} (r c : Fin s) :
    (squareStripEquiv s (r, c)).val = c.val + s * r.val := rfl

/-- **The numbering of the grid vertices.** `GridVertex s = Fin s × Fin s` is
ordered `(column, row)` in `Frontier.lean`; the vertex `(w, h)` is the qubit
`h * s + w`, i.e. `squareStripEquiv s (h, w)`. -/
def gridVertexEquiv (s : ℕ) : GridVertex s ≃ Fin (squareN s) :=
  (Equiv.prodComm (Fin s) (Fin s)).trans (squareStripEquiv s)

/-- The qubit index of the vertex `(w, h)`. -/
@[simp] lemma gridVertexEquiv_apply_val {s : ℕ} (v : GridVertex s) :
    (gridVertexEquiv s v).val = v.1.val + s * v.2.val := rfl

/-- The qubit index of the vertex `(w, h)`, in coordinates. -/
@[simp] lemma gridVertexEquiv_apply {s : ℕ} (w h : Fin s) :
    gridVertexEquiv s (w, h) = squareStripEquiv s (h, w) := rfl

/-! ### The square strips

The register `Fin (s * s)` carries the row-major numbering `q = row * s + column`,
so `q / s` is the row of `q` and `q / s / 2` is the row pair of `q`. The square
strips are exactly the row-pair strips of `RowPairDecomp.lean` at `W = H = s`.
-/

/-- **The `j`-th square strip**: the qubits whose row lies in the row pair
`{2j, 2j + 1}`. -/
abbrev squareStrip (s j : ℕ) : Finset (Fin (squareN s)) :=
  gridStripRows s s j

/-- Membership in a square strip. -/
@[simp] lemma mem_squareStrip {s j : ℕ} {q : Fin (squareN s)} :
    q ∈ squareStrip s j ↔ q.val / s / 2 = j := by
  simp [squareStrip, gridStripOf]

/-- The strip labels (row pairs) that occur in the square register. -/
abbrev squareStripIndexSet (s : ℕ) : Finset ℕ :=
  gridStripIndexSet s s

/-- Membership in the square strip index set. -/
@[simp] lemma mem_squareStripIndexSet {s j : ℕ} :
    j ∈ squareStripIndexSet s ↔ ∃ q : Fin (squareN s), q.val / s / 2 = j := by
  simp [squareStripIndexSet, gridStripIndexSet, gridStripOf]

/-- **The finite family of square strips.** -/
abbrev squareStripFamily (s : ℕ) : Finset (Finset (Fin (squareN s))) :=
  gridStripFamily s s

/-- The family is the image of the strip index set. -/
lemma squareStripFamily_eq_image (s : ℕ) :
    squareStripFamily s = (squareStripIndexSet s).image (squareStrip s) := rfl

/-- Membership in the square strip family. -/
@[simp] lemma mem_squareStripFamily {s : ℕ} {A : Finset (Fin (squareN s))} :
    A ∈ squareStripFamily s ↔ ∃ j ∈ squareStripIndexSet s, squareStrip s j = A :=
  mem_gridStripFamily

/-- Distinct square strips are disjoint. -/
lemma squareStripFamily_pairwiseDisjoint (s : ℕ) :
    ∀ A ∈ squareStripFamily s, ∀ B ∈ squareStripFamily s, A ≠ B → Disjoint A B :=
  gridStripFamily_pairwiseDisjoint

/-- The square strips cover the register. -/
lemma squareStripFamily_biUnion (s : ℕ) :
    (squareStripFamily s).biUnion id = Finset.univ :=
  gridStripFamily_biUnion

/-! ### Numbering alignment: the square strip is the grid row pair -/

/-- **Numbering alignment.** The qubit `gridVertexEquiv s v` lies in the square strip
`j` if and only if the vertex `v` lies in the grid strip `Frontier.strip s j`, i.e.
its row `h` satisfies `h / 2 = j`. This is the step where the row-major qubit
numbering is translated into the grid geometry. -/
lemma mem_squareStrip_iff_mem_strip {s j : ℕ} {v : GridVertex s} :
    gridVertexEquiv s v ∈ squareStrip s j ↔ v ∈ strip s j := by
  rw [mem_squareStrip, mem_strip, gridVertexEquiv_apply_val]
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_lt_zero _ v.1.isLt)
  have hdiv : (v.1.val + s * v.2.val) / s = v.2.val := by
    rw [Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt v.1.isLt, Nat.zero_add]
  rw [hdiv]

/-- **The square strip is the image of the grid row pair under the numbering.** -/
theorem squareStrip_eq_image_strip (s j : ℕ) :
    squareStrip s j = (strip s j).image (gridVertexEquiv s) := by
  classical
  ext q
  constructor
  · intro hq
    refine Finset.mem_image.mpr ⟨(gridVertexEquiv s).symm q, ?_, ?_⟩
    · rw [← mem_squareStrip_iff_mem_strip]
      rwa [Equiv.apply_symm_apply]
    · exact (gridVertexEquiv s).apply_symm_apply q
  · intro hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact mem_squareStrip_iff_mem_strip.mpr hv

/-- The square strips and the grid strips `RowPairStrip.stripCells` are the same
sets (both are "all columns times the row pair `{2j, 2j+1}`"). -/
lemma strip_eq_stripCells (s j : ℕ) : strip s j = stripCells s s j := by
  ext v
  rw [mem_strip, mem_stripCells]

/-- The cardinality of a square strip is the cardinality of the grid strip. -/
lemma squareStrip_card (s j : ℕ) : (squareStrip s j).card = (strip s j).card := by
  rw [squareStrip_eq_image_strip, Finset.card_image_of_injective _ (gridVertexEquiv s).injective]

/-- **A full square strip has `2 * s` qubits** (two rows of `s`). -/
lemma squareStrip_card_full {s j : ℕ} (hj : 2 * j + 1 < s) :
    (squareStrip s j).card = 2 * s := by
  rw [squareStrip_card, strip_eq_stripCells, stripCells_card hj]

/-- **The last strip of an odd square has `s` qubits** (a single row). -/
lemma squareStrip_card_last {s j : ℕ} (hj : s = 2 * j + 1) :
    (squareStrip s j).card = s := by
  rw [squareStrip_card, strip_eq_stripCells, stripCells_card_last hj]

/-- The strip labels of the square strip family are pairwise distinct: equal strips
carry equal labels. This lets the product over the family be written over the
labels `j`, as in the source document's `∏_j`. -/
lemma squareStrip_injOn (s : ℕ) :
    Set.InjOn (squareStrip s) (squareStripIndexSet s) := by
  intro j hj j' hj' hEq
  obtain ⟨q, hq⟩ := mem_squareStripIndexSet.mp hj
  have hqj : q ∈ squareStrip s j := mem_squareStrip.mpr hq
  have hqj' : q ∈ squareStrip s j' := hEq ▸ hqj
  rw [mem_squareStrip] at hqj'
  exact hq.symm.trans hqj'

/-! ### The rank product over the square strips

These are T9.7's rank product (`StripRank.cutRank_familyProductState_general`) at
the square strip family. -/

/-- A product of natural numbers is one if and only if every factor is one. -/
lemma nat_prod_eq_one_iff {ι : Type*} (P : Finset ι) (f : ι → ℕ) :
    (∏ A ∈ P, f A) = 1 ↔ ∀ A ∈ P, f A = 1 := by
  constructor
  · intro h A hA
    exact Nat.dvd_one.mp (h ▸ Finset.dvd_prod_of_mem f hA)
  · intro h
    exact Finset.prod_eq_one h

/-- **T9.19, state level**: the cut rank of a square-strip product state at **any**
`S` is the product of the local cut ranks of the strips. -/
theorem squareStrip_familyProduct_rank {s : ℕ}
    (Φ : (A : Finset (Fin (squareN s))) → (↥A → Bool) → ℂ)
    (S : Finset (Fin (squareN s))) :
    cutRank (familyProductState (squareStripFamily s) Φ) S =
      ∏ A ∈ squareStripFamily s, cutRankOn A (Φ A) (S ∩ A) :=
  cutRank_familyProductState_general (squareStripFamily s)
    (squareStripFamily_pairwiseDisjoint s) Φ S

/-- **T9.19, rank-one criterion**: the cut at `S` is a product cut exactly when every
strip's local cut is a product cut. -/
theorem squareStrip_rank_one_iff {s : ℕ}
    (Φ : (A : Finset (Fin (squareN s))) → (↥A → Bool) → ℂ)
    (S : Finset (Fin (squareN s))) :
    cutRank (familyProductState (squareStripFamily s) Φ) S = 1 ↔
      ∀ A ∈ squareStripFamily s, cutRankOn A (Φ A) (S ∩ A) = 1 := by
  rw [squareStrip_familyProduct_rank Φ S]
  exact nat_prod_eq_one_iff _ _

/-! ### The square strip theorem at the circuit level -/

/-- **T9.19, operator level**: a circuit all of whose gates lie in a square strip
sends the all-zero state to a square-strip product state. The hypothesis "no gate
crosses a strip" is the `∃ j, WithinGridStrip s s j g` form, the grid counterpart of
`StripFactor.exists_stripProductState_of_circuit`. -/
theorem squareStrip_productState_of_circuit {s : ℕ} (C : List (List (Gate (squareN s))))
    (hC : ∀ L ∈ C, ∀ g ∈ L, ∃ j : ℕ, WithinGridStrip s s j g) :
    ∃ Φ : (A : Finset (Fin (squareN s))) → (↥A → Bool) → ℂ,
      applyCircuit C (allZeroState (squareN s)) = familyProductState (squareStripFamily s) Φ := by
  classical
  have hfam : ∀ L ∈ C, ∀ g ∈ L, ∃ A : ↥(squareStripFamily s),
      GateWithin (A : Finset (Fin (squareN s))) g := by
    intro L hL g hg
    obtain ⟨j, hj⟩ := hC L hL g hg
    exact exists_gridStrip_of_withinGridStrip g hj
  obtain ⟨φ, hφ⟩ := exists_blockProduct_applyCircuit
    (P := squareStripFamily s) (squareStripFamily_pairwiseDisjoint s)
    (fun A : ↥(squareStripFamily s) => allZeroFactor (A : Finset (Fin (squareN s)))) C hfam
  refine ⟨fun A a => if h : A ∈ squareStripFamily s then φ ⟨A, h⟩ a else 0, ?_⟩
  rw [blockState_allZero (squareStripFamily_biUnion s), hφ]
  exact (familyProductState_dite_eq_blockProduct (squareStripFamily s) φ).symm

/-- **T9.19**: for a circuit without gates crossing a square strip, the cut rank at
**any** `S` is the product of the local cut ranks of the strips,
`rank(B_S) = ∏_j rank(B_{S ∩ R_j})`. -/
theorem squareStrip_rank_product {s : ℕ} (C : List (List (Gate (squareN s))))
    (hC : ∀ L ∈ C, ∀ g ∈ L, ∃ j : ℕ, WithinGridStrip s s j g)
    (S : Finset (Fin (squareN s))) :
    ∃ Φ : (A : Finset (Fin (squareN s))) → (↥A → Bool) → ℂ,
      cutRank (applyCircuit C (allZeroState (squareN s))) S =
        ∏ A ∈ squareStripFamily s, cutRankOn A (Φ A) (S ∩ A) := by
  obtain ⟨Φ, hΦ⟩ := squareStrip_productState_of_circuit C hC
  exact ⟨Φ, by rw [hΦ, squareStrip_familyProduct_rank Φ S]⟩

/-- **T9.19 for the standard depth-3 `H, V, H` layout.** `RowPairDecomp.evenCircuit`
is the brickwork circuit with arbitrary single-qubit layers around the horizontal
`M1`, the row-pair vertical `V = V_pair` and the horizontal `M3` layers; its gates
never cross a row pair, so the rank product holds for every `S`. -/
theorem squareStrip_rank_product_evenCircuit {s : ℕ}
    (L₁ L₂ L₃ L₄ : List (Gate (squareN s)))
    (h₁ : IsOneQubitLayer L₁) (h₂ : IsOneQubitLayer L₂)
    (h₃ : IsOneQubitLayer L₃) (h₄ : IsOneQubitLayer L₄)
    (S : Finset (Fin (squareN s))) :
    ∃ Φ : (A : Finset (Fin (squareN s))) → (↥A → Bool) → ℂ,
      cutRank (applyCircuit (evenCircuit s s L₁ L₂ L₃ L₄) (allZeroState (squareN s))) S =
        ∏ A ∈ squareStripFamily s, cutRankOn A (Φ A) (S ∩ A) := by
  obtain ⟨Φ, hΦ⟩ := evenState_eq_familyProduct s s L₁ L₂ L₃ L₄ h₁ h₂ h₃ h₄
  exact ⟨Φ, by rw [hΦ, squareStrip_familyProduct_rank Φ S]⟩

/-! ### The same statement for an arbitrary set of grid vertices

The source document quantifies over `S ⊆ [s²]` read as a set of grid cells. Below,
`S : Finset (GridVertex s)` is such a set and its qubit set is
`S.image (gridVertexEquiv s)`; the product is indexed by the strip labels `j`, and
the local cut of strip `j` is taken at `S ∩ R_j`, transported to the qubits by the
numbering. -/

/-- **Cut sets transport along the numbering**: the part of the qubit set of `S` in
the square strip `j` is the image of `S ∩ R_j`. -/
lemma image_inter_squareStrip (s : ℕ) (S : Finset (GridVertex s)) (j : ℕ) :
    (S.image (gridVertexEquiv s)) ∩ squareStrip s j =
      (S ∩ strip s j).image (gridVertexEquiv s) := by
  classical
  ext q
  constructor
  · intro hq
    obtain ⟨hqS, hqs⟩ := Finset.mem_inter.mp hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hqS
    exact Finset.mem_image.mpr
      ⟨v, Finset.mem_inter.mpr ⟨hv, mem_squareStrip_iff_mem_strip.mp hqs⟩, rfl⟩
  · intro hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨v, (Finset.mem_inter.mp hv).1, rfl⟩,
        mem_squareStrip_iff_mem_strip.mpr (Finset.mem_inter.mp hv).2⟩

/-- **T9.19 for an arbitrary vertex set `S`**, with the product written over the
strip labels `j = 0, …, ⌈s/2⌉ - 1` as in the source document. -/
theorem squareStrip_rank_product_vertex {s : ℕ} (C : List (List (Gate (squareN s))))
    (hC : ∀ L ∈ C, ∀ g ∈ L, ∃ j : ℕ, WithinGridStrip s s j g)
    (S : Finset (GridVertex s)) :
    ∃ Φ : (A : Finset (Fin (squareN s))) → (↥A → Bool) → ℂ,
      cutRank (applyCircuit C (allZeroState (squareN s))) (S.image (gridVertexEquiv s)) =
        ∏ j ∈ squareStripIndexSet s,
          cutRankOn (squareStrip s j) (Φ (squareStrip s j))
            ((S ∩ strip s j).image (gridVertexEquiv s)) := by
  obtain ⟨Φ, hΦ⟩ := squareStrip_rank_product C hC (S.image (gridVertexEquiv s))
  refine ⟨Φ, ?_⟩
  rw [hΦ, squareStripFamily_eq_image,
    Finset.prod_image (f := fun A => cutRankOn A (Φ A) ((S.image (gridVertexEquiv s)) ∩ A))
      (g := squareStrip s) (squareStrip_injOn s)]
  exact Finset.prod_congr rfl (fun j _ => by rw [image_inter_squareStrip])

/-! ### The literal T9.7 instance at `n = s * s`

For comparison with the grid statement: T9.7's abstract strips
`StripFactor.stripFamily (s * s)` (pairs `{2j, 2j + 1}` of *consecutive qubit
indices*) give the same product formula with `n = squareN s`. Under the square
numbering these blocks are horizontal pairs of adjacent qubits, not the grid row
pairs, so this is the literal specialization of T9.7 rather than the geometric
statement above. -/

/-- **T9.7 at `n = s * s`**: the abstract strip rank product on the square register. -/
theorem squareStrip_rank_product_abstractStrips {s : ℕ} (C : List (List (Gate (squareN s))))
    (hC : ∀ L ∈ C, ∀ g ∈ L, ∃ j : ℕ, WithinStrip j g)
    (S : Finset (Fin (squareN s))) :
    ∃ Φ : (A : Finset (Fin (squareN s))) → (↥A → Bool) → ℂ,
      cutRank (applyCircuit C (allZeroState (squareN s))) S =
        ∏ A ∈ stripFamily (squareN s), cutRankOn A (Φ A) (S ∩ A) :=
  exists_cutRank_stripProduct_of_circuit C hC S

/-! ### Sanity checks on small squares

The row-major numbering of the `4 × 4` square has strips `{0, …, 7}` and
`{8, …, 15}` (two strips of `8 = 2 * 4` qubits), and the `3 × 3` square has the full
strip `{0, …, 5}` and the one-row strip `{6, 7, 8}`. -/

example : squareStrip 4 0 = {0, 1, 2, 3, 4, 5, 6, 7} := by decide

example : (squareStrip 4 1).card = 8 := by decide

example : squareStripIndexSet 4 = {0, 1} := by decide

example : squareStrip 3 1 = {6, 7, 8} := by decide

example : (squareStrip 3 1).card = 3 := by decide

end

end QuantumComplexityTheory.Shallow2DBoundary
