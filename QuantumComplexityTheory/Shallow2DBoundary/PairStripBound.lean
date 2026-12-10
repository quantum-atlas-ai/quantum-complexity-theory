import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.FamilyProduct
import QuantumComplexityTheory.Shallow2DBoundary.Rank
import QuantumComplexityTheory.Shallow2DBoundary.StripFactor
import QuantumComplexityTheory.Shallow2DBoundary.StripRank
import QuantumComplexityTheory.Shallow2DBoundary.TensorWitness
import QuantumComplexityTheory.Shallow2DBoundary.MultiBlockProduct
import QuantumComplexityTheory.Shallow2DBoundary.MultiBlockTxBound
import QuantumComplexityTheory.Shallow2DBoundary.RowPairDecomposition
import QuantumComplexityTheory.Shallow2DBoundary.RowPairDecomp

set_option autoImplicit false

/-!

# shallow-2d formalization: the pair-strip bound `t_×(S) ≤ 2W` (P9.140)

Source: `PAPER-STRUCTURED-v20.md` §9.18, inventory row `P9.140`: for the standard
depth-three `H, V, H` brickwork with `V = V_pair` on a `W × H` open-boundary grid,
the two-qubit gate graph is the disjoint union of the `⌈H/2⌉` row-pair strips
`R_j = {2j, 2j+1} × [W]`, and the last strip of an odd `H` is `{H-1} × [W]`.
The prepared state therefore factorizes over these strips, so for **every** cut
`S` with `cutRank ψ S ≥ 2` the tensor witness obeys

`t_×(S) ≤ 2W`,

which is `O(log n)` when `W = O(log n)`.

The pieces used here already exist:

* `StripFactor.stripFamily` / `StripFactor.stripRows`: the abstract partition of a
  register `Fin n` into the consecutive pairs `{2j, 2j+1}`, with the membership
  criterion `q.val / 2 = j`;
* `RowPairDecomp.gridStripFamily` / `gridStripRows`: the row-pair partition of the
  row-major `W × H` register `Fin (W * H)`, whose strips have `2 * W` qubits
  (`2 * W` full, `W` for the last strip of an odd `H`);
* `StripFactor.blockState_allZero`: the all-zero state is the block product of its
  restrictions to a covering family (this is the "input is already a block product"
  step: every block is in its own all-zero state);
* `RowPairDecomposition.brickworkHVH_blockProduct` (and its existential form
  `StripFactor.exists_blockProduct_applyCircuit`): a circuit whose gates stay inside
  the blocks maps block product states to block product states;
* `MultiBlockTxBound.tx_le_max_block_indexed`: for a product state over pairwise
  disjoint blocks covering the register, `2 ≤ cutRank → t_× ≤ max_j |R_j|`.

What this file adds is the *assembly*: the explicit reindexing of a family product
state to an `indexedProductState` over `Fin (card P)` (the shape
`tx_le_max_block_indexed` wants), the consequent block-size form of the tensor
witness bound, the size bounds for the abstract and the grid strip families, and the
two `t_× ≤ 2W` theorems — one for the abstract `brickworkHVH` circuit with an
abstract strip-local edge list, and one for the explicit `V_even` brickwork circuit
`RowPairDecomp.evenCircuit` on the `W × H` grid.

Scope. The bound is on `TensorWitness.tx`, the tensor witness of the *definition
layer*; it is not a statement about MPS bond dimension, about `δ_*`, or about the
shallow-2d question as a whole. Nothing here constructs the strip-local unitaries:
the local factors are existential (or input) throughout.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### Sizes of the abstract strips `{2j, 2j+1}`

A strip of `StripFactor.stripFamily n` is the set of qubits `q` with `q / 2 = j`,
i.e. a subset of the two indices `2j` and `2j + 1`. -/

/-- The union bound for the abstract strip: it is contained in the two
single-index sets `{2j}` and `{2j+1}`. -/
lemma stripRows_subset_two {n j : ℕ} :
    stripRows n j ⊆
      ((Finset.univ.filter (fun q : Fin n => q.val = 2 * j)) ∪
        (Finset.univ.filter (fun q : Fin n => q.val = 2 * j + 1))) := by
  intro q hq
  rw [mem_stripRows] at hq
  have hdm := Nat.div_add_mod q.val 2
  rcases Nat.mod_two_eq_zero_or_one q.val with h | h
  · refine Finset.mem_union_left _ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h, Nat.add_zero] at hdm
    omega
  · refine Finset.mem_union_right _ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h] at hdm
    omega

/-- A set of qubit indices with a prescribed value contains at most one qubit. -/
lemma filter_val_card_le_one {n c : ℕ} :
    (Finset.univ.filter (fun q : Fin n => q.val = c)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact Fin.ext (by omega)

/-- **An abstract strip has at most two qubits.** -/
lemma stripRows_card_le_two (n j : ℕ) : (stripRows n j).card ≤ 2 := by
  refine le_trans (Finset.card_le_card stripRows_subset_two) ?_
  refine le_trans (Finset.card_union_le _ _) ?_
  have h1 := filter_val_card_le_one (n := n) (c := 2 * j)
  have h2 := filter_val_card_le_one (n := n) (c := 2 * j + 1)
  omega

/-- **Every member of the abstract strip family has at most two qubits.** -/
lemma stripFamily_card_le_two {n : ℕ} {A : Finset (Fin n)} (hA : A ∈ stripFamily n) :
    A.card ≤ 2 := by
  obtain ⟨j, -, rfl⟩ := mem_stripFamily.mp hA
  exact stripRows_card_le_two n j

/-- **Every member of the abstract strip family has at most `2 * W` qubits**, for the
register `Fin (W * H)` of a `W × H` grid. This is the requested form
`stripFamily_le_two_mul`; note that for `W = 0` the register is empty and the strip
family is empty, so the statement holds vacuously. -/
theorem stripFamily_le_two_mul {W H : ℕ} (P : ↥(stripFamily (W * H))) :
    (P : Finset (Fin (W * H))).card ≤ 2 * W := by
  rcases Nat.eq_zero_or_pos W with h0 | hW
  · -- `W = 0`: the register is `Fin 0`, hence the strip family is empty.
    subst h0
    exfalso
    have hempty : stripFamily (0 * H) = ∅ := by
      simp [stripFamily, stripIndexSet]
    have hmem : P.1 ∈ (∅ : Finset (Finset (Fin (0 * H)))) := by
      rw [← hempty]
      exact P.2
    exact Finset.notMem_empty P.1 hmem
  · have h2 := stripFamily_card_le_two P.2
    omega

/-! ### Sizes of the grid strips `R_j = {2j, 2j+1} × [W]`

On the row-major register `Fin (W * H)` the strip `j` collects the qubits with
`q / W / 2 = j`, i.e. the rows `2j` and `2j + 1`. Each row contributes at most `W`
qubits. -/

/-- The row `r` of the row-major `W × H` register: the qubits `q` with `q / W = r`. -/
def gridRow (W H r : ℕ) : Finset (Fin (W * H)) :=
  Finset.univ.filter (fun q => q.val / W = r)

/-- Membership in a grid row. -/
@[simp] lemma mem_gridRow {W H r : ℕ} {q : Fin (W * H)} :
    q ∈ gridRow W H r ↔ q.val / W = r := by
  simp [gridRow]

/-- A strip index gives the row-pair condition `q / W = 2j` or `q / W = 2j + 1`. -/
lemma gridStripRows_subset_rows {W H j : ℕ} :
    gridStripRows W H j ⊆ gridRow W H (2 * j) ∪ gridRow W H (2 * j + 1) := by
  intro q hq
  have h : q.val / W / 2 = j := mem_gridStripRows.mp hq
  have hdm := Nat.div_add_mod (q.val / W) 2
  rcases Nat.mod_two_eq_zero_or_one (q.val / W) with h0 | h1
  · refine Finset.mem_union_left _ ?_
    simp only [mem_gridRow]
    rw [h0, Nat.add_zero] at hdm
    omega
  · refine Finset.mem_union_right _ ?_
    simp only [mem_gridRow]
    rw [h1] at hdm
    omega

/-- **A grid row has at most `W` qubits.** The column `q % W` is injective on it,
because a row is determined up to the remainder modulo `W`. -/
lemma gridRow_card_le (W H r : ℕ) (hW : 0 < W) : (gridRow W H r).card ≤ W := by
  rw [← Fintype.card_coe (gridRow W H r)]
  have h := Fintype.card_le_of_injective
    (fun q : ↥(gridRow W H r) => (⟨q.1.val % W, Nat.mod_lt _ hW⟩ : Fin W)) (by
      intro a b hab
      have hav : a.1.val / W = r := mem_gridRow.mp a.2
      have hbv : b.1.val / W = r := mem_gridRow.mp b.2
      have hab' : a.1.val % W = b.1.val % W := congrArg Fin.val hab
      have ha := Nat.div_add_mod a.1.val W
      have hb := Nat.div_add_mod b.1.val W
      rw [hav] at ha
      rw [hbv] at hb
      apply Subtype.ext
      exact Fin.ext (by omega))
  simpa using h

/-- **A grid row-pair strip has at most `2 * W` qubits**: it is contained in two
rows of `W` qubits each. -/
lemma gridStripRows_card_le_two_mul (W H j : ℕ) :
    (gridStripRows W H j).card ≤ 2 * W := by
  rcases Nat.eq_zero_or_pos W with h0 | hW
  · -- `W = 0`: the register is `Fin 0`, so every strip is empty.
    subst h0
    have hempty : gridStripRows 0 H j = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty]
      rintro ⟨q, -⟩
      have hlt := q.isLt
      simp only [Nat.zero_mul] at hlt
      omega
    rw [hempty]
    simp
  · refine le_trans (Finset.card_le_card gridStripRows_subset_rows) ?_
    refine le_trans (Finset.card_union_le _ _) ?_
    have h1 := gridRow_card_le W H (2 * j) hW
    have h2 := gridRow_card_le W H (2 * j + 1) hW
    omega

/-- **Every member of the grid strip family has at most `2 * W` qubits.** -/
lemma gridStripFamily_card_le_two_mul {W H : ℕ} (P : ↥(gridStripFamily W H)) :
    (P : Finset (Fin (W * H))).card ≤ 2 * W := by
  obtain ⟨j, -, hP⟩ := mem_gridStripFamily.mp P.2
  rw [← hP]
  exact gridStripRows_card_le_two_mul W H j

/-! ### A family product state is an index-indexed product state

`MultiBlockTxBound.tx_le_max_block_indexed` is stated for blocks indexed by
`Fin m`; a family product state is indexed by the subtype `↥P`. The reindexing is
Mathlib's `Fintype.equivFin`, and it is the only translation needed. -/

/-- **Reindexing a family product state over `Fin (card P)`.** -/
lemma familyProductState_eq_indexedProductState_card {n : ℕ}
    (P : Finset (Finset (Fin n))) (Φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ) :
    familyProductState P Φ =
      indexedProductState
        (fun i : Fin (Fintype.card ↥P) =>
          (((Fintype.equivFin ↥P).symm i : ↥P) : Finset (Fin n)))
        (fun i => Φ ((Fintype.equivFin ↥P).symm i).1) := by
  funext x
  rw [familyProductState_eq_indexedProductState]
  simp only [indexedProductState_apply]
  exact (Fintype.prod_equiv (Fintype.equivFin ↥P)
    (fun A : ↥P => Φ (A : Finset (Fin n)) (restrictBits (A : Finset (Fin n)) x))
    (fun i : Fin (Fintype.card ↥P) =>
      Φ ((Fintype.equivFin ↥P).symm i).1
        (restrictBits (((Fintype.equivFin ↥P).symm i : ↥P) : Finset (Fin n)) x))
    (fun A => by rw [Equiv.symm_apply_apply]))

/-- The same reindexing for `blockProduct`, which is the `Finset`-indexed product
state with the local factors read through the subtype `↥P`. -/
lemma blockProduct_eq_indexedProductState_card {n : ℕ}
    (P : Finset (Finset (Fin n)))
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ) :
    blockProduct P φ =
      indexedProductState
        (fun i : Fin (Fintype.card ↥P) =>
          (((Fintype.equivFin ↥P).symm i : ↥P) : Finset (Fin n)))
        (fun i => φ ((Fintype.equivFin ↥P).symm i)) := by
  funext x
  rw [blockProduct_apply, indexedProductState_apply]
  exact (Fintype.prod_equiv (Fintype.equivFin ↥P)
    (fun A : ↥P => φ A (restrictBits (A : Finset (Fin n)) x))
    (fun i : Fin (Fintype.card ↥P) =>
      φ ((Fintype.equivFin ↥P).symm i)
        (restrictBits (((Fintype.equivFin ↥P).symm i : ↥P) : Finset (Fin n)) x))
    (fun A => by rw [Equiv.symm_apply_apply]))

/-! ### The block-size form of the tensor-witness bound

`tx_le_max_block_indexed` bounds `t_×` by the largest block. For a family of
pairwise disjoint blocks covering the register, this is the form used below: any
uniform bound `|A| ≤ K` on the blocks bounds `t_×` by `K`. -/

/-- **The multi-block tensor-witness bound, block-size form.** For a product state
over pairwise disjoint blocks covering the register whose blocks all have at most
`K` qubits, a cut rank of at least two gives `t_×(S) ≤ K`. -/
theorem tx_le_of_familyProduct_le {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (Φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ) (S : Finset (Fin n)) (K : ℕ)
    (hK : ∀ A ∈ P, A.card ≤ K)
    (h : 2 ≤ cutRank (familyProductState P Φ) S) :
    tx (familyProductState P Φ) S ≤ (K : WithTop ℕ) := by
  classical
  have hdisjR : ∀ i j : Fin (Fintype.card ↥P), i ≠ j →
      Disjoint
        ((((Fintype.equivFin ↥P).symm i : ↥P)) : Finset (Fin n))
        ((((Fintype.equivFin ↥P).symm j : ↥P)) : Finset (Fin n)) := by
    intro i j hij
    exact hdisj _ ((Fintype.equivFin ↥P).symm i).2 _
      ((Fintype.equivFin ↥P).symm j).2
      (fun h' => hij ((Fintype.equivFin ↥P).symm.injective (Subtype.ext h')))
  have hcoverR : (Finset.univ : Finset (Fin (Fintype.card ↥P))).biUnion
      (fun i => (((Fintype.equivFin ↥P).symm i : ↥P) : Finset (Fin n))) =
      Finset.univ := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, -⟩
      trivial
    · intro _
      obtain ⟨A, hA, hq⟩ :=
        Finset.mem_biUnion.mp (by rw [hcover]; exact Finset.mem_univ q)
      exact ⟨(Fintype.equivFin ↥P) ⟨A, hA⟩, by simpa using hq⟩
  rw [familyProductState_eq_indexedProductState_card P Φ] at h ⊢
  refine le_trans (tx_le_max_block_indexed hdisjR hcoverR _ S h) ?_
  exact WithTop.coe_le_coe.mpr
    (Finset.sup_le_iff.mpr (fun i _ => hK _ ((Fintype.equivFin ↥P).symm i).2))

/-- **The multi-block tensor-witness bound, block form.** The `blockProduct`
variant of `tx_le_of_familyProduct_le`. -/
theorem tx_le_of_blockProduct_le {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ) (S : Finset (Fin n)) (K : ℕ)
    (hK : ∀ A ∈ P, A.card ≤ K)
    (h : 2 ≤ cutRank (blockProduct P φ) S) :
    tx (blockProduct P φ) S ≤ (K : WithTop ℕ) := by
  refine tx_le_of_familyProduct_le hdisj hcover
    (fun A a => if h : A ∈ P then φ ⟨A, h⟩ a else 0) S K hK ?_
  rwa [familyProductState_dite_eq_blockProduct]

/-! ### The abstract `H, V, H` brickwork on strips

The circuit `brickworkHVH pairs` consists of the two Hadamard layers and the
`CZ` layer on the edge list `pairs`. If every edge of `pairs` stays inside one
row-pair strip, the prepared state is a strip product state. -/

/-- **Every gate of the abstract brickwork lies in a strip**, provided every `CZ`
edge does. This is the hypothesis of `brickworkHVH_blockProduct` extracted as a
standalone statement, so that the existential strip form
`exists_stripProductState_of_circuit` can be applied to it. -/
lemma brickworkHVH_withinStrip {n : ℕ} (pairs : List (Fin n × Fin n))
    (hpair : ∀ p ∈ pairs, ∃ j : ℕ, p.1 ∈ stripRows n j ∧ p.2 ∈ stripRows n j) :
    ∀ L ∈ ([hadamardLayer n, czLayer pairs, hadamardLayer n] : List (List (Gate n))),
      ∀ g ∈ L, ∃ j : ℕ, WithinStrip j g := by
  intro L hL g hg
  obtain h1 | hL := List.mem_cons.mp hL
  · rw [h1] at hg
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    exact ⟨i.val / 2, gateWithin_H.mpr (mem_stripRows.mpr rfl)⟩
  obtain h2 | hL := List.mem_cons.mp hL
  · rw [h2] at hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, h1, h2⟩ := hpair p hp
    exact ⟨j, gateWithin_CZ.mpr ⟨h1, h2⟩⟩
  obtain h3 | hL := List.mem_cons.mp hL
  · rw [h3] at hg
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    exact ⟨i.val / 2, gateWithin_H.mpr (mem_stripRows.mpr rfl)⟩
  · exact (List.not_mem_nil hL).elim

/-- **The prepared state of an abstract strip-local `H, V, H` circuit is a strip
product state**, in `Finset`-indexed (`familyProductState`) form. -/
theorem brickworkHVH_allZero_familyProduct {n : ℕ} (pairs : List (Fin n × Fin n))
    (hpair : ∀ p ∈ pairs, ∃ j : ℕ, p.1 ∈ stripRows n j ∧ p.2 ∈ stripRows n j) :
    ∃ Φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ,
      applyCircuit (brickworkHVH pairs) (allZeroState n) =
        familyProductState (stripFamily n) Φ :=
  exists_stripProductState_of_circuit (brickworkHVH pairs)
    (brickworkHVH_withinStrip pairs hpair)

/-- **The prepared state of an abstract strip-local `H, V, H` circuit is a strip
product state**, in `blockProduct` form: one local factor per member of
`stripFamily n`. Here the all-zero input is recognised as the block product of its
local all-zero factors (`blockState_allZero`) and the circuit is evolved blockwise
(`brickworkHVH_blockProduct`). -/
theorem brickworkHVH_allZero_blockProduct {n : ℕ} (pairs : List (Fin n × Fin n))
    (hpair : ∀ p ∈ pairs, ∃ j : ℕ, p.1 ∈ stripRows n j ∧ p.2 ∈ stripRows n j) :
    ∃ φ : (A : ↥(stripFamily n)) → (↥(A : Finset (Fin n)) → Bool) → ℂ,
      applyCircuit (brickworkHVH pairs) (allZeroState n) =
        blockProduct (stripFamily n) φ := by
  refine ⟨fun A => applyCircuitOn (A : Finset (Fin n))
    (restrictCircuit (A : Finset (Fin n)) (brickworkHVH pairs))
    (allZeroFactor (A : Finset (Fin n))), ?_⟩
  rw [blockState_allZero (stripFamily_biUnion (n := n))]
  exact brickworkHVH_blockProduct pairs hpair
    (fun A : ↥(stripFamily n) => allZeroFactor (A : Finset (Fin n)))

/-- **P9.140, abstract form: `t_×(S) ≤ 2W` for the strip-local `H, V, H`
circuit.** The register is the `W × H` grid register `Fin (W * H)`, every `CZ` edge
of the brickwork stays inside a row-pair strip, and the prepared state is a strip
product state with strips of at most two qubits (`stripFamily_le_two_mul`). A cut
of rank at least two therefore has tensor witness at most `2 * W`. -/
theorem brickworkHVH_tx_le_two_mul_width {W H : ℕ}
    (pairs : List (Fin (W * H) × Fin (W * H)))
    (hpair : ∀ p ∈ pairs, ∃ j : ℕ,
      p.1 ∈ stripRows (W * H) j ∧ p.2 ∈ stripRows (W * H) j)
    (S : Finset (Fin (W * H)))
    (h : 2 ≤ cutRank (applyCircuit (brickworkHVH pairs) (allZeroState (W * H))) S) :
    tx (applyCircuit (brickworkHVH pairs) (allZeroState (W * H))) S ≤
      ((2 * W : ℕ) : WithTop ℕ) := by
  obtain ⟨Φ, hΦ⟩ := brickworkHVH_allZero_familyProduct pairs hpair
  rw [hΦ] at h ⊢
  exact tx_le_of_familyProduct_le stripFamily_pairwiseDisjoint stripFamily_biUnion Φ S
    (2 * W) (fun A hA => stripFamily_le_two_mul ⟨A, hA⟩) h

/-! ### The explicit `V_even` brickwork on the `W × H` grid

`RowPairDecomp.evenCircuit` is the depth-three `H, V, H` circuit with `V = V_pair`
on the row-major register `Fin (W * H)`: the two Hadamard-type single-qubit layers
are interleaved with the even horizontal, the vertical row-pair, and the odd
horizontal `CZ` layers. All of its gates lie in a grid strip
(`RowPairDecomp.evenCircuit_gateWithin`), and the prepared state is a grid strip
product state (`RowPairDecomp.evenState_eq_familyProduct`). The grid strips have
`2 * W` qubits, so this is the concrete instance of P9.140. -/

/-- **P9.140 for the explicit `V_even` brickwork: `t_×(S) ≤ 2W`.** -/
theorem evenCircuit_tx_le_two_mul_width (W H : ℕ)
    (L₁ L₂ L₃ L₄ : List (Gate (W * H)))
    (h₁ : IsOneQubitLayer L₁) (h₂ : IsOneQubitLayer L₂)
    (h₃ : IsOneQubitLayer L₃) (h₄ : IsOneQubitLayer L₄)
    (S : Finset (Fin (W * H)))
    (h : 2 ≤ cutRank
      (applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄) (allZeroState (W * H))) S) :
    tx (applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄) (allZeroState (W * H))) S ≤
      ((2 * W : ℕ) : WithTop ℕ) := by
  obtain ⟨Φ, hΦ⟩ := evenState_eq_familyProduct W H L₁ L₂ L₃ L₄ h₁ h₂ h₃ h₄
  rw [hΦ] at h ⊢
  exact tx_le_of_familyProduct_le gridStripFamily_pairwiseDisjoint
    gridStripFamily_biUnion Φ S (2 * W)
    (fun A hA => gridStripFamily_card_le_two_mul ⟨A, hA⟩) h

/-! ### Sanity checks

On a `2 × 4` grid the strips are the row pairs `{0,1}` and `{2,3}`, each with `4`
qubits, and the abstract strip family of the `8`-qubit register has strips of two
qubits. -/

example : (stripRows 8 0).card = 2 := by decide

example : (stripRows 7 3).card = 1 := by decide

example : (gridStripRows 2 4 0).card = 4 := by decide

example : (gridStripRows 2 4 1).card = 4 := by decide

example : (gridStripRows 3 3 1).card = 3 := by decide

end

end QuantumComplexityTheory.Shallow2DBoundary
