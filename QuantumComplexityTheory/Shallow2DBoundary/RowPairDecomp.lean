import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.FamilyProduct
import QuantumComplexityTheory.Shallow2DBoundary.StripFactor
import QuantumComplexityTheory.Shallow2DBoundary.DeltaStar

/-!

# shallow-2d formalization: the `V_even` row-pair decomposition on a `W × H` grid

`StripFactor.lean` formalizes the operator-level step of P9 Theorem 1 for an
**abstract** partition of the qubit register into consecutive pairs
(`stripRows n j = {q | q / 2 = j}`): a circuit all of whose gates stay inside one
strip sends the all-zero state to a strip product state
(`exists_stripProductState_of_circuit`). That statement knows nothing about a grid:
any partition of the register into blocks would do.

This file supplies the grid geometry that the shallow-2d application needs, and
specializes the abstract statement to it:

* the **row-major register** `Fin (W * H)` of a `W × H` grid, where the qubit of
  row `r` and column `c` has index `r * W + c`, so that `q / W` is the row and
  `q % W` is the column of `q`;
* the **row-pair strip partition** `gridStripRows W H j = {q | q / W / 2 = j}`
  (two consecutive **rows** per strip), its index set `gridStripIndexSet`,
  the family `gridStripFamily`, and the partition properties (pairwise disjoint,
  covering, membership); for `W = 1` this is exactly `StripFactor.stripRows`;
* the three **`V_even` edge layers** `H_even`, `V`, `H_odd` as arithmetic predicates
  on pairs of qubits: `IsHEdge W H p e` says the two endpoints share a row, the
  columns differ by `1`, and the left column has parity `p` (`p = 0` is `M1`,
  `p = 1` is `M3` of the brickwork layout); `IsVEdge W H e` says the endpoints share
  a column and have rows `2j`, `2j + 1` (the `M2 = V_even` layer);
* the **`V_even` circuit** `evenCircuit W H L₁ L₂ L₃ L₄`: four arbitrary
  single-qubit layers interleaved with the three controlled-`Z` layers in the order
  `L₁, H_even, L₂, V, L₃, H_odd, L₄` (`applyCircuit` folds from the right, so the
  list is written in reverse);
* the **containment lemmas**: every gate of every layer lies inside a single row-pair
  strip (`evenCircuit_gateWithin`), reusing `GateWithin` and the support calculus of
  `StripFactor.lean`;
* **`evenState_eq_familyProduct`**: the state prepared from `|0…0⟩` is the family
  product state of the strip partition;
* **`evenProb_eq_product`**: the classical output distribution
  `x ↦ ‖ψ x‖²` is the product, over the strips, of the local distributions
  (`Complex.normSq_mul`), and **`evenProb_eq_productProb`**: when each strip's local
  distribution is itself a per-site product, the output distribution is the
  per-site product distribution `DeltaStar.productProb` of the whole register
  (`familyProductProb_eq_productProb`).

Scope. Everything here is either a definition, a partition/support bookkeeping
lemma, or a direct application of `StripFactor.exists_blockProduct_applyCircuit` and
of the multiplicativity of `Complex.normSq`. Nothing here asserts the `δ_*`
decay of P9.78, the column-cut bond bound of P9.37 (`EvenBond.lean` treats that),
the classical–quantum bridge of `DeltaStarGrid` (the output distribution is *not*
proved to be a probability distribution: no normalization or nonnegativity is
claimed), or the shallow-2d problem as a whole. See `README.md`, phase 2ag.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### The row-major register and the row-pair strips

The qubit of the grid cell `(r, c)` (`r < H` rows, `c < W` columns) is the register
index `r * W + c`. Under this encoding `q.val / W` is the row and `q.val % W` the
column of `q`, so `q.val / W / 2` is the index of the **row pair** containing `q`.
No hypothesis `0 < W` is needed: for `W = 0` the register is empty and every
statement about it holds vacuously. -/

/-- The strip index (row pair) of a qubit of the row-major `W × H` register. -/
def gridStripOf (W H : ℕ) (q : Fin (W * H)) : ℕ := q.val / W / 2

/-- **The `j`-th row-pair strip**: the qubits whose row lies in the pair
`{2j, 2j + 1}`, i.e. `q.val / W / 2 = j`. -/
def gridStripRows (W H j : ℕ) : Finset (Fin (W * H)) :=
  Finset.univ.filter (fun q => gridStripOf W H q = j)

/-- Membership in a row-pair strip. -/
@[simp] lemma mem_gridStripRows {W H j : ℕ} {q : Fin (W * H)} :
    q ∈ gridStripRows W H j ↔ gridStripOf W H q = j := by
  simp [gridStripRows]

/-- Every qubit lies in the strip of its own strip index. -/
lemma gridStripRows_self {W H : ℕ} (q : Fin (W * H)) :
    q ∈ gridStripRows W H (gridStripOf W H q) :=
  mem_gridStripRows.mpr rfl

/-- Two strips containing a common qubit are equal. -/
lemma gridStripRows_eq_of_mem {W H j j' : ℕ} {q : Fin (W * H)}
    (h : q ∈ gridStripRows W H j) (h' : q ∈ gridStripRows W H j') :
    gridStripRows W H j = gridStripRows W H j' := by
  rw [mem_gridStripRows] at h h'
  rw [← h, ← h']

/-- Distinct row-pair strips are disjoint. -/
lemma gridStripRows_disjoint {W H j j' : ℕ} (h : j ≠ j') :
    Disjoint (gridStripRows W H j) (gridStripRows W H j') := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  rw [mem_gridStripRows] at hq hq'
  exact h (hq.symm.trans hq')

/-- The strip indices that occur in the `W × H` register. -/
def gridStripIndexSet (W H : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin (W * H))).image (fun q => gridStripOf W H q)

/-- Membership in the strip index set. -/
lemma mem_gridStripIndexSet {W H j : ℕ} :
    j ∈ gridStripIndexSet W H ↔ ∃ q : Fin (W * H), gridStripOf W H q = j := by
  simp [gridStripIndexSet]

/-- **The finite family of row-pair strips** of the `W × H` register. -/
def gridStripFamily (W H : ℕ) : Finset (Finset (Fin (W * H))) :=
  (gridStripIndexSet W H).image (gridStripRows W H)

/-- Membership in the strip family. -/
lemma mem_gridStripFamily {W H : ℕ} {A : Finset (Fin (W * H))} :
    A ∈ gridStripFamily W H ↔ ∃ j ∈ gridStripIndexSet W H, gridStripRows W H j = A := by
  simp [gridStripFamily]

/-- Every strip of a nonempty register belongs to the family. -/
lemma gridStripRows_mem_family {W H j : ℕ} {q : Fin (W * H)} (h : gridStripOf W H q = j) :
    gridStripRows W H j ∈ gridStripFamily W H :=
  mem_gridStripFamily.mpr ⟨j, mem_gridStripIndexSet.mpr ⟨q, h⟩, rfl⟩

/-- Distinct members of the row-pair strip family are disjoint. -/
lemma gridStripFamily_pairwiseDisjoint {W H : ℕ} :
    ∀ A ∈ gridStripFamily W H, ∀ B ∈ gridStripFamily W H, A ≠ B → Disjoint A B := by
  intro A hA B hB hAB
  obtain ⟨j, -, rfl⟩ := mem_gridStripFamily.mp hA
  obtain ⟨j', -, rfl⟩ := mem_gridStripFamily.mp hB
  exact gridStripRows_disjoint (fun h => hAB (by rw [h]))

/-- The row-pair strips cover the register. -/
lemma gridStripFamily_biUnion {W H : ℕ} :
    (gridStripFamily W H).biUnion id = Finset.univ := by
  ext q
  constructor
  · intro _; exact Finset.mem_univ q
  · intro _
    refine Finset.mem_biUnion.mpr ⟨gridStripRows W H (gridStripOf W H q), ?_, ?_⟩
    · exact gridStripRows_mem_family rfl
    · exact gridStripRows_self q

/-! ### Consistency with the abstract strips of `StripFactor.lean`

With a single column (`W = 1`) the row-major index is the row itself, so the row
pair `{2j, 2j+1}` is a pair of consecutive register indices — exactly the abstract
strip `StripFactor.stripRows`. This is the sense in which the present partition
generalizes `stripRows n j = {q | q / 2 = j}` to a grid with `W` columns. -/

/-- **With one column the row-pair strips are the abstract strips.** -/
lemma gridStripRows_one (H j : ℕ) : gridStripRows 1 H j = stripRows (1 * H) j := by
  ext q
  rw [mem_gridStripRows, mem_stripRows]
  simp [gridStripOf]

/-- **With one column the strip family is the abstract strip family.** -/
lemma gridStripFamily_one (H : ℕ) : gridStripFamily 1 H = stripFamily (1 * H) := by
  ext A
  rw [mem_gridStripFamily, mem_stripFamily]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨q, hq⟩ := mem_gridStripIndexSet.mp hj
    refine ⟨j, mem_stripIndexSet.mpr ⟨q, ?_⟩, (gridStripRows_one H j).symm⟩
    simp [gridStripOf] at hq
    exact hq
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨q, hq⟩ := mem_stripIndexSet.mp hj
    exact ⟨j, mem_gridStripIndexSet.mpr ⟨q, by simp [gridStripOf, hq]⟩,
      gridStripRows_one H j⟩

/-- **A gate inside a row-pair strip.** The grid counterpart of
`StripFactor.WithinStrip`. -/
def WithinGridStrip (W H j : ℕ) (g : Gate (W * H)) : Prop :=
  GateWithin (gridStripRows W H j) g

/-- With one column the grid strip predicate is the abstract `WithinStrip`. -/
lemma withinGridStrip_one {H j : ℕ} {g : Gate (1 * H)} :
    WithinGridStrip 1 H j g ↔ WithinStrip j g := by
  rw [WithinGridStrip, WithinStrip, gridStripRows_one]

/-! ### The three edge layers of the `V_even` layout

The edges are described by arithmetic conditions on the endpoint indices, which keeps
the two grid coordinates (`q.val / W` and `q.val % W`) explicit and makes the strip
bookkeeping a matter of `Nat` divisibility. -/

/-- **A horizontal edge of the parity-`p` layer**: the endpoints share a row, the
column increases by one, and the left column has parity `p`. `p = 0` is the `M1`
layer and `p = 1` the `M3` layer of the depth-three brickwork layout. -/
def IsHEdge (W H p : ℕ) (e : Fin (W * H) × Fin (W * H)) : Prop :=
  e.1.val / W = e.2.val / W ∧ e.1.val % W + 1 = e.2.val % W ∧ e.1.val % W % 2 = p

/-- **A vertical edge of a row pair**: the endpoints share a column, the first has
row `2j` and the second row `2j + 1`. This is the `M2 = V_even` layer. -/
def IsVEdge (W H : ℕ) (e : Fin (W * H) × Fin (W * H)) : Prop :=
  e.1.val / W + 1 = e.2.val / W ∧ e.1.val % W = e.2.val % W ∧ e.1.val / W % 2 = 0

instance decidableIsHEdge (W H p : ℕ) : DecidablePred (IsHEdge W H p) :=
  fun e => by unfold IsHEdge; infer_instance

instance decidableIsVEdge (W H : ℕ) : DecidablePred (IsVEdge W H) :=
  fun e => by unfold IsVEdge; infer_instance

/-- **The horizontal `CZ` layer of parity `p`.** -/
def evenHEdges (W H p : ℕ) : Finset (Fin (W * H) × Fin (W * H)) :=
  Finset.univ.filter (fun e => IsHEdge W H p e)

/-- **The vertical `CZ` layer of the row pairs** (`M2 = V_even`). -/
def evenVEdges (W H : ℕ) : Finset (Fin (W * H) × Fin (W * H)) :=
  Finset.univ.filter (fun e => IsVEdge W H e)

lemma mem_evenHEdges {W H p : ℕ} {e : Fin (W * H) × Fin (W * H)} :
    e ∈ evenHEdges W H p ↔ IsHEdge W H p e := by
  simp [evenHEdges]

lemma mem_evenVEdges {W H : ℕ} {e : Fin (W * H) × Fin (W * H)} :
    e ∈ evenVEdges W H ↔ IsVEdge W H e := by
  simp [evenVEdges]

/-! ### Both endpoints of an edge lie in one row-pair strip -/

/-- A horizontal edge has both endpoints in the same row, hence in the same row pair. -/
lemma isHEdge_strip_eq {W H p : ℕ} {e : Fin (W * H) × Fin (W * H)}
    (h : IsHEdge W H p e) :
    gridStripOf W H e.1 = gridStripOf W H e.2 := by
  obtain ⟨hrow, -, -⟩ := h
  unfold gridStripOf
  rw [hrow]

/-- **A vertical edge of a row pair has both endpoints in the same row-pair strip.**
The row `2j` and the row `2j + 1` have the same quotient by two. -/
lemma isVEdge_strip_eq {W H : ℕ} {e : Fin (W * H) × Fin (W * H)}
    (h : IsVEdge W H e) :
    gridStripOf W H e.1 = gridStripOf W H e.2 := by
  obtain ⟨hrow, -, heven⟩ := h
  have hstep : (e.1.val / W + 1) / 2 = e.1.val / W / 2 := by
    have hk : e.1.val / W = (e.1.val / W / 2) * 2 := by
      have hdiv := Nat.div_add_mod (e.1.val / W) 2
      rw [heven, Nat.add_zero] at hdiv
      calc e.1.val / W = 2 * (e.1.val / W / 2) := hdiv.symm
        _ = (e.1.val / W / 2) * 2 := Nat.mul_comm _ _
    conv_lhs => rw [hk]
    rw [Nat.mul_comm (e.1.val / W / 2) 2, Nat.mul_add_div (m := 2) (by norm_num),
      Nat.div_eq_of_lt (by norm_num : 1 < 2), Nat.add_zero]
  unfold gridStripOf
  rw [← hrow]
  exact hstep.symm

/-- A `CZ` on a horizontal edge acts inside the strip of its left endpoint. -/
lemma withinGridStrip_cz_of_hEdge {W H p : ℕ} {e : Fin (W * H) × Fin (W * H)}
    (he : e ∈ evenHEdges W H p) :
    WithinGridStrip W H (gridStripOf W H e.1) (Gate.CZ e.1 e.2) := by
  rw [WithinGridStrip, gateWithin_CZ]
  exact ⟨mem_gridStripRows.mpr rfl,
    mem_gridStripRows.mpr (isHEdge_strip_eq (mem_evenHEdges.mp he)).symm⟩

/-- A `CZ` on a vertical edge of a row pair acts inside that row pair's strip. -/
lemma withinGridStrip_cz_of_vEdge {W H : ℕ} {e : Fin (W * H) × Fin (W * H)}
    (he : e ∈ evenVEdges W H) :
    WithinGridStrip W H (gridStripOf W H e.1) (Gate.CZ e.1 e.2) := by
  rw [WithinGridStrip, gateWithin_CZ]
  exact ⟨mem_gridStripRows.mpr rfl,
    mem_gridStripRows.mpr (isVEdge_strip_eq (mem_evenVEdges.mp he)).symm⟩

/-- **A gate inside a row-pair strip belongs to a strip of the family.** The strip
label of a gate is the label of any qubit of its (nonempty) support. -/
lemma exists_gridStrip_of_withinGridStrip {W H : ℕ} (g : Gate (W * H)) {j : ℕ}
    (h : WithinGridStrip W H j g) :
    ∃ A : ↥(gridStripFamily W H), GateWithin (A : Finset (Fin (W * H))) g := by
  obtain ⟨q, hq⟩ := gateSupport_nonempty g
  have hqj : gridStripOf W H q = j := mem_gridStripRows.mp (h hq)
  exact ⟨⟨gridStripRows W H j,
    mem_gridStripFamily.mpr ⟨j, mem_gridStripIndexSet.mpr ⟨q, hqj⟩, rfl⟩⟩, h⟩

/-! ### Single-qubit layers -/

/-- The single-qubit gates of the `Gate` syntax. -/
def IsOneQubitGate {n : ℕ} : Gate n → Prop
  | Gate.H _ => True
  | Gate.RY _ _ => True
  | Gate.RZ _ _ => True
  | Gate.CZ _ _ => False
  | Gate.CPhase _ _ _ => False

/-- A layer all of whose gates are single-qubit gates. -/
def IsOneQubitLayer {n : ℕ} (L : List (Gate n)) : Prop := ∀ g ∈ L, IsOneQubitGate g

/-- **A single-qubit gate always acts inside one row-pair strip**: the strip of its
qubit. -/
lemma exists_gridStrip_of_oneQubit {W H : ℕ} {g : Gate (W * H)}
    (h : IsOneQubitGate g) :
    ∃ A : ↥(gridStripFamily W H), GateWithin (A : Finset (Fin (W * H))) g := by
  cases g with
  | H i =>
      exact exists_gridStrip_of_withinGridStrip (Gate.H i)
        (j := gridStripOf W H i) (gateWithin_H.mpr (mem_gridStripRows.mpr rfl))
  | RY i θ =>
      exact exists_gridStrip_of_withinGridStrip (Gate.RY i θ)
        (j := gridStripOf W H i) (gateWithin_RY.mpr (mem_gridStripRows.mpr rfl))
  | RZ i φ =>
      exact exists_gridStrip_of_withinGridStrip (Gate.RZ i φ)
        (j := gridStripOf W H i) (gateWithin_RZ.mpr (mem_gridStripRows.mpr rfl))
  | CZ i j => simp [IsOneQubitGate] at h
  | CPhase i j θ => simp [IsOneQubitGate] at h

/-! ### The `V_even` circuit -/

/-- The `CZ` layer generated by a finite set of edges. The order of the set is
irrelevant for the strip bookkeeping: every gate of the layer is checked separately. -/
def czGatesOf {n : ℕ} (E : Finset (Fin n × Fin n)) : List (Gate n) :=
  E.toList.map (fun e => Gate.CZ e.1 e.2)

lemma mem_czGatesOf {n : ℕ} {E : Finset (Fin n × Fin n)} {g : Gate n} :
    g ∈ czGatesOf E ↔ ∃ e ∈ E, Gate.CZ e.1 e.2 = g := by
  simp [czGatesOf, List.mem_map]

/-- **The `V_even` circuit of a `W × H` grid.** `applyCircuit` folds the list from the
right, so the single-qubit layer `L₁` is applied first, then the even horizontal `CZ`
layer, `L₂`, the vertical (row pair) `CZ` layer `M2 = V_even`, `L₃`, the odd horizontal
`CZ` layer, and finally `L₄`. -/
def evenCircuit (W H : ℕ) (L₁ L₂ L₃ L₄ : List (Gate (W * H))) :
    List (List (Gate (W * H))) :=
  [L₄, czGatesOf (evenHEdges W H 1), L₃, czGatesOf (evenVEdges W H),
    L₂, czGatesOf (evenHEdges W H 0), L₁]

/-- **Every gate of the `V_even` circuit acts inside a single row-pair strip.** The
single-qubit layers contribute their own qubit's strip; the horizontal layers keep the
row and the vertical layer stays inside the row pair. -/
lemma evenCircuit_gateWithin (W H : ℕ) (L₁ L₂ L₃ L₄ : List (Gate (W * H)))
    (h₁ : IsOneQubitLayer L₁) (h₂ : IsOneQubitLayer L₂)
    (h₃ : IsOneQubitLayer L₃) (h₄ : IsOneQubitLayer L₄) :
    ∀ L ∈ evenCircuit W H L₁ L₂ L₃ L₄, ∀ g ∈ L,
      ∃ A : ↥(gridStripFamily W H), GateWithin (A : Finset (Fin (W * H))) g := by
  intro L hL g hg
  simp only [evenCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_gridStrip_of_oneQubit (h₄ g hg)
  · obtain ⟨e, he, rfl⟩ := mem_czGatesOf.mp hg
    exact exists_gridStrip_of_withinGridStrip (Gate.CZ e.1 e.2) (withinGridStrip_cz_of_hEdge he)
  · exact exists_gridStrip_of_oneQubit (h₃ g hg)
  · obtain ⟨e, he, rfl⟩ := mem_czGatesOf.mp hg
    exact exists_gridStrip_of_withinGridStrip (Gate.CZ e.1 e.2) (withinGridStrip_cz_of_vEdge he)
  · exact exists_gridStrip_of_oneQubit (h₂ g hg)
  · obtain ⟨e, he, rfl⟩ := mem_czGatesOf.mp hg
    exact exists_gridStrip_of_withinGridStrip (Gate.CZ e.1 e.2) (withinGridStrip_cz_of_hEdge he)
  · exact exists_gridStrip_of_oneQubit (h₁ g hg)

/-! ### The prepared state and its output distribution -/

/-- **The `V_even` circuit prepares a row-pair product state.** If the four
single-qubit layers contain only single-qubit gates, the state prepared from
`|0…0⟩` is a family product state over the row-pair strip partition: one local factor
per row pair, and no factor couples two different row pairs. -/
theorem evenState_eq_familyProduct (W H : ℕ) (L₁ L₂ L₃ L₄ : List (Gate (W * H)))
    (h₁ : IsOneQubitLayer L₁) (h₂ : IsOneQubitLayer L₂)
    (h₃ : IsOneQubitLayer L₃) (h₄ : IsOneQubitLayer L₄) :
    ∃ Φ : (A : Finset (Fin (W * H))) → (↥A → Bool) → ℂ,
      applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄) (allZeroState (W * H)) =
        familyProductState (gridStripFamily W H) Φ := by
  classical
  obtain ⟨φ, hφ⟩ := exists_blockProduct_applyCircuit
    (P := gridStripFamily W H) gridStripFamily_pairwiseDisjoint
    (fun A : ↥(gridStripFamily W H) => allZeroFactor (A : Finset (Fin (W * H))))
    (evenCircuit W H L₁ L₂ L₃ L₄)
    (evenCircuit_gateWithin W H L₁ L₂ L₃ L₄ h₁ h₂ h₃ h₄)
  refine ⟨fun A a => if h : A ∈ gridStripFamily W H then φ ⟨A, h⟩ a else 0, ?_⟩
  rw [blockState_allZero gridStripFamily_biUnion, hφ]
  exact (familyProductState_dite_eq_blockProduct (gridStripFamily W H) φ).symm

/-- **The product distribution attached to a family of blocks**: the weight of a bit
string is the product, over the blocks of `P`, of the local weight of its restriction.
This is `familyProductState` read on squared norms. -/
def familyProductProb {n : ℕ} (P : Finset (Finset (Fin n)))
    (p : (A : Finset (Fin n)) → (↥A → Bool) → ℝ) : Prob n :=
  fun x => ∏ A ∈ P, p A (restrictBits A x)

/-- **The squared norm of a family product state factorizes** over the blocks: this is
the multiplicativity `Complex.normSq_mul` of `Complex.normSq`, iterated over the
family. -/
theorem normSq_familyProductState {n : ℕ} (P : Finset (Finset (Fin n)))
    (Φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ) (x : BitString n) :
    Complex.normSq (familyProductState P Φ x) =
      ∏ A ∈ P, Complex.normSq (Φ A (restrictBits A x)) := by
  rw [familyProductState_apply]
  exact map_prod Complex.normSq (fun A => Φ A (restrictBits A x)) P

/-- **The output distribution of the `V_even` circuit is a product over the row
pairs.** The classical distribution `x ↦ ‖ψ x‖²` factorizes into one local
distribution per row-pair strip. -/
theorem evenProb_eq_product (W H : ℕ) (L₁ L₂ L₃ L₄ : List (Gate (W * H)))
    (h₁ : IsOneQubitLayer L₁) (h₂ : IsOneQubitLayer L₂)
    (h₃ : IsOneQubitLayer L₃) (h₄ : IsOneQubitLayer L₄) :
    ∃ p : (A : Finset (Fin (W * H))) → (↥A → Bool) → ℝ,
      (fun x => Complex.normSq
        (applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄) (allZeroState (W * H)) x)) =
        familyProductProb (gridStripFamily W H) p := by
  obtain ⟨Φ, hΦ⟩ := evenState_eq_familyProduct W H L₁ L₂ L₃ L₄ h₁ h₂ h₃ h₄
  refine ⟨fun A a => Complex.normSq (Φ A a), ?_⟩
  funext x
  rw [hΦ, normSq_familyProductState]
  rfl

/-- **A per-site factorization of the blocks is a per-site product distribution.** If
every block weight of the family `P` is itself a product of per-site weights, and `P`
is a partition of the register, then the family product distribution is the per-site
product distribution `DeltaStar.productProb` of the whole register. -/
theorem familyProductProb_eq_productProb {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ) (r : Fin n → Bool → ℝ) :
    familyProductProb P (fun A a => ∏ i : ↥A, r (i : Fin n) (a i)) = productProb r := by
  classical
  funext x
  unfold familyProductProb productProb
  calc ∏ A ∈ P, ∏ i : ↥A, r (i : Fin n) ((restrictBits A x) i)
      = ∏ A ∈ P, ∏ i ∈ A, r i (x i) := by
        refine Finset.prod_congr rfl (fun A _ => ?_)
        exact Finset.prod_coe_sort (s := A) (f := fun i => r i (x i))
    _ = ∏ i ∈ P.biUnion id, r i (x i) := by
        refine (Finset.prod_biUnion (t := id) ?_).symm
        exact fun A hA B hB hne => hdisj A hA B hB hne
    _ = ∏ i : Fin n, r i (x i) := by
        simp [hcover]

/-- **Per-site specialization of the output distribution.** If every strip weight of
the prepared state is a per-site product of the weights `r`, then the output
distribution is the per-site product distribution `DeltaStar.productProb r`. -/
theorem evenProb_eq_productProb (W H : ℕ) (L₁ L₂ L₃ L₄ : List (Gate (W * H)))
    {Φ : (A : Finset (Fin (W * H))) → (↥A → Bool) → ℂ}
    (hΦ : applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄) (allZeroState (W * H)) =
      familyProductState (gridStripFamily W H) Φ)
    (r : Fin (W * H) → Bool → ℝ)
    (hfac : ∀ (A : Finset (Fin (W * H))) (a : ↥A → Bool),
      Complex.normSq (Φ A a) = ∏ i : ↥A, r (i : Fin (W * H)) (a i)) :
    (fun x => Complex.normSq
      (applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄) (allZeroState (W * H)) x)) =
      productProb r := by
  funext x
  rw [hΦ, normSq_familyProductState]
  rw [show (∏ A ∈ gridStripFamily W H,
        Complex.normSq (Φ A (restrictBits A x))) =
      ∏ A ∈ gridStripFamily W H,
        ∏ i : ↥A, r (i : Fin (W * H)) ((restrictBits A x) i) from
    Finset.prod_congr rfl (fun A _ => hfac A (restrictBits A x))]
  exact congrFun (familyProductProb_eq_productProb
    (P := gridStripFamily W H) gridStripFamily_pairwiseDisjoint
    gridStripFamily_biUnion r) x

/-! ### Sanity checks on the edge layers and the strips

The arithmetic definitions are checked by evaluation on the smallest grids. On the
`2 × 2` grid the two horizontal `M1` edges are `(0,1)`, `(2,3)`, there is no `M3` edge,
and the two vertical edges are `(0,2)`, `(1,3)`, i.e. the `V_even` layer of a single
row pair. On the `4 × 2` grid the `M1`, `M3` and vertical layers have `4`, `2` and `4`
edges respectively. The row-pair strips of the `2 × 4` grid are blocks of four
consecutive qubits (two rows of two columns), and with a single column they are pairs
of consecutive qubits. -/

example : evenHEdges 2 2 0 = {(0, 1), (2, 3)} := by decide

example : evenHEdges 2 2 1 = ∅ := by decide

example : evenVEdges 2 2 = {(0, 2), (1, 3)} := by decide

example : (evenHEdges 4 2 0).card = 4 ∧ (evenHEdges 4 2 1).card = 2 ∧
    (evenVEdges 4 2).card = 4 := by decide

example : gridStripRows 2 4 0 = {0, 1, 2, 3} := by decide

example : gridStripRows 1 4 1 = {2, 3} := by decide

end

end QuantumComplexityTheory.Shallow2DBoundary
