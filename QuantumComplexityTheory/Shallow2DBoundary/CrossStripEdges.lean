import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.EffectiveGraph
import QuantumComplexityTheory.Shallow2DBoundary.RowCutProfile
import QuantumComplexityTheory.Shallow2DBoundary.RowPairStrip

/-!

# shallow-2d formalization: the cross-strip edge count of `G_alt` (P9.29)

Source: `PAPER-STRUCTURED-v20.md` §9.22.2, proposition P9.29 (inventory row
`P9.29`, "P15 命题 2.2"): for the staggered vertical layer
`V_alt : (w,h) — (w,h+1)` whenever `w + h` is even, the graph `G_alt` has exactly
`⌊W/2⌋ · ⌊(H-1)/2⌋` edges joining two different row-pair strips.

Objects:

* `vAltAdj W H u v`: the `V_alt` vertical edge `(w,h) — (w,h+1)`, written on the
  **lower** endpoint `u = (w,h)` with the parity condition `(w+h) % 2 = 0`;
* `vAltEdges W H`: the `V_alt` edges of the grid, each listed once in the
  orientation lower endpoint → upper endpoint;
* `gAltAdj W H u v = hAdjM1 ∨ vAltAdj ∨ hAdjM3`: the two-qubit adjacency of the whole
  `G_alt` gate graph (horizontal layers plus the staggered vertical layer);
* `crossesStrip u v`: the two cells `u`, `v` have different row-pair strip
  indices `stripOfRow`;
* `vAltCrossEdges W H`: the `V_alt` edges that cross a row-pair strip boundary;
* `oddColumns W`, `seamRows H`: the odd columns and the odd row seams
  `h = 2i + 1` with a row above them, whose product `crossStripLowerEnds W H`
  indexes the cross-strip edges by their lower endpoint.

Main results:

* `exists_stripCells_iff_stripOfRow_eq`: two cells lie in a common row-pair
  strip `R_j` of `RowPairStrip.lean` iff their `stripOfRow` indices agree, so
  `crossesStrip` is the honest reading of "the edge joins two different strips";
* `crossesStrip_iff_odd`: a `V_alt` edge crosses a strip boundary iff its **lower**
  row is odd — this is the geometric content of the count;
* `gAltAdj_and_crossesStrip_iff`: the crossing edges of `G_alt` (horizontal layers
  `M1`, `M3` together with `V_alt`) are exactly the crossing `V_alt` edges, since
  horizontal edges keep their row;
* `mem_vAltCrossEdges`: a pair `(u, v)` is a cross-strip edge iff `u` has odd
  column, odd row, a row above it, and `v` is the cell one row above `u`;
* `vAltCrossEdges_card`: the cross-strip edges are in bijection with
  `crossStripLowerEnds W H` (a lower endpoint determines its edge), so the two
  cardinalities agree;
* `oddColumns_card`, `seamRows_card`, `crossStripLowerEnds_card`: the count
  `W / 2` of odd columns, the count `(H - 1) / 2` of odd row seams, and
* `crossStripEdges_card`: **P9.29**,
  `#(cross-strip V_alt edges) = W / 2 * ((H - 1) / 2)`.

Scope. This file is a pure counting statement about the `V_alt` layer, together
with the parity criterion that identifies the crossing edges. It does not
formalize the surrounding P15 claims: connectivity of `G_alt` (P9.28), the
strip-formula counterexample (T9.30), path/tree width (P9.32), or any
state-level, rank-level or complexity-level assertion. See `README.md`,
phase 2at, for the explicit list of what is left open.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-! ### The staggered vertical layer `V_alt` -/

/-- **The `V_alt` vertical edge `(w,h) — (w,h+1)`.** The cell `u = (w,h)` is joined
to its upper neighbour `v = (w,h+1)` whenever `(w + h) % 2 = 0`, i.e. whenever `w`
and `h` have the same parity. Following the source, the parity condition is read on
the **lower** endpoint `(w,h)`. -/
def vAltAdj (W H : ℕ) (u v : GridV W H) : Prop :=
  u.1 = v.1 ∧ v.2.val = u.2.val + 1 ∧ (u.1.val + u.2.val) % 2 = 0

instance decidableVAltAdj (W H : ℕ) : DecidableRel (vAltAdj W H) :=
  fun u v => by unfold vAltAdj; infer_instance

/-- **The `V_alt` edges of the `W × H` grid**, each listed once in the orientation
lower endpoint → upper endpoint. -/
def vAltEdges (W H : ℕ) : Finset (GridV W H × GridV W H) :=
  Finset.univ.filter (fun e => vAltAdj W H e.1 e.2)

/-- **The two cells lie in different row-pair strips**: their strip indices
`stripOfRow` (the row's half, `RowCutProfile.lean`) differ. -/
def crossesStrip {W H : ℕ} (u v : GridV W H) : Prop :=
  stripOfRow u.2 ≠ stripOfRow v.2

instance decidableCrossesStrip (W H : ℕ) :
    DecidableRel (crossesStrip (W := W) (H := H)) :=
  fun u v => by unfold crossesStrip; infer_instance

/-- **The cross-strip `V_alt` edges**: `V_alt` edges whose two endpoints lie in
different row-pair strips. -/
def vAltCrossEdges (W H : ℕ) : Finset (GridV W H × GridV W H) :=
  (vAltEdges W H).filter (fun e => crossesStrip e.1 e.2)

/-- Membership in the full `V_alt` edge set, read on the lower endpoint. -/
@[simp] lemma mem_vAltEdges {W H : ℕ} {u v : GridV W H} :
    (u, v) ∈ vAltEdges W H ↔ vAltAdj W H u v := by
  simp [vAltEdges]

/-! ### Crossing a row-pair strip means an odd lower row -/

/-- Two cells lie in a common row-pair strip `R_j = stripCells W H j` iff their row
strip indices agree. This ties `crossesStrip` to the strips of
`RowPairStrip.lean`. -/
theorem exists_stripCells_iff_stripOfRow_eq {W H : ℕ} (u v : GridV W H) :
    (∃ j, u ∈ stripCells W H j ∧ v ∈ stripCells W H j) ↔
      stripOfRow u.2 = stripOfRow v.2 := by
  constructor
  · rintro ⟨j, hu, hv⟩
    rw [mem_stripCells] at hu hv
    show u.2.val / 2 = v.2.val / 2
    rw [hu, hv]
  · intro h
    refine ⟨u.2.val / 2, by simp, ?_⟩
    simp only [mem_stripCells]
    exact h.symm

/-- Stepping up from an **even** row stays in the same row-pair strip. -/
lemma stripOfRow_succ_of_even {H : ℕ} {h : Fin H} (h2 : h.val % 2 = 0)
    (hh : h.val + 1 < H) :
    stripOfRow (⟨h.val + 1, hh⟩ : Fin H) = stripOfRow h := by
  unfold stripOfRow
  simp only
  exact div_two_succ_of_even h2

/-- Stepping up from an **odd** row moves to the next row-pair strip. -/
lemma stripOfRow_succ_of_odd {H : ℕ} {h : Fin H} (h2 : h.val % 2 = 1)
    (hh : h.val + 1 < H) :
    stripOfRow (⟨h.val + 1, hh⟩ : Fin H) = stripOfRow h + 1 := by
  unfold stripOfRow
  simp only
  omega

/-- **A `V_alt` edge crosses a row-pair strip boundary iff its lower row is odd.**
This is the geometric content of P9.29: the crossing edges are indexed by the row
seams `h = 2i + 1`. -/
theorem crossesStrip_iff_odd {W H : ℕ} {u v : GridV W H} (hv : vAltAdj W H u v) :
    crossesStrip u v ↔ u.2.val % 2 = 1 := by
  obtain ⟨-, hrow, -⟩ := hv
  have hb : u.2.val + 1 < H := by
    have := v.2.isLt
    omega
  have hveq : v.2 = (⟨u.2.val + 1, hb⟩ : Fin H) := Fin.ext hrow
  rw [crossesStrip, hveq]
  constructor
  · intro hne
    rcases Nat.mod_two_eq_zero_or_one u.2.val with he | ho
    · exfalso
      exact hne (stripOfRow_succ_of_even he hb).symm
    · exact ho
  · intro ho
    rw [stripOfRow_succ_of_odd ho hb]
    omega

/-! ### Only the vertical layer can cross a strip boundary

`G_alt` keeps the two horizontal brickwork layers and replaces the paired vertical
layer by `V_alt`. A horizontal edge keeps its row, hence stays inside one row-pair
strip; therefore the crossing edges of the gate graph are exactly the crossing
`V_alt` edges. -/

/-- A horizontal edge of the `M1` layer keeps its row, so it does not cross a
row-pair strip boundary. -/
lemma not_crossesStrip_of_hAdjM1 {W H : ℕ} {u v : GridV W H} (h : hAdjM1 u v) :
    ¬ crossesStrip u v := by
  obtain ⟨hr, -, -⟩ := h
  intro hc
  exact hc (by rw [hr])

/-- A horizontal edge of the `M3` layer keeps its row, so it does not cross a
row-pair strip boundary. -/
lemma not_crossesStrip_of_hAdjM3 {W H : ℕ} {u v : GridV W H} (h : hAdjM3 u v) :
    ¬ crossesStrip u v := by
  obtain ⟨hr, -, -⟩ := h
  intro hc
  exact hc (by rw [hr])

/-- **The two-qubit adjacency of `G_alt`**: the horizontal layers `M1` and `M3` together
with the staggered vertical layer `V_alt`. -/
def gAltAdj (W H : ℕ) (u v : GridV W H) : Prop :=
  hAdjM1 u v ∨ vAltAdj W H u v ∨ hAdjM3 u v

instance decidableGAltAdj (W H : ℕ) : DecidableRel (gAltAdj W H) :=
  fun u v => by unfold gAltAdj; infer_instance

/-- **Only `V_alt` edges can cross a row-pair boundary.** -/
theorem vAltAdj_of_gAltAdj_of_crossesStrip {W H : ℕ} {u v : GridV W H}
    (h : gAltAdj W H u v) (hc : crossesStrip u v) : vAltAdj W H u v := by
  rcases h with h1 | h2 | h3
  · exact absurd hc (not_crossesStrip_of_hAdjM1 h1)
  · exact h2
  · exact absurd hc (not_crossesStrip_of_hAdjM3 h3)

/-- Every `V_alt` edge is an edge of `G_alt`. -/
theorem gAltAdj_of_vAltAdj {W H : ℕ} {u v : GridV W H} (h : vAltAdj W H u v) :
    gAltAdj W H u v :=
  Or.inr (Or.inl h)

/-- **The crossing edges of `G_alt` are exactly the crossing `V_alt` edges.** This is
the sense in which `vAltCrossEdges` counts the cross-strip edges of the gate graph of
proposition P9.29: horizontal edges never cross, and every crossing `V_alt` edge is an
edge of `G_alt`. -/
theorem gAltAdj_and_crossesStrip_iff {W H : ℕ} {u v : GridV W H} :
    (gAltAdj W H u v ∧ crossesStrip u v) ↔ (vAltAdj W H u v ∧ crossesStrip u v) := by
  constructor
  · rintro ⟨h, hc⟩
    exact ⟨vAltAdj_of_gAltAdj_of_crossesStrip h hc, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨gAltAdj_of_vAltAdj h, hc⟩

/-! ### The lower endpoints of the cross-strip edges

Each crossing edge is determined by its lower endpoint `(w,h)`: the column `w` must
be odd (because `w + h` is even and `h` is odd), and `h` must be an odd row seam,
i.e. an odd row with a row above it. These lower endpoints therefore form the
product of the odd columns with the odd row seams. -/

/-- The odd columns of a `W`-column grid. -/
def oddColumns (W : ℕ) : Finset (Fin W) :=
  Finset.univ.filter (fun w => w.val % 2 = 1)

/-- The **row seams** of an `H`-row grid: rows `h = 2i + 1` that have a row above
them. These are exactly the `⌊(H-1)/2⌋` lower rows of a possible strip-crossing
vertical edge. -/
def seamRows (H : ℕ) : Finset (Fin H) :=
  Finset.univ.filter (fun h => h.val % 2 = 1 ∧ h.val + 1 < H)

/-- **The lower endpoints of the cross-strip `V_alt` edges**: an odd column times an
odd row seam. -/
def crossStripLowerEnds (W H : ℕ) : Finset (GridV W H) :=
  oddColumns W ×ˢ seamRows H

@[simp] lemma mem_oddColumns {W : ℕ} {w : Fin W} :
    w ∈ oddColumns W ↔ w.val % 2 = 1 := by
  simp [oddColumns]

@[simp] lemma mem_seamRows {H : ℕ} {h : Fin H} :
    h ∈ seamRows H ↔ h.val % 2 = 1 ∧ h.val + 1 < H := by
  simp [seamRows]

@[simp] lemma mem_crossStripLowerEnds {W H : ℕ} {p : GridV W H} :
    p ∈ crossStripLowerEnds W H ↔
      p.1.val % 2 = 1 ∧ p.2.val % 2 = 1 ∧ p.2.val + 1 < H := by
  simp [crossStripLowerEnds]

/-- Membership in the cross-strip edge set, in coordinates. -/
theorem mem_vAltCrossEdges {W H : ℕ} {u v : GridV W H} :
    (u, v) ∈ vAltCrossEdges W H ↔
      u.1.val % 2 = 1 ∧ u.2.val % 2 = 1 ∧ u.2.val + 1 < H ∧
        v.1 = u.1 ∧ v.2.val = u.2.val + 1 := by
  rw [vAltCrossEdges, Finset.mem_filter, mem_vAltEdges]
  constructor
  · rintro ⟨hadj, hcross⟩
    obtain ⟨hc, hr, hpar⟩ := hadj
    have ho : u.2.val % 2 = 1 := (crossesStrip_iff_odd ⟨hc, hr, hpar⟩).mp hcross
    have hb : u.2.val + 1 < H := by
      have := v.2.isLt
      omega
    have ho1 : u.1.val % 2 = 1 := by omega
    exact ⟨ho1, ho, hb, hc.symm, hr⟩
  · rintro ⟨ho1, ho2, hb, hv1, hv2⟩
    have hpar : (u.1.val + u.2.val) % 2 = 0 := by omega
    refine ⟨⟨hv1.symm, hv2, hpar⟩, ?_⟩
    exact (crossesStrip_iff_odd ⟨hv1.symm, hv2, hpar⟩).mpr ho2

/-! ### Counting odd columns and odd row seams

The two counts `W / 2` and `(H - 1) / 2` are obtained by the explicit bijection
`k ↦ 2k + 1` from `Fin (W / 2)`, respectively `Fin ((H - 1) / 2)`. -/

/-- The map `k ↦ 2k + 1` from `Fin (n / 2)` onto the odd cells of `Fin n`. -/
def oddSucc (n : ℕ) : Fin (n / 2) → Fin n :=
  fun k =>
    ⟨2 * k.val + 1, by
      have h1 : k.val < n / 2 := k.isLt
      have h2 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
      omega⟩

lemma oddSucc_injective (n : ℕ) : Function.Injective (oddSucc n) := by
  intro a b hab
  have h := congrArg Fin.val hab
  simp only [oddSucc] at h
  exact Fin.ext (by omega)

/-- **The odd columns are exactly the image of `k ↦ 2k + 1`.** -/
lemma oddColumns_eq_image (n : ℕ) :
    oddColumns n = Finset.univ.image (oddSucc n) := by
  ext w
  constructor
  · intro hw
    rw [mem_oddColumns] at hw
    have hwval : w.val = 2 * (w.val / 2) + 1 := by
      have := Nat.div_add_mod w.val 2
      omega
    have hk : w.val / 2 < n / 2 := by omega
    refine Finset.mem_image.mpr ⟨⟨w.val / 2, hk⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp only [oddSucc]
    omega
  · intro hw
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hw
    rw [← hk, mem_oddColumns]
    simp only [oddSucc]
    omega

/-- **There are `W / 2` odd columns.** -/
theorem oddColumns_card (W : ℕ) : (oddColumns W).card = W / 2 := by
  rw [oddColumns_eq_image, Finset.card_image_of_injective _ (oddSucc_injective W),
    Finset.card_univ, Fintype.card_fin]

/-- The map `k ↦ 2k + 1` from `Fin ((H - 1) / 2)` onto the row seams of `Fin H`. -/
def seamSucc (H : ℕ) : Fin ((H - 1) / 2) → Fin H :=
  fun k =>
    ⟨2 * k.val + 1, by
      have h1 : k.val < (H - 1) / 2 := k.isLt
      have h2 : (H - 1) / 2 * 2 ≤ H - 1 := Nat.div_mul_le_self (H - 1) 2
      omega⟩

lemma seamSucc_injective (H : ℕ) : Function.Injective (seamSucc H) := by
  intro a b hab
  have h := congrArg Fin.val hab
  simp only [seamSucc] at h
  exact Fin.ext (by omega)

/-- **The row seams are exactly the image of `k ↦ 2k + 1`.** -/
lemma seamRows_eq_image (H : ℕ) :
    seamRows H = Finset.univ.image (seamSucc H) := by
  ext h
  constructor
  · intro hh
    rw [mem_seamRows] at hh
    obtain ⟨hodd, hlt⟩ := hh
    have hhval : h.val = 2 * (h.val / 2) + 1 := by
      have := Nat.div_add_mod h.val 2
      omega
    have hk : h.val / 2 < (H - 1) / 2 := by omega
    refine Finset.mem_image.mpr ⟨⟨h.val / 2, hk⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp only [seamSucc]
    omega
  · intro hh
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hh
    rw [← hk, mem_seamRows]
    simp only [seamSucc]
    constructor <;> omega

/-- **There are `(H - 1) / 2` odd row seams.** -/
theorem seamRows_card (H : ℕ) : (seamRows H).card = (H - 1) / 2 := by
  rw [seamRows_eq_image, Finset.card_image_of_injective _ (seamSucc_injective H),
    Finset.card_univ, Fintype.card_fin]

/-- **The lower endpoints of the crossing edges: `W / 2 * ((H - 1) / 2)` cells.** -/
theorem crossStripLowerEnds_card (W H : ℕ) :
    (crossStripLowerEnds W H).card = W / 2 * ((H - 1) / 2) := by
  rw [crossStripLowerEnds, Finset.card_product, oddColumns_card, seamRows_card]

/-! ### The cross-strip edges are counted by their lower endpoints -/

/-- The `V_alt` edge with lower endpoint `p`, when `p` has a row above it. -/
def vAltEdgeOf (W H : ℕ) (p : GridV W H) (hp : p.2.val + 1 < H) :
    GridV W H × GridV W H :=
  ((p.1, p.2), (p.1, (⟨p.2.val + 1, hp⟩ : Fin H)))

/-- **The cross-strip edges are in bijection with their lower endpoints.** The map
sends the lower endpoint `p` to the edge from `p` to the cell one row above it; the
inverse sends an edge to its lower endpoint. -/
theorem crossStripLowerEnds_card_eq (W H : ℕ) :
    (crossStripLowerEnds W H).card = (vAltCrossEdges W H).card := by
  refine Finset.card_bij
    (fun (p : GridV W H) (hp : p ∈ crossStripLowerEnds W H) =>
      vAltEdgeOf W H p (mem_crossStripLowerEnds.mp hp).2.2) ?_ ?_ ?_
  · intro p hp
    rw [mem_vAltCrossEdges]
    obtain ⟨ho1, ho2, hb⟩ := mem_crossStripLowerEnds.mp hp
    exact ⟨ho1, ho2, hb, rfl, rfl⟩
  · intro p hp q hq heq
    have h : (p.1, p.2) = (q.1, q.2) := congrArg Prod.fst heq
    simpa using h
  · intro e he
    obtain ⟨u, v⟩ := e
    rw [mem_vAltCrossEdges] at he
    obtain ⟨ho1, ho2, hb, hv1, hv2⟩ := he
    refine ⟨u, mem_crossStripLowerEnds.mpr ⟨ho1, ho2, hb⟩, ?_⟩
    simp only [vAltEdgeOf]
    exact Prod.ext rfl (Prod.ext hv1.symm (Fin.ext hv2.symm))

/-- **The cross-strip edges have as many elements as their lower endpoints.** -/
theorem vAltCrossEdges_card (W H : ℕ) :
    (vAltCrossEdges W H).card = (crossStripLowerEnds W H).card :=
  (crossStripLowerEnds_card_eq W H).symm

/-- **P9.29: the cross-strip edge count of `G_alt`.**
The staggered vertical layer `V_alt : (w,h) — (w,h+1)` (for `w + h` even) has exactly
`⌊W/2⌋ · ⌊(H-1)/2⌋` edges joining two different row-pair strips. -/
theorem crossStripEdges_card (W H : ℕ) :
    (vAltCrossEdges W H).card = W / 2 * ((H - 1) / 2) := by
  rw [vAltCrossEdges_card, crossStripLowerEnds_card]

/-! ### Sanity checks on the shapes measured in the source

The source's experiment E1 records `4×4/5×4 → 2`, `4×5 → 4`, `3×6 → 2`, `6×3 → 3`,
`6×6 → 6` cross-strip edges, and `0` whenever `H = 2` or `W = 1`. It also records
`18` edges of `G_alt` on `4 × 4` against `20` for `G_pair`, the difference being
`12` horizontal edges plus `6` vertical ones. -/

example : (vAltCrossEdges 4 4).card = 2 := by decide

example : (vAltCrossEdges 5 4).card = 2 := by decide

example : (vAltCrossEdges 4 5).card = 4 := by decide

example : (vAltCrossEdges 3 6).card = 2 := by decide

example : (vAltCrossEdges 6 3).card = 3 := by decide

example : (vAltCrossEdges 6 6).card = 6 := by decide

example : (vAltCrossEdges 10 2).card = 0 := by decide

example : (vAltCrossEdges 8 2).card = 0 := by decide

example : (vAltCrossEdges 1 6).card = 0 := by decide

/-- On `4 × 4` the staggered vertical layer has `6` edges (the source's `18` edges of
`G_alt` are these six plus the `12` horizontal edges). -/
example : (vAltEdges 4 4).card = 6 := by decide

end QuantumComplexityTheory.Shallow2DBoundary
