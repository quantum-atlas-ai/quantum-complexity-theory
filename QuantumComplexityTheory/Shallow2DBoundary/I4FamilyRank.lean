/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.GraphStateRank

set_option autoImplicit false

/-!

# shallow-2d formalization: the rank of the `I/4` family

This file formalizes **the rank half** of the `I/4` family of the shallow-2d
formalization (`P38-4` and `P9.137` in
the research notes, see `FORMALIZATION-STATUS.md` §9.43).
The numerical resolution of §9.43 fixes the semantics as follows: the graph is the
`W = 4`, `H ≥ 1` brickwork graph with

* the staggered vertical edges `(w,h)—(w,h+1)` with `w + h` even, and
* **both** horizontal brickwork layers `(w,h)—(w+1,h)`, `w + h` even and odd,

so that altogether *every* horizontal edge of a `4 × H` grid is present.  The cut
`S` is the first two columns `w ∈ {0,1}`.  Then the crossing edges are exactly the
`H` horizontal edges `(1,h)—(2,h)`, one per row: a perfect matching.  Consequently

* `f2Rank (i4Edges H) (i4Cut H) = H` (§5), and
* `cutRank (graphState (i4Edges H)) (i4Cut H) = 2 ^ H` (§6).

* §1 fixes the vertex encoding `(h,w) ↦ h * 4 + w` on `Fin (4 * H)`.
* §2 defines the edge set `i4Edges H` by the arithmetic conditions
  `b = a + 4` (vertical, `(a / 4 + a % 4) % 2 = 0`) and `b = a + 1`
  (horizontal, `a % 4 + 1 < 4`), which is the `a < b` oriented form used by
  `graphEdgeFinset`; it also gives the coordinate-level bridge lemmas
  (`i4VertPair`, `i4HorizPair`) that show this is exactly the brickwork graph.
* §3 defines the column cut `i4Cut H = {q | q % 4 < 2}` and identifies it with the
  image description `{h * 4 + w | h < H, w ∈ {0,1}}`.
* §4 proves the crossing-edge characterisation
  `(a,b) ∈ crossingEdgeSet (i4Edges H) (i4Cut H) ↔ ∃ h, a = (h,1) ∧ b = (h,2)`.
* §5 computes the `F₂` rank `H` by exhibiting the crossing map as the identity
  matching reindexed: the range of `crossLin` is the range of the injective
  "family" map `i4FamilyMap H`, whose domain is `Fin H → ZMod 2`.
* §6 feeds this into `cutRank_graphState_eq_two_pow_f2Rank`.

**Boundary.**  This is the **rank part only**.  The two-point marginals `I/4`, the
`peel = unknown` assertion and the rank-one property of the layer-before state are
**not** formalized here, so `P38-4` / `P9.137` remain recorded as not done.  The
file does not change any existing module, and no statement about the shallow-circuit
simulation problem is claimed.

A companion note, `I4FamilyRank.README.md` in this directory, records the
statements, the proof strategy and how to reproduce the build.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped BigOperators

/-! ## 1. Vertices of the `4 × H` grid -/

/-- The grid vertex `(h, w)` of the `4 × H` grid, encoded as `h * 4 + w`. -/
def i4Vertex (H : ℕ) (h : Fin H) (w : Fin 4) : Fin (4 * H) :=
  ⟨h.val * 4 + w.val, by
    have hh := h.isLt
    have hw := w.isLt
    omega⟩

@[simp] lemma i4Vertex_val {H : ℕ} (h : Fin H) (w : Fin 4) :
    (i4Vertex H h w).val = h.val * 4 + w.val := rfl

/-- The column of a grid vertex: `(h, w) % 4 = w`. -/
@[simp] lemma i4Vertex_val_mod {H : ℕ} (h : Fin H) (w : Fin 4) :
    (i4Vertex H h w).val % 4 = w.val := by
  rw [i4Vertex_val]
  omega

/-- The row of a grid vertex: `(h, w) / 4 = h`. -/
@[simp] lemma i4Vertex_val_div {H : ℕ} (h : Fin H) (w : Fin 4) :
    (i4Vertex H h w).val / 4 = h.val := by
  rw [i4Vertex_val]
  omega

/-- Grid vertices are determined by their coordinates. -/
lemma i4Vertex_injective (H : ℕ) : Function.Injective (fun p : Fin H × Fin 4 => i4Vertex H p.1 p.2) := by
  rintro ⟨h₁, w₁⟩ ⟨h₂, w₂⟩ heq
  have hv := congrArg Fin.val heq
  simp only [i4Vertex_val] at hv
  have h₁' := h₁.isLt
  have h₂' := h₂.isLt
  have w₁' := w₁.isLt
  have w₂' := w₂.isLt
  have hrow : h₁.val = h₂.val := by omega
  have hcol : w₁.val = w₂.val := by omega
  rw [Fin.ext hrow, Fin.ext hcol]

/-- Every vertex has a row and a column. -/
lemma i4Vertex_eta {H : ℕ} (q : Fin (4 * H)) :
    i4Vertex H ⟨q.val / 4, by have := q.isLt; omega⟩
      ⟨q.val % 4, by have := q.isLt; omega⟩ = q := by
  apply Fin.ext
  simp only [i4Vertex_val]
  omega

/-! ## 2. The `I/4` edge set -/

/-- **The `I/4` graph**: vertical edges `(w,h)—(w,h+1)` with `w + h` even, plus all
horizontal edges `(w,h)—(w+1,h)` of the `4 × H` grid (the union of the two
brickwork layers).  Edges are stored in the oriented form `a < b`.

The definition is purely arithmetic: the pair `(a, b)` with `a = h * 4 + w` is
* vertical when `b = a + 4` and the parity condition `(h + w) % 2 = 0` holds;
* horizontal when `b = a + 1` and `w + 1 < 4`, i.e. the pair does not wrap around
  a row.

Rows are automatically restricted to `h + 1 < H` by `b : Fin (4 * H)`. -/
def i4Edges (H : ℕ) : Finset (Fin (4 * H) × Fin (4 * H)) :=
  Finset.univ.filter fun e =>
    (e.2.val = e.1.val + 4 ∧ (e.1.val / 4 + e.1.val % 4) % 2 = 0) ∨
    (e.2.val = e.1.val + 1 ∧ e.1.val % 4 + 1 < 4)

@[simp] lemma mem_i4Edges {H : ℕ} {a b : Fin (4 * H)} :
    (a, b) ∈ i4Edges H ↔
      (b.val = a.val + 4 ∧ (a.val / 4 + a.val % 4) % 2 = 0) ∨
      (b.val = a.val + 1 ∧ a.val % 4 + 1 < 4) := by
  simp [i4Edges]

/-- A vertical brickwork edge `(h,w)—(h+1,w)` belongs to `i4Edges H`. -/
theorem i4VertPair_mem {H : ℕ} (h : Fin H) (w : Fin 4) (hh : h.val + 1 < H)
    (hw : (h.val + w.val) % 2 = 0) :
    (i4Vertex H h w, i4Vertex H ⟨h.val + 1, hh⟩ w) ∈ i4Edges H := by
  rw [mem_i4Edges]
  left
  constructor
  · simp
    omega
  · simp
    omega

/-- A horizontal brickwork edge `(h,w)—(h,w+1)` belongs to `i4Edges H`. -/
theorem i4HorizPair_mem {H : ℕ} (h : Fin H) (w : Fin 4) (hw : w.val + 1 < 4) :
    (i4Vertex H h w, i4Vertex H h ⟨w.val + 1, hw⟩) ∈ i4Edges H := by
  rw [mem_i4Edges]
  right
  constructor
  · simp
    omega
  · simp
    omega

/-- **The `I/4` edge set is oriented**: one orientation per undirected edge. -/
theorem i4Edges_oriented (H : ℕ) :
    ∀ i j, (i, j) ∈ i4Edges H → (j, i) ∉ i4Edges H := by
  intro i j hij hji
  rw [mem_i4Edges] at hij hji
  rcases hij with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> rcases hji with ⟨h₂, -⟩ | ⟨h₂, -⟩ <;> omega

/-! ## 3. The column cut -/

/-- **The cut** `S` of the `I/4` family: the first two columns `w ∈ {0,1}`. -/
def i4Cut (H : ℕ) : Finset (Fin (4 * H)) :=
  Finset.univ.filter fun q => q.val % 4 < 2

@[simp] lemma mem_i4Cut {H : ℕ} {q : Fin (4 * H)} :
    q ∈ i4Cut H ↔ q.val % 4 < 2 := by
  simp [i4Cut]

/-- **The cut in coordinate form**: `i4Cut H = {h * 4 + w | h < H, w ∈ {0,1}}`. -/
theorem i4Cut_eq_image (H : ℕ) :
    i4Cut H = Finset.univ.image
      (fun p : Fin H × Fin 2 => i4Vertex H p.1 ⟨p.2.val, by have := p.2.isLt; omega⟩) := by
  ext q
  rw [mem_i4Cut, Finset.mem_image]
  constructor
  · intro hq
    refine ⟨(⟨q.val / 4, by have := q.isLt; omega⟩,
      ⟨q.val % 4, by omega⟩), Finset.mem_univ _, ?_⟩
    exact i4Vertex_eta q
  · rintro ⟨⟨h, w⟩, -, hq⟩
    rw [← hq]
    simp only [i4Vertex_val_mod]
    have := w.isLt
    omega

/-! ## 4. The crossing edges are the perfect matching `(1,h)—(2,h)` -/

/-- **Crossing-edge characterisation.**  The only edges of the `I/4` family that
cross the cut `S = {w ∈ {0,1}}` are the horizontal edges `(1,h)—(2,h)`, one in each
row: vertical edges stay inside a column, and the other horizontal edges have both
endpoints on the same side. -/
theorem mem_i4Crossing_iff_pair {H : ℕ} {e : Fin (4 * H) × Fin (4 * H)} :
    e ∈ crossingEdgeSet (i4Edges H) (i4Cut H) ↔
      ∃ h : Fin H, e = (i4Vertex H h 1, i4Vertex H h 2) := by
  rw [mem_crossingEdgeSet]
  constructor
  · rintro ⟨hedge, hcross⟩
    rw [mem_i4Edges] at hedge
    rcases hedge with ⟨hv, -⟩ | ⟨hh, hh4⟩
    · -- vertical edges preserve the column, so they cannot cross
      have hmod : e.2.val % 4 = e.1.val % 4 := by omega
      rcases hcross with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [mem_i4Cut] at ha hb
        omega
      · rw [mem_i4Cut] at ha hb
        omega
    · -- horizontal edges: crossing forces column `1` on the left endpoint
      have hcol : e.1.val % 4 = 1 := by
        rcases hcross with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [mem_i4Cut] at ha hb
          omega
        · rw [mem_i4Cut] at ha hb
          omega
      refine ⟨⟨e.1.val / 4, by have := e.1.isLt; omega⟩, ?_⟩
      rw [Prod.mk.injEq]
      constructor
      · apply Fin.ext
        simp only [i4Vertex_val]
        omega
      · apply Fin.ext
        simp only [i4Vertex_val]
        omega
  · rintro ⟨h, rfl⟩
    refine ⟨?_, ?_⟩
    · exact i4HorizPair_mem h 1 (by decide)
    · left
      constructor <;> rw [mem_i4Cut] <;> simp

/-- **Crossing-edge characterisation**, pair form: the only edges of the `I/4`
family that cross the cut `S = {w ∈ {0,1}}` are the horizontal edges `(1,h)—(2,h)`,
one in each row. -/
theorem mem_i4Crossing_iff {H : ℕ} {a b : Fin (4 * H)} :
    (a, b) ∈ crossingEdgeSet (i4Edges H) (i4Cut H) ↔
      ∃ h : Fin H, a = i4Vertex H h 1 ∧ b = i4Vertex H h 2 := by
  simpa only [Prod.mk.injEq] using mem_i4Crossing_iff_pair (H := H) (e := (a, b))

/-- **The crossing edges form a matching of size `H`**: one per row, pairing the
column-`1` vertex with the column-`2` vertex. -/
theorem card_i4Crossing (H : ℕ) :
    (crossingEdgeSet (i4Edges H) (i4Cut H)).card = H := by
  have hset : crossingEdgeSet (i4Edges H) (i4Cut H) =
      Finset.univ.image (fun h : Fin H => (i4Vertex H h 1, i4Vertex H h 2)) := by
    ext e
    rw [mem_i4Crossing_iff_pair, Finset.mem_image]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h, Finset.mem_univ _, rfl⟩
    · rintro ⟨h, -, rfl⟩
      exact ⟨h, rfl⟩
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro h₁ h₂ heq
    have hfirst : i4Vertex H h₁ 1 = i4Vertex H h₂ 1 := congrArg Prod.fst heq
    have hv := congrArg Fin.val hfirst
    simp only [i4Vertex_val] at hv
    exact Fin.ext (by omega)

/-! ## 5. The `F₂` rank is `H` -/

/-- The row of a cut vertex: `(h,w) ↦ h` for `w ∈ {0,1}`. -/
def i4RowOfCut {H : ℕ} (i : ↥(i4Cut H)) : Fin H :=
  ⟨i.1.val / 4, by have := i.1.isLt; omega⟩

@[simp] lemma i4RowOfCut_val {H : ℕ} (i : ↥(i4Cut H)) :
    (i4RowOfCut i).val = i.1.val / 4 := rfl

/-- The cut vertex `(h,1)`. -/
def i4LeftOfRow {H : ℕ} (h : Fin H) : ↥(i4Cut H) :=
  ⟨i4Vertex H h 1, by
    rw [mem_i4Cut, i4Vertex_val_mod]
    norm_num⟩

/-- The complement vertex `(h,2)`. -/
def i4RightOfRow {H : ℕ} (h : Fin H) : ComplIndex (i4Cut H) :=
  ⟨i4Vertex H h 2, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_i4Cut, i4Vertex_val_mod]
    norm_num⟩

@[simp] lemma i4LeftOfRow_val {H : ℕ} (h : Fin H) :
    (i4LeftOfRow h).1.val = h.val * 4 + 1 := by
  simp [i4LeftOfRow]

@[simp] lemma i4RightOfRow_val {H : ℕ} (h : Fin H) :
    (i4RightOfRow h).1.val = h.val * 4 + 2 := by
  simp [i4RightOfRow]

/-- Rows of the left column recover the row index. -/
@[simp] lemma i4RowOfCut_leftOfRow {H : ℕ} (h : Fin H) :
    i4RowOfCut (i4LeftOfRow h) = h := by
  apply Fin.ext
  rw [i4RowOfCut_val, i4LeftOfRow_val]
  omega

/-- **The bipartite crossing adjacency is the identity matching**: a cut vertex
`(h',w')` is adjacent (across the cut) to a complement vertex `(h,w)` exactly when
`w' = 1`, `w = 2` and the rows agree. -/
theorem bipAdj_i4Family {H : ℕ} (i : ↥(i4Cut H)) (j : ComplIndex (i4Cut H)) :
    bipAdj (i4Edges H) (i4Cut H) i j =
      if i.1.val % 4 = 1 ∧ j.1.val = i.1.val + 1 then (1 : ZMod 2) else 0 := by
  have hi : i.1.val % 4 < 2 := mem_i4Cut.mp i.2
  have hj : ¬ j.1.val % 4 < 2 := fun h => (Finset.mem_filter.mp j.2).2 (mem_i4Cut.mpr h)
  unfold bipAdj
  by_cases hcond : i.1.val % 4 = 1 ∧ j.1.val = i.1.val + 1
  · have hmem : (i.1, j.1) ∈ i4Edges H := by
      rw [mem_i4Edges]
      exact Or.inr ⟨hcond.2, by omega⟩
    rw [ite_eq_left hcond, ite_eq_left (Or.inl hmem)]
  · have hnot : ¬ ((i.1, j.1) ∈ i4Edges H ∨ (j.1, i.1) ∈ i4Edges H) := by
      rintro (h | h)
      · rw [mem_i4Edges] at h
        rcases h with ⟨hv, -⟩ | ⟨hh1, hh2⟩
        · omega
        · omega
      · rw [mem_i4Edges] at h
        rcases h with ⟨hv, -⟩ | ⟨hh1, hh2⟩
        · omega
        · omega
    rw [ite_eq_right hcond, ite_eq_right hnot]

/-- **The crossing map of the `I/4` family.**  A cut vertex `(h',1)` is mapped to
the value of the assignment at the complement vertex `(h',2)`; every other cut
vertex is mapped to `0`. -/
theorem crossLin_i4Family_apply (H : ℕ) (c : ComplIndex (i4Cut H) → ZMod 2)
    (i : ↥(i4Cut H)) :
    crossLin (i4Edges H) (i4Cut H) c i =
      if i.1.val % 4 = 1 then c (i4RightOfRow (i4RowOfCut i)) else 0 := by
  rw [crossLin_apply]
  by_cases hi : i.1.val % 4 = 1
  · rw [ite_eq_left hi]
    have hpartner : (i4RightOfRow (i4RowOfCut i)).1.val = i.1.val + 1 := by
      rw [i4RightOfRow_val, i4RowOfCut_val]
      omega
    have hzero : ∀ j ∈ (Finset.univ : Finset (ComplIndex (i4Cut H))),
        j ≠ i4RightOfRow (i4RowOfCut i) → bipAdj (i4Edges H) (i4Cut H) i j * c j = 0 := by
      intro j _ hjne
      rw [bipAdj_i4Family]
      have hcond : ¬ (i.1.val % 4 = 1 ∧ j.1.val = i.1.val + 1) := by
        rintro ⟨-, hval⟩
        exact hjne (Subtype.ext (Fin.ext (by rw [hpartner, hval])))
      rw [ite_eq_right hcond, zero_mul]
    rw [Finset.sum_eq_single (i4RightOfRow (i4RowOfCut i)) hzero
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [bipAdj_i4Family, ite_eq_left ⟨hi, hpartner⟩, one_mul]
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [bipAdj_i4Family]
    have hcond : ¬ (i.1.val % 4 = 1 ∧ j.1.val = i.1.val + 1) := fun h => hi h.1
    rw [ite_eq_right hcond, zero_mul]

/-- **The family reindexing map**: keep the values of a family `Fin H → ZMod 2` on
the cut vertices `(h,1)` and set all other cut vertices to `0`. -/
def i4FamilyMap (H : ℕ) : (Fin H → ZMod 2) →ₗ[ZMod 2] (↥(i4Cut H) → ZMod 2) where
  toFun v i := if i.1.val % 4 = 1 then v (i4RowOfCut i) else 0
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' a v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    split <;> simp

/-- The values of `i4FamilyMap` on the cut vertices `(h,1)` are the family values. -/
@[simp] lemma i4FamilyMap_leftOfRow (H : ℕ) (v : Fin H → ZMod 2) (h : Fin H) :
    i4FamilyMap H v (i4LeftOfRow h) = v h := by
  simp [i4FamilyMap]

/-- **The family map is injective.** -/
theorem i4FamilyMap_injective (H : ℕ) : Function.Injective (i4FamilyMap H) := by
  intro v w hvw
  funext h
  have := congrFun hvw (i4LeftOfRow h)
  simpa using this

/-- The values of `i4FamilyMap` are the `if`-expression of the definition. -/
@[simp] lemma i4FamilyMap_apply (H : ℕ) (v : Fin H → ZMod 2) (i : ↥(i4Cut H)) :
    i4FamilyMap H v i = if i.1.val % 4 = 1 then v (i4RowOfCut i) else 0 := rfl

/-- **The range of the crossing map is the range of the family map.** -/
theorem range_crossLin_i4Family (H : ℕ) :
    LinearMap.range (crossLin (i4Edges H) (i4Cut H)) =
      LinearMap.range (i4FamilyMap H) := by
  apply le_antisymm
  · rintro g ⟨c, rfl⟩
    refine ⟨fun h => c (i4RightOfRow h), ?_⟩
    funext i
    rw [crossLin_i4Family_apply, i4FamilyMap_apply]
  · rintro g ⟨v, rfl⟩
    let c : ComplIndex (i4Cut H) → ZMod 2 :=
      fun j => if j.1.val % 4 = 2 then v ⟨j.1.val / 4, by have := j.1.isLt; omega⟩ else 0
    refine ⟨c, ?_⟩
    funext i
    rw [crossLin_i4Family_apply, i4FamilyMap_apply]
    by_cases hi : i.1.val % 4 = 1
    · have hmod : (i4RightOfRow (i4RowOfCut i)).1.val % 4 = 2 := by
        rw [i4RightOfRow_val]
        omega
      simp only [hi, ite_true]
      show c (i4RightOfRow (i4RowOfCut i)) = v (i4RowOfCut i)
      dsimp only [c]
      rw [ite_eq_left hmod]
      congr 1
      apply Fin.ext
      simp only [i4RightOfRow_val, i4RowOfCut_val]
      omega
    · simp only [hi, ite_false]

/-- **The `F₂` rank of the `I/4` cut is `H`.**  The crossing map is a reindexed
copy of the identity on `Fin H → ZMod 2`: each row contributes one independent
crossing coordinate. -/
theorem f2Rank_i4Family (H : ℕ) : f2Rank (i4Edges H) (i4Cut H) = H := by
  rw [f2Rank_eq_finrank_range, range_crossLin_i4Family,
    ← (LinearEquiv.ofInjective (i4FamilyMap H) (i4FamilyMap_injective H)).finrank_eq]
  rw [Module.finrank_fintype_fun_eq_card]
  simp

/-! ## 6. The cut rank of the `I/4` family -/

/-- **P38-4 / P9.137, rank part**: the cut rank of the `I/4` family graph state
across the first two columns is `2 ^ H`. -/
theorem cutRank_i4Family (H : ℕ) :
    cutRank (graphState (i4Edges H)) (i4Cut H) = 2 ^ H := by
  rw [cutRank_graphState_eq_two_pow_f2Rank (i4Edges H) (i4Cut H) (i4Edges_oriented H),
    f2Rank_i4Family]

end

end QuantumComplexityTheory.Shallow2DBoundary
