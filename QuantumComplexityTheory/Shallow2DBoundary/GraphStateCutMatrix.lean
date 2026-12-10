/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.GraphState

set_option autoImplicit false

/-!

# shallow-2d formalization: the cut-matrix phase decomposition of a graph state

This file is **infrastructure** for the graph-state line of the shallow-2d
formalization (`T9.24` in the research notes).  It records
the *first* step of the graph-state cut-matrix analysis: the amplitudes of a graph
state factor, across a cut `S | Sᶜ`, into a phase that depends only on the `S` side,
a phase that depends only on the `Sᶜ` side, a phase carried by the crossing edges,
and the uniform amplitude.

* §1 splits the edge set `G` into the edges inside `S`, the edges outside `S` and
  the edges crossing the cut (`insideEdgeSet`, `outsideEdgeSet`, `crossingEdgeSet`), and
  proves that the three parts are pairwise disjoint and cover `G`
  (`disjoint_inside_outside`, `disjoint_inside_union_crossing`,
  `union_edges`).
* §2 turns the `CZ` phase `czPhase` into a product of the three restricted phases
  (`czPhase_union`, `czPhase_split_edges`).
* §3 defines the three phases `phaseInside`, `phaseOutside` and `crossPhase` on the
  cut index sets and rewrites the `CZ` phase of a glued bit string as their product
  (`czPhase_inside_glue`, `czPhase_outside_glue`, `czPhase_crossing_glue`).
* §4 states the amplitude decomposition `graphState_glue_eq`, the resulting
  matrix identity `cutMatrix_graphState_eq_diag_mul_char` (the cut matrix is a row
  diagonal, the normalised crossing kernel and a column diagonal), and the rank
  corollary `cutRank_graphState_eq_rank_crossKernel` obtained by deleting the
  nonzero row and column scalings.

**Boundary.**  This is a *phase decomposition* only.  It does **not** identify the
crossing kernel with the `F₂` character matrix of `CharacterRank.lean`, does **not**
prove the graph-state rank formula
`rank (cutMatrix (graphState G) S) = 2 ^ rank_F₂ Γ[S, Sᶜ]`, and therefore does not
claim `T9.24` or any other inventory row.  The graph is an arbitrary finitely
supported edge set `Finset (Fin n × Fin n)`; no symmetry, loop-freeness or
matching hypothesis is used, and none is needed for the identities below.

A companion note, `GraphStateCutMatrix.README.md` in this directory, records the
statements, the proof strategy and the remaining gap towards `T9.24`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped Matrix

variable {n : ℕ}

/-! ## 1. The three edge classes of a cut -/

/-- The edges of `G` with both endpoints in `S`. -/
def insideEdgeSet (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)

/-- The edges of `G` with neither endpoint in `S`. -/
def outsideEdgeSet (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  G.filter (fun e => e.1 ∉ S ∧ e.2 ∉ S)

/-- The edges of `G` crossing the cut `S | Sᶜ`.  The disjunction records the two
possible orientations of an edge; an undirected edge is represented by one of its
two orientations, and both are accepted. -/
def crossingEdgeSet (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  G.filter (fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))

lemma mem_insideEdgeSet {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    {e : Fin n × Fin n} : e ∈ insideEdgeSet G S ↔ e ∈ G ∧ e.1 ∈ S ∧ e.2 ∈ S :=
  Finset.mem_filter

lemma mem_outsideEdgeSet {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    {e : Fin n × Fin n} : e ∈ outsideEdgeSet G S ↔ e ∈ G ∧ e.1 ∉ S ∧ e.2 ∉ S :=
  Finset.mem_filter

lemma mem_crossingEdgeSet {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    {e : Fin n × Fin n} :
    e ∈ crossingEdgeSet G S ↔
      e ∈ G ∧ ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)) :=
  Finset.mem_filter

/-- The edges inside `S` and the edges outside `S` are disjoint. -/
lemma disjoint_inside_outside (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Disjoint (insideEdgeSet G S) (outsideEdgeSet G S) := by
  rw [Finset.disjoint_left]
  intro e hi ho
  rw [mem_insideEdgeSet] at hi
  rw [mem_outsideEdgeSet] at ho
  exact ho.2.1 hi.2.1

/-- The union of the inside and outside edges is disjoint from the crossing edges. -/
lemma disjoint_inside_union_crossing (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) :
    Disjoint (insideEdgeSet G S ∪ outsideEdgeSet G S) (crossingEdgeSet G S) := by
  rw [Finset.disjoint_left]
  intro e he hc
  rw [mem_crossingEdgeSet] at hc
  rcases Finset.mem_union.mp he with hi | ho
  · rw [mem_insideEdgeSet] at hi
    rcases hc.2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 hi.2.2
    · exact h1 hi.2.1
  · rw [mem_outsideEdgeSet] at ho
    rcases hc.2 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ho.2.1 h1
    · exact ho.2.2 h2

/-- **The three edge classes cover `G`.**  Every edge is inside `S`, outside `S` or
crossing the cut. -/
lemma union_edges (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    insideEdgeSet G S ∪ outsideEdgeSet G S ∪ crossingEdgeSet G S = G := by
  ext e
  constructor
  · intro he
    rcases Finset.mem_union.mp he with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact (mem_insideEdgeSet.mp h).1
      · exact (mem_outsideEdgeSet.mp h).1
    · exact (mem_crossingEdgeSet.mp h).1
  · intro hG
    by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S
    · exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_union.mpr (Or.inl (mem_insideEdgeSet.mpr ⟨hG, h1, h2⟩))))
    · exact Finset.mem_union.mpr
        (Or.inr (mem_crossingEdgeSet.mpr ⟨hG, Or.inl ⟨h1, h2⟩⟩))
    · exact Finset.mem_union.mpr
        (Or.inr (mem_crossingEdgeSet.mpr ⟨hG, Or.inr ⟨h1, h2⟩⟩))
    · exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_union.mpr (Or.inr (mem_outsideEdgeSet.mpr ⟨hG, h1, h2⟩))))

/-! ## 2. Splitting the `CZ` phase -/

/-- The `CZ` phase of a disjoint union of edge sets is the product of the phases. -/
lemma czPhase_union {M N : Finset (Fin n × Fin n)} (h : Disjoint M N)
    (x : BitString n) : czPhase (M ∪ N) x = czPhase M x * czPhase N x := by
  unfold czPhase
  rw [Finset.prod_union h]

/-- **The `CZ` phase splits over the three edge classes.** -/
lemma czPhase_split_edges (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (x : BitString n) :
    czPhase G x = czPhase (insideEdgeSet G S) x * czPhase (outsideEdgeSet G S) x *
      czPhase (crossingEdgeSet G S) x := by
  conv_lhs => rw [← union_edges G S]
  rw [czPhase_union (disjoint_inside_union_crossing G S),
    czPhase_union (disjoint_inside_outside G S)]

/-! ## 3. The three restricted phases on the cut index sets -/

/-- The phase carried by the edges inside `S`, as a function of the `S`-side
assignment only. -/
def phaseInside (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : ↥S → Bool) : ℂ :=
  ∏ e : ↥(insideEdgeSet G S),
    (if a ⟨e.1.1, (mem_insideEdgeSet.mp e.2).2.1⟩ = true ∧
        a ⟨e.1.2, (mem_insideEdgeSet.mp e.2).2.2⟩ = true then (-1 : ℂ) else 1)

/-- The phase carried by the edges outside `S`, as a function of the `Sᶜ`-side
assignment only. -/
def phaseOutside (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) : ℂ :=
  ∏ e : ↥(outsideEdgeSet G S),
    (if b ⟨e.1.1, mem_complFilter.mpr (mem_outsideEdgeSet.mp e.2).2.1⟩ = true ∧
        b ⟨e.1.2, mem_complFilter.mpr (mem_outsideEdgeSet.mp e.2).2.2⟩ = true then
      (-1 : ℂ) else 1)

/-- The phase carried by the edges crossing the cut, as a function of both
assignments: it reads each crossing edge at the glued bit string. -/
def crossPhase (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : ↥S → Bool)
    (b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) : ℂ :=
  ∏ e : ↥(crossingEdgeSet G S),
    (if glueBits S a b e.1.1 = true ∧ glueBits S a b e.1.2 = true then (-1 : ℂ) else 1)

/-- On a glued bit string, the inside-edge phase is `phaseInside`. -/
lemma czPhase_inside_glue (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : ↥S → Bool)
    (b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) :
    czPhase (insideEdgeSet G S) (glueBits S a b) = phaseInside G S a := by
  unfold czPhase phaseInside
  rw [← Finset.prod_coe_sort (s := insideEdgeSet G S)]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  rw [glueBits_of_mem (mem_insideEdgeSet.mp e.2).2.1,
    glueBits_of_mem (mem_insideEdgeSet.mp e.2).2.2]

/-- On a glued bit string, the outside-edge phase is `phaseOutside`. -/
lemma czPhase_outside_glue (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : ↥S → Bool)
    (b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) :
    czPhase (outsideEdgeSet G S) (glueBits S a b) = phaseOutside G S b := by
  unfold czPhase phaseOutside
  rw [← Finset.prod_coe_sort (s := outsideEdgeSet G S)]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  rw [glueBits_of_not_mem (mem_outsideEdgeSet.mp e.2).2.1,
    glueBits_of_not_mem (mem_outsideEdgeSet.mp e.2).2.2]

/-- On a glued bit string, the crossing-edge phase is `crossPhase`. -/
lemma czPhase_crossing_glue (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : ↥S → Bool)
    (b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) :
    czPhase (crossingEdgeSet G S) (glueBits S a b) = crossPhase G S a b := by
  unfold czPhase crossPhase
  rw [← Finset.prod_coe_sort (s := crossingEdgeSet G S)]

/-! ## 4. The amplitude and cut-matrix decomposition -/

/-- **The graph-state amplitude splits over the cut.**  The `CZ` phase of a glued
bit string is the product of the two side-local phases and the crossing phase, and
the remaining factor is the uniform amplitude. -/
theorem graphState_glue_eq (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : ↥S → Bool)
    (b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) :
    graphState G (glueBits S a b) =
      phaseInside G S a * phaseOutside G S b * crossPhase G S a b *
        plusState n (glueBits S a b) := by
  rw [graphState_apply, czPhase_split_edges, czPhase_inside_glue,
    czPhase_outside_glue, czPhase_crossing_glue]

/-- The uniform amplitude, as the constant `(√(2^n))⁻¹`. -/
lemma plusState_apply_eq (x : BitString n) :
    plusState n x = (((Real.sqrt ((2 : ℝ) ^ n) : ℝ)) : ℂ)⁻¹ := rfl

/-- The normalised crossing kernel: the uniform amplitude times the crossing phase.
This is the matrix that remains after the two side-local phases are peeled off. -/
def crossKernel (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Matrix (↥S → Bool) (↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) ℂ :=
  fun a b => (((Real.sqrt ((2 : ℝ) ^ n) : ℝ)) : ℂ)⁻¹ * crossPhase G S a b

/-- **The cut matrix of a graph state is a row diagonal times the normalised
crossing kernel times a column diagonal.**  With rows indexed by assignments on `S`
and columns by assignments on `Sᶜ`, the `S`-side and `Sᶜ`-side phases act as
nonzero row and column scalings. -/
theorem cutMatrix_graphState_eq_diag_mul_char (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) :
    cutMatrix (graphState G) S =
      Matrix.diagonal (phaseInside G S) * crossKernel G S *
        Matrix.diagonal (phaseOutside G S) := by
  ext a b
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, crossKernel]
  rw [cutMatrix_apply_eq, graphState_glue_eq, plusState_apply_eq]
  ring

/-- Every factor of the inside phase is `±1`, so the phase is nonzero. -/
lemma phaseInside_ne_zero (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : ↥S → Bool) : phaseInside G S a ≠ 0 := by
  unfold phaseInside
  rw [Finset.prod_ne_zero_iff]
  intro e _
  split <;> norm_num

/-- Every factor of the outside phase is `±1`, so the phase is nonzero. -/
lemma phaseOutside_ne_zero (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) :
    phaseOutside G S b ≠ 0 := by
  unfold phaseOutside
  rw [Finset.prod_ne_zero_iff]
  intro e _
  split <;> norm_num

/-- Every factor of the crossing phase is `±1`, so the phase is nonzero. -/
lemma crossPhase_ne_zero (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : ↥S → Bool)
    (b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) :
    crossPhase G S a b ≠ 0 := by
  unfold crossPhase
  rw [Finset.prod_ne_zero_iff]
  intro e _
  split <;> norm_num

/-- **The cut rank is the rank of the normalised crossing kernel.**  Deleting the
nonzero row and column scalings does not change the rank. -/
theorem cutRank_graphState_eq_rank_crossKernel (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) :
    cutRank (graphState G) S = Matrix.rank (crossKernel G S) := by
  rw [cutRank, cutMatrix_graphState_eq_diag_mul_char]
  have hEq : Matrix.diagonal (phaseInside G S) * crossKernel G S *
        Matrix.diagonal (phaseOutside G S) =
      ((fun a b => phaseInside G S a * crossKernel G S a b *
        phaseOutside G S b) :
        Matrix (↥S → Bool)
          (↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) ℂ) := by
    ext a b
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hEq]
  exact rank_diag_scale (crossKernel G S) (phaseInside G S) (phaseOutside G S)
    (phaseInside_ne_zero G S) (phaseOutside_ne_zero G S)

end

end QuantumComplexityTheory.Shallow2DBoundary
