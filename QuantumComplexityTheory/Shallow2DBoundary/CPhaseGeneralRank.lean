/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.DiagonalCPhase

set_option autoImplicit false

/-!

# shallow-2d formalization: P9.107 with arbitrary (non-crossing) edges

Source: the research draft,
proposition P9.107 (inventory line `P9.107`, source doc P30-3).

`DiagonalCPhase.lean` proves the rank-one criterion of P9.107 under the
hypothesis `hcross : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∉ S`, i.e. for circuits whose edge
set consists only of edges crossing the cut from `S` to `Sᶜ`.  Proposition
P9.107 allows arbitrary edge sets: an edge that does not cross the cut
contributes a factor that depends on one side only (inside `S` or inside `Sᶜ`),
so it only rescales rows or columns and does **not** affect the rank-one
criterion.  This file removes `hcross` from the whole-edge-set statements and
keeps it only where it belongs, on the crossing edges.

* §1 the forward-crossing subset `crossingSubset E S` and its relation to the
  crossing edge set `crossingEdgeSet E S`;
* §2 `phaseMatrix_crossingSubset_eq`: the phase matrix only depends on the
  crossing edges, so it may be computed from `crossingSubset E S`;
* §3 `phaseMatrix_rank_eq_one_iff_general`: the rank-one criterion for an
  arbitrary edge set `E`, with `hcross` assumed only on `crossingEdgeSet E S`;
* §4 `cutRank_applyCPhaseCircuit_eq_one_iff_general`: the cumulative criterion
  for a whole `CPhase` circuit with arbitrary non-crossing edges;
* §5 consistency checks with a nontrivial phase on a non-crossing (loop) edge.

**Boundary.**  A `CPhase` is symmetric in its two endpoints, but the repository
convention stores each crossing edge in the orientation `S → Sᶜ` (see
`DiagonalCPhase.lean` and `CPhaseLayer.lean`).  The results below therefore keep
the hypothesis `hcross` *restricted to the crossing edges*
`crossingEdgeSet E S`; this is the precise statement of the convention.  Without
it the criterion is false: a crossing edge stored as `(q, p)` with `q ∉ S` and
`p ∈ S` is not covered by the forward condition but still contributes a genuine
`2 × 2` minor, and if both orientations of one unordered edge are stored their
angles add.  Non-crossing edges (both endpoints in `S`, or both outside `S`)
are completely unrestricted and may carry arbitrary nontrivial angles.  The
input is still the fully supported product amplitude `productAmplitude f` with
all amplitudes nonzero.  No existing module is modified.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped Matrix BigOperators

variable {n : ℕ}

/-! ## 1. The forward-crossing subset and the crossing edge set -/

/-- The edges of `E` crossing the cut in the forward orientation `S → Sᶜ`. -/
def crossingSubset (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  E.filter (fun e => e.1 ∈ S ∧ e.2 ∉ S)

/-- The edges of `E` crossing the cut in the reverse orientation `Sᶜ → S`. -/
def reverseCrossingSubset (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  E.filter (fun e => e.1 ∉ S ∧ e.2 ∈ S)

lemma mem_crossingSubset {E : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    {e : Fin n × Fin n} :
    e ∈ crossingSubset E S ↔ e ∈ E ∧ e.1 ∈ S ∧ e.2 ∉ S :=
  Finset.mem_filter

lemma mem_reverseCrossingSubset {E : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    {e : Fin n × Fin n} :
    e ∈ reverseCrossingSubset E S ↔ e ∈ E ∧ e.1 ∉ S ∧ e.2 ∈ S :=
  Finset.mem_filter

/-- The crossing edge set is the disjoint union of its forward and reverse parts. -/
lemma crossingEdgeSet_eq_crossingSubset_union_reverse (E : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) :
    crossingEdgeSet E S = crossingSubset E S ∪ reverseCrossingSubset E S := by
  ext e
  rw [mem_crossingEdgeSet, Finset.mem_union, mem_crossingSubset, mem_reverseCrossingSubset]
  constructor
  · rintro ⟨hE, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨hE, h1, h2⟩
    · exact Or.inr ⟨hE, h1, h2⟩
  · rintro (⟨hE, h1, h2⟩ | ⟨hE, h1, h2⟩)
    · exact ⟨hE, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨hE, Or.inr ⟨h1, h2⟩⟩

/-- The forward and reverse crossing parts are disjoint. -/
lemma disjoint_crossingSubset_reverse (E : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) :
    Disjoint (crossingSubset E S) (reverseCrossingSubset E S) := by
  rw [Finset.disjoint_left]
  intro e hf hr
  exact (mem_reverseCrossingSubset.mp hr).2.1 (mem_crossingSubset.mp hf).2.1

/-- If every crossing edge is stored in the forward orientation, the crossing edge
set is the forward-crossing subset. -/
lemma crossingEdgeSet_eq_crossingSubset (E : Finset (Fin n × Fin n))
    (S : Finset (Fin n))
    (hcross : ∀ e ∈ crossingEdgeSet E S, e.1 ∈ S ∧ e.2 ∉ S) :
    crossingEdgeSet E S = crossingSubset E S := by
  rw [crossingEdgeSet_eq_crossingSubset_union_reverse]
  ext e
  simp only [Finset.mem_union, mem_crossingSubset, mem_reverseCrossingSubset]
  constructor
  · rintro (h | h)
    · exact h
    · have hc : e ∈ crossingEdgeSet E S := by
        rw [crossingEdgeSet_eq_crossingSubset_union_reverse]
        exact Finset.mem_union.mpr (Or.inr (mem_reverseCrossingSubset.mpr h))
      exact absurd (hcross e hc).1 h.2.1
  · exact Or.inl

/-! ## 2. The phase matrix only depends on the crossing edges -/

/-- Every edge of the forward-crossing subset crosses the cut, so it is kept by
the crossing filter. -/
lemma crossingEdgeSet_crossingSubset (E : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) :
    crossingEdgeSet (crossingSubset E S) S = crossingSubset E S := by
  ext e
  simp only [mem_crossingEdgeSet, mem_crossingSubset]
  constructor
  · rintro ⟨⟨hE, h1, h2⟩, _⟩
    exact ⟨hE, h1, h2⟩
  · rintro ⟨hE, h1, h2⟩
    exact ⟨⟨hE, h1, h2⟩, Or.inl ⟨h1, h2⟩⟩

/-- **The phase matrix is unchanged by dropping the edges that do not cross the
cut.**  Both products run over `crossingEdgeSet E S`, which is the forward
subset when every crossing edge is stored in the forward orientation. -/
theorem phaseMatrix_crossingSubset_eq (E : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) (w : Fin n × Fin n → ℝ)
    (hcross : ∀ e ∈ crossingEdgeSet E S, e.1 ∈ S ∧ e.2 ∉ S) :
    phaseMatrix E S w = phaseMatrix (crossingSubset E S) S w := by
  unfold phaseMatrix
  rw [crossingEdgeSet_eq_crossingSubset E S hcross,
    crossingEdgeSet_crossingSubset]

/-! ## 3. The rank-one criterion for an arbitrary edge set -/

/-- **P9.107, rank-one criterion without a hypothesis on the non-crossing edges.**
For an arbitrary edge set `E` whose crossing edges are stored in the forward
orientation, the crossing phase matrix has rank one exactly when every
forward-crossing edge of `E` carries a trivial `CPhase` angle.  Edges inside `S`
or inside `Sᶜ` are unrestricted. -/
theorem phaseMatrix_rank_eq_one_iff_general (E : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) (w : Fin n × Fin n → ℝ)
    (hcross : ∀ e ∈ crossingEdgeSet E S, e.1 ∈ S ∧ e.2 ∉ S) :
    (phaseMatrix E S w).rank = 1 ↔
      ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∉ S → IsTrivialCPhaseAngle (w e) := by
  rw [phaseMatrix_crossingSubset_eq E S w hcross]
  rw [phaseMatrix_rank_eq_one_iff (crossingSubset E S) S w
    (fun e he => (mem_crossingSubset.mp he).2)]
  constructor
  · intro h e he hfwd
    exact h e (mem_crossingSubset.mpr ⟨he, hfwd⟩)
  · intro h e he
    exact h e (mem_crossingSubset.mp he).1 (mem_crossingSubset.mp he).2

/-! ## 4. The cumulative criterion for a whole circuit with arbitrary edges -/

/-- **P9.107, cumulative rank-one criterion without a hypothesis on the
non-crossing edges.**  The cut rank of a `CPhase` circuit applied to a fully
supported product state is one exactly when every forward-crossing edge carries
a trivial cumulative phase.  Edges of `E` that do not cross the cut are
unrestricted, and it is enough that each layer is contained in `E`
(`hsub : ∀ p ∈ Ls, p.1 ⊆ E`). -/
theorem cutRank_applyCPhaseCircuit_eq_one_iff_general
    (E : Finset (Fin n × Fin n))
    (Ls : List (Finset (Fin n × Fin n) × ℝ)) (hsub : ∀ p ∈ Ls, p.1 ⊆ E)
    (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0) (S : Finset (Fin n))
    (hcross : ∀ e ∈ crossingEdgeSet E S, e.1 ∈ S ∧ e.2 ∉ S) :
    cutRank (applyCPhaseCircuit Ls (productAmplitude f)) S = 1 ↔
      ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∉ S → IsTrivialCPhaseAngle (totalPhase Ls e) := by
  rw [applyCPhaseCircuit_eq E Ls hsub]
  rw [show applyCPhaseLayerE E (totalPhase Ls) (productAmplitude f) =
      applyDiagonalLayer (phaseDiagonal E (totalPhase Ls)) (productAmplitude f) from by
    unfold applyCPhaseLayerE
    rw [cphaseLayerPhaseE_eq_phaseDiagonal]]
  rw [cutRank_phaseDiagonal_productAmplitude_eq E S (totalPhase Ls) f hf]
  exact phaseMatrix_rank_eq_one_iff_general E S (totalPhase Ls) hcross

/-! ## 5. Consistency checks with nontrivial non-crossing edges -/

/-- A `CPhase` circuit on `{(0, 1), (0, 0)}` with a nontrivial (`π`) angle on the
loop `(0, 0)` and the identity on the crossing edge `(0, 1)` keeps the cut rank
one: the loop does not cross the cut and its phase is absorbed by a row scaling. -/
example (f : Fin 2 → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0) :
    cutRank (applyCPhaseCircuit
      [({((0 : Fin 2), 1)}, 0), ({((0 : Fin 2), 0)}, Real.pi)]
      (productAmplitude f)) ({0} : Finset (Fin 2)) = 1 := by
  have hsub : ∀ p ∈ [({((0 : Fin 2), 1)}, 0), ({((0 : Fin 2), 0)}, Real.pi)],
      p.1 ⊆ ({((0 : Fin 2), 1), ((0 : Fin 2), 0)} : Finset (Fin 2 × Fin 2)) := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp
  have hcross : ∀ e ∈ crossingEdgeSet
      ({((0 : Fin 2), 1), ((0 : Fin 2), 0)} : Finset (Fin 2 × Fin 2))
      ({0} : Finset (Fin 2)), e.1 ∈ ({0} : Finset (Fin 2)) ∧
        e.2 ∉ ({0} : Finset (Fin 2)) := by
    intro e he
    simp only [crossingEdgeSet, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton] at he
    rcases he.1 with rfl | rfl
    · exact ⟨by decide, by decide⟩
    · rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
  rw [cutRank_applyCPhaseCircuit_eq_one_iff_general
    ({((0 : Fin 2), 1), ((0 : Fin 2), 0)} : Finset (Fin 2 × Fin 2))
    [({((0 : Fin 2), 1)}, 0), ({((0 : Fin 2), 0)}, Real.pi)] hsub f hf
    ({0} : Finset (Fin 2)) hcross]
  -- only the forward edge `(0, 1)` is constrained, and its cumulative phase is `0`
  intro e he hfwd
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · simpa [totalPhase] using isTrivialCPhaseAngle_zero
  · exact absurd hfwd.2 (by decide)

end

end QuantumComplexityTheory.Shallow2DBoundary
