/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.GenericPromiseAlgorithm
import QuantumComplexityTheory.Shallow2DBoundary.RankMinorCriterion
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P9.136, the decision at a generic parameter point (partial)

Source: `VALT-CLASS-P34.md` §4.1, theorem P34-5. (The inventory's source column of `P9.136` says
"P34-6"; the statement it quotes is theorem P34-5 of that file. The inventory is a reviewed
document and was not edited.) `P38-3` of `VALT-CLOSURE-P38.md` restates the same theorem with a
warning that this is a *promised* algorithm; `GenericPromiseAlgorithm.lean` carries the machinery.

**The theorem.** For every cut `S` crossed by an edge let `Z_S` be the set of parameters where the cut
matrix has rank at most one.

1. `Z_S` is a proper closed algebraic subset (the common zero set of the `2 × 2` minors) with empty
  interior, and the all-`H` point is outside it;
2. `Z = ⋃_S Z_S` is a finite union of such sets: closed, with empty interior, proper, and its
  complement is open and dense;
3. on `Θ ∖ Z`, for **all** cuts at once, `rank ≤ 1` holds exactly for the cuts that no `CZ` edge
  crosses, which are exactly the cuts that are unions of connected components of `Γ`; for `V_alt`
  (`W, H ≥ 2`) these are `∅` and the whole grid; the test reads `O(n)` edges.

**What is formalised** (model as in `RankOneMeasureZero.lean`: parameters `ℝ^m`, polynomial cut
matrices).

* `rankOneLocus`, `rankOneLocus_closed_proper` — item 1 for one cut, from the rank being at least two
  at one parameter point.
* `core_subset_zeroSet_of_prod` — the union is algebraic in explicit form: it lies in the zero set
  of a single nonzero polynomial (a product of minors, one nonvanishing minor per cut).
* `not_crosses_iff_reachable` — "no edge crosses `S`" is the same as "membership in `S` is constant
  along every walk of the gate graph", i.e. `S` is a union of connected components.
* `generic_point_decision` — items 1–3 together for `V_alt`.

**What is not formalised (why the item is partial).**

1. That the cut matrix of the brickwork circuit is a polynomial function of the single-qubit gates and
  equals the graph state at the all-`H` point: these are the hypotheses `SpecializesTo` and `hloc`.
2. The running-time model and the union-find implementation (only "one probe per edge" and the
  bound `2 · W · H` on the number of edges of `G_alt`).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.GenericPointDecision

open scoped Matrix BigOperators
open MvPolynomial
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.RankOneMeasureZero
open QuantumComplexityTheory.Shallow2DBoundary.GenericPromiseAlgorithm

noncomputable section

variable {m a b n : ℕ}

/-! ### 1. The exceptional set of one cut -/

/-- The exceptional set `Z_S` of a cut: the parameters where its cut matrix has rank at most one.
By the minor criterion this is the common zero set of all `2 × 2` minors. -/
def rankOneLocus (B : Finset (Fin n) → Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (S : Finset (Fin n)) : Set (Fin m → ℝ) := minorSet (B S)

lemma mem_rankOneLocus_iff (B : Finset (Fin n) → Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (S : Finset (Fin n)) (p : Fin m → ℝ) :
    p ∈ rankOneLocus B S ↔ (polyMat (B S) p).rank ≤ 1 :=
  mem_minorSet_iff _ p

/-- **Item 1 of the source**: if the cut matrix has rank at least two at the parameter point `p₀`,
then `Z_S` is a closed algebraic subset with empty interior that is proper and misses `p₀`. -/
lemma rankOneLocus_closed_proper (B : Finset (Fin n) → Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (S : Finset (Fin n)) {p₀ : Fin m → ℝ} (h : 2 ≤ (polyMat (B S) p₀).rank) :
    IsClosed (rankOneLocus B S) ∧ interior (rankOneLocus B S) = ∅ ∧
      rankOneLocus B S ≠ Set.univ ∧ p₀ ∉ rankOneLocus B S := by
  refine ⟨isClosed_minorSet _, minorSet_interior_empty _ ⟨p₀, h⟩, ?_, ?_⟩
  · intro huniv
    have hmem : p₀ ∈ minorSet (B S) := by
      have h1 : p₀ ∈ rankOneLocus B S := by
        rw [huniv]
        exact Set.mem_univ p₀
      exact h1
    have hle := (mem_minorSet_iff (B S) p₀).mp hmem
    omega
  · intro hmem
    have hle := (mem_minorSet_iff (B S) p₀).mp hmem
    omega

/-! ### 2. The union is cut out by one nonzero polynomial -/

/-- **The core is algebraic, explicitly**: if every cut in `t` is non-degenerate, the core lies in the
zero set of a single nonzero polynomial — the product of one nonvanishing `2 × 2` minor per cut. -/
lemma core_subset_zeroSet_of_prod {ι : Type*} (B : ι → Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (t : Finset ι) (h : NonDegenerateOn B t) :
    ∃ Q : MvPolynomial (Fin m) ℂ, Q ≠ 0 ∧ core B t ⊆ {p : Fin m → ℝ | evalAt p Q = 0} := by
  classical
  -- for every cut in t pick a minor that does not vanish at some parameter point
  have hex : ∀ S ∈ t, ∃ (p : Fin m → ℝ) (i k : Fin a) (j l : Fin b),
      evalAt p (minor (B S) i k j l) ≠ 0 := by
    intro S hS
    obtain ⟨p, hp⟩ := h S hS
    have hex' : ∃ i k j l, evalAt p (minor (B S) i k j l) ≠ 0 := by
      by_contra hcon
      have hall : ∀ i k j l, evalAt p (minor (B S) i k j l) = 0 := by
        push Not at hcon
        exact hcon
      have hle : (polyMat (B S) p).rank ≤ 1 := (rank_le_one_iff_minors_eval (B S) p).mpr hall
      omega
    obtain ⟨i, k, j, l, hne⟩ := hex'
    exact ⟨p, i, k, j, l, hne⟩
  choose! p i k j l hp using hex
  refine ⟨∏ x ∈ t.attach, minor (B x.1) (i x.1 x.2) (k x.1 x.2) (j x.1 x.2) (l x.1 x.2), ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro x hx hzero
    exact hp x.1 x.2 (by rw [hzero]; simp [evalAt])
  · intro q hq
    simp only [core, Set.mem_iUnion] at hq
    obtain ⟨S, hS, hmem⟩ := hq
    have hzero : evalAt q (minor (B S) (i S hS) (k S hS) (j S hS) (l S hS)) = 0 :=
      hmem (i S hS) (k S hS) (j S hS) (l S hS)
    show evalAt q (∏ x ∈ t.attach,
      minor (B x.1) (i x.1 x.2) (k x.1 x.2) (j x.1 x.2) (l x.1 x.2)) = 0
    rw [evalAt, map_prod]
    refine Finset.prod_eq_zero (i := (⟨S, hS⟩ : ↥t)) (Finset.mem_attach _ _) ?_
    exact hzero

/-! ### 3. Cuts that no edge crosses -/

/-- **"No edge of `G` crosses `S`" is the same as "membership in `S` is constant along every walk of
`G`"**, i.e. `S` is a union of connected components of `G`. -/
lemma not_crosses_iff_reachable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    ¬ GenericPromiseAlgorithm.Crosses (graphEdgeFinset G) S ↔
      ∀ u v : Fin n, G.Reachable u v → (u ∈ S ↔ v ∈ S) := by
  constructor
  · intro hnc u v hreach
    obtain ⟨p⟩ := hreach
    have hno : ∀ x, x ∈ S → ∀ y, y ∉ S → ¬ G.Adj x y := by
      intro x hx y hy hadj
      exact hnc ⟨x, hx, y, hy, (adj_iff_mem_graphEdgeFinset).mp hadj⟩
    exact walk_mem_iff_of_no_crossing hno p
  · intro h hcross
    obtain ⟨u, hu, v, hv, hedge⟩ := hcross
    have hadj : G.Adj u v := (adj_iff_mem_graphEdgeFinset).mpr hedge
    have hconst := h u v ⟨SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.nil : G.Walk v v)⟩
    exact hv (hconst.mp hu)

/-! ### 4. The theorem -/

/-- **P34-5 (inventory `P9.136`), promised form, for `V_alt`.** If a polynomial cut-matrix family
reproduces the cut ranks of the all-`H` graph state at the parameter point `p₀` and has cut rank at
most one on every trivial cut for every parameter, then:

* item 1: for every non-trivial cut `S` (these are exactly the edge-crossing cuts), `Z_S` is closed,
  has empty interior, is proper and misses `p₀`;
* item 2: the union `Z` is closed, has empty interior, is proper, has an open dense complement and
  lies in the zero set of one nonzero polynomial;
* item 3: outside `Z`, for all cuts at once, `rank ≤ 1` holds exactly for the cuts that no edge
  crosses — equivalently, the cuts that are unions of connected components of `G_alt`;
* the test reads at most `2 · W · H` edges. -/
theorem generic_point_decision (W H : ℕ) (hW : 2 ≤ W) (hH : 2 ≤ H)
    (B : Finset (Fin (W * H)) → Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (p₀ : Fin m → ℝ) (hspec : SpecializesTo B p₀ (graphState (gAltEdgeFinset W H)))
    (hloc : ∀ S ∉ nontrivialCuts (n := W * H), ∀ p : Fin m → ℝ, (polyMat (B S) p).rank ≤ 1) :
    (∀ S ∈ nontrivialCuts (n := W * H),
        IsClosed (rankOneLocus B S) ∧ interior (rankOneLocus B S) = ∅ ∧
          rankOneLocus B S ≠ Set.univ ∧ p₀ ∉ rankOneLocus B S) ∧
    (IsClosed (core B nontrivialCuts) ∧ interior (core B nontrivialCuts) = ∅ ∧
        core B nontrivialCuts ≠ Set.univ ∧ IsOpen (core B nontrivialCuts)ᶜ ∧
        Dense (core B nontrivialCuts)ᶜ ∧
        (∃ Q : MvPolynomial (Fin m) ℂ, Q ≠ 0 ∧
          core B nontrivialCuts ⊆ {p : Fin m → ℝ | evalAt p Q = 0})) ∧
    (∀ p ∉ core B nontrivialCuts, ∀ S : Finset (Fin (W * H)),
        (polyMat (B S) p).rank ≤ 1 ↔ ¬ GenericPromiseAlgorithm.Crosses (gAltEdgeFinset W H) S) ∧
    (∀ S : Finset (Fin (W * H)), ¬ GenericPromiseAlgorithm.Crosses (gAltEdgeFinset W H) S ↔
        ∀ u v : Fin (W * H), (gAltGraphFin W H).Reachable u v → (u ∈ S ↔ v ∈ S)) ∧
    (gAltEdgeFinset W H).card ≤ 2 * (W * H) := by
  have hnd := nonDegenerateOn_of_specializes W H hW hH B p₀ hspec
  have hrank : ∀ S ∈ nontrivialCuts (n := W * H), 2 ≤ (polyMat (B S) p₀).rank := by
    intro S hS
    obtain ⟨hS1, hS2⟩ := (mem_nontrivialCuts_iff S).mp hS
    rw [hspec S]
    exact two_le_cutRank_gAltGraph W H hW hH S hS1 hS2
  have hp₀ : p₀ ∉ core B nontrivialCuts := by
    intro hmem
    simp only [core, Set.mem_iUnion] at hmem
    obtain ⟨S, hS, hmemS⟩ := hmem
    have hle := (mem_minorSet_iff (B S) p₀).mp hmemS
    have hge := hrank S hS
    omega
  obtain ⟨hc, hint, ho, hd⟩ := core_closed_nowhere_dense B nontrivialCuts hnd
  refine ⟨fun S hS => rankOneLocus_closed_proper B S (hrank S hS),
    ⟨hc, hint, fun huniv => hp₀ (by rw [huniv]; exact Set.mem_univ p₀), ho, hd,
      core_subset_zeroSet_of_prod B nontrivialCuts hnd⟩, ⟨?_, ?_, card_gAltEdgeFinset_le W H⟩⟩
  · intro p hp S
    rw [generic_decision B nontrivialCuts hnd hloc hp S, mem_nontrivialCuts_iff S,
      crosses_gAltEdgeFinset_iff W H hW hH S]
  · intro S
    exact not_crosses_iff_reachable (gAltGraphFin W H) S

end

end QuantumComplexityTheory.Shallow2DBoundary.GenericPointDecision
