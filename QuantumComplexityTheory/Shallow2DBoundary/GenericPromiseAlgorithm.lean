/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.RankOneMeasureZero
import QuantumComplexityTheory.Shallow2DBoundary.ValtGraphStateRank
import QuantumComplexityTheory.Shallow2DBoundary.RankUpperBound
import QuantumComplexityTheory.Shallow2DBoundary.CutRankDegenerate
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P38-3, the promised generic-parameter algorithm (partial)

Source: `VALT-CLOSURE-P38.md` §2.3, theorem P38-3 ("核外 poly", a *promised* algorithm).

The source argues, for the three-layer circuit with arbitrary single-qubit gates and a finite set of
cuts `S`:

1. for every cut that some `CZ` edge crosses, the set `D_S` of parameters where the cut matrix has
  rank `≤ 1` is a *proper* closed algebraic subset (proper because at the all-`H` point the state is a
  graph state whose cut rank is `2 ^ rk ≥ 2`);
2. `Z = ⋃_S D_S` is a finite union of such sets, so it is closed with empty interior, its complement
  is dense and open, and `Z` has Lebesgue measure zero;
3. on `Θ ∖ Z`, `rank ≤ 1` holds exactly for the cuts that no `CZ` edge crosses, and that is an
  edge-by-edge check;
4. for `V_alt` (`W, H ≥ 2`) the accepted cuts are exactly `∅` and the whole grid.

**What is formalised.** The parameter space is `Fin m → ℝ` and a cut matrix family is a matrix with
polynomial entries, as in `RankOneMeasureZero.lean` (`polyMat`, `minorSet`).

* `isClosed_minorSet`: `D_S` is closed (a finite intersection of zero sets of continuous functions).
* `nonempty_diff_biUnion`: a nonempty open set is never covered by finitely many closed sets with
  empty interior (induction on the finite family; no Baire category needed).
* `core_closed_nowhere_dense`: the core `core B t = ⋃_{S ∈ t} D_S` is closed, has empty interior and
  has an open dense complement, for every finite family `t` of *non-degenerate* cuts
  (`NonDegenerateOn`: some parameter point has cut rank at least two).
* `generic_decision`: outside the core, `rank ≤ 1` holds exactly for the cuts outside `t`, provided
  every cut outside `t` has rank `≤ 1` at every parameter (the locality hypothesis).
* `Crosses`, `crosses_iff_filter`: the edge-by-edge crossing test and its correctness as a decision
  procedure (it reads each edge of the gate graph once).
* `edge_shape`, `card_gAltEdgeFinset_le`: an edge of `G_alt` is determined by its lower-left endpoint
  and by being horizontal or vertical, so `G_alt` has at most `2 · W · H` edges; the crossing test
  therefore reads `O(n)` edges.
* `crosses_gAltEdgeFinset_iff`: for `G_alt` with `W, H ≥ 2` the cuts crossed by an edge are exactly
  the non-trivial cuts (the graph is connected, `T9.31`).
* `two_le_cutRank_gAltGraph`: at the all-`H` point (the `V_alt` graph state) every non-trivial cut has
  cut rank at least two — the source's properness argument.
* `nonDegenerateOn_of_specializes`, `valt_generic_promise`, `generic_promise_summary`: if a polynomial
  family reproduces the cut ranks of that graph state at one parameter point, the family is
  non-degenerate on the non-trivial cuts and the promised decision is correct outside the core.

**Not formalised (this is why the item is partial, not complete).**

1. That the cut matrix of the brickwork circuit is a polynomial function of the single-qubit gate
  entries and equals the graph state at the all-`H` point, i.e. that a concrete circuit family
  satisfies `SpecializesTo` and the locality hypothesis. Both are hypotheses of the theorems here.
  (In the repository's explicit-gate circuit model the locality fact alone is
  `RankUpperBound.cutRank_eq_one_of_no_crossing`; the polynomial dependence is not modelled.)
2. Lebesgue measure zero of the core. Only "closed, empty interior, dense open complement" is proved.
3. The running-time model and the union-find implementation. What is proved is that the crossing test
  reads each edge once and that `G_alt` has at most `2 · W · H` edges.
4. The source's remark that the promise itself is not known to be checkable in polynomial time is a
  comment, not a statement; it is not formalised.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.GenericPromiseAlgorithm

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.RankOneMeasureZero

noncomputable section

/-! ### 1. Closed algebraic sets -/

/-- A polynomial function of the real parameters is continuous. -/
lemma continuous_evalAt {m : ℕ} (f : MvPolynomial (Fin m) ℂ) :
    Continuous (fun p : Fin m → ℝ => evalAt p f) := by
  unfold evalAt
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [MvPolynomial.eval_add]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact hp.mul (by fun_prop)

/-- A finite intersection of closed sets is closed. -/
lemma isClosed_biInter {X : Type*} [TopologicalSpace X] {ι : Type*} (t : Finset ι) (C : ι → Set X)
    (hC : ∀ i ∈ t, IsClosed (C i)) : IsClosed (⋂ i ∈ t, C i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hEq : (⋂ i ∈ insert a t, C i) = (C a ∩ ⋂ i ∈ t, C i) := by
      ext x
      simp
    rw [hEq]
    exact IsClosed.inter (hC a (Finset.mem_insert_self a t))
      (ih (fun i hi => hC i (Finset.mem_insert_of_mem hi)))

/-- A finite union of closed sets is closed. -/
lemma isClosed_biUnion {X : Type*} [TopologicalSpace X] {ι : Type*} (t : Finset ι) (C : ι → Set X)
    (hC : ∀ i ∈ t, IsClosed (C i)) : IsClosed (⋃ i ∈ t, C i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hEq : (⋃ i ∈ insert a t, C i) = (C a ∪ ⋃ i ∈ t, C i) := by
      ext x
      simp
    rw [hEq]
    exact IsClosed.union (hC a (Finset.mem_insert_self a t))
      (ih (fun i hi => hC i (Finset.mem_insert_of_mem hi)))

/-- An intersection of closed sets indexed by a finite type is closed. -/
lemma isClosed_iInter_of_fintype {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
    (C : ι → Set X) (hC : ∀ i, IsClosed (C i)) : IsClosed (⋂ i, C i) := by
  have h : (⋂ i, C i) = ⋂ i ∈ (Finset.univ : Finset ι), C i := by
    ext x
    simp
  rw [h]
  exact isClosed_biInter _ _ (fun i _ => hC i)

/-- **The rank-at-most-one locus of a polynomial matrix family is closed.** -/
lemma isClosed_minorSet {m a b : ℕ} (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)) :
    IsClosed (minorSet M) := by
  classical
  have h : minorSet M = ⋂ q : Fin a × Fin a × Fin b × Fin b,
      {p : Fin m → ℝ | evalAt p (minor M q.1 q.2.1 q.2.2.1 q.2.2.2) = 0} := by
    ext p
    simp only [Set.mem_iInter]
    constructor
    · intro hmem q
      exact hmem q.1 q.2.1 q.2.2.1 q.2.2.2
    · intro hmem i k j l
      exact hmem (i, k, j, l)
  rw [h]
  exact isClosed_iInter_of_fintype _ (fun q =>
    IsClosed.preimage (continuous_evalAt _) isClosed_singleton)

/-- Membership in the minor set is `rank ≤ 1` of the evaluated matrix. -/
lemma mem_minorSet_iff {m a b : ℕ} (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (p : Fin m → ℝ) : p ∈ minorSet M ↔ (polyMat M p).rank ≤ 1 :=
  (rank_le_one_iff_minors_eval M p).symm

/-! ### 2. Finitely many closed sets with empty interior -/

/-- **A nonempty open set is never covered by finitely many closed sets with empty interior.** -/
theorem nonempty_diff_biUnion {X : Type*} [TopologicalSpace X] {ι : Type*} (t : Finset ι)
    (C : ι → Set X) (hC : ∀ i ∈ t, IsClosed (C i) ∧ interior (C i) = ∅) :
    ∀ {U : Set X}, IsOpen U → U.Nonempty → (U \ ⋃ i ∈ t, C i).Nonempty := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro U hU hne
    simpa using hne
  | @insert a t ha ih =>
    intro U hU hne
    have haC := hC a (Finset.mem_insert_self a t)
    -- an open nonempty set minus a closed set with empty interior is open and nonempty again
    have hopen : IsOpen (U \ C a) := by
      rw [Set.sdiff_eq]
      exact hU.inter haC.1.isOpen_compl
    have hne' : (U \ C a).Nonempty := by
      by_contra hcon
      have hsub : U ⊆ C a := by
        intro x hx
        by_contra hxc
        exact hcon ⟨x, hx, hxc⟩
      have hint : U ⊆ interior (C a) := interior_maximal hsub hU
      rw [haC.2] at hint
      exact hne.ne_empty (Set.subset_empty_iff.mp hint)
    obtain ⟨x, hx⟩ := ih (fun i hi => hC i (Finset.mem_insert_of_mem hi)) hopen hne'
    refine ⟨x, hx.1.1, ?_⟩
    have hEq : (⋃ i ∈ insert a t, C i) = (C a ∪ ⋃ i ∈ t, C i) := by
      ext y
      simp
    rw [hEq]
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
    intro h
    rcases h with h | ⟨i, hi, hxi⟩
    · exact hx.1.2 h
    · exact hx.2 (Set.mem_biUnion hi hxi)

/-! ### 3. The hard core of a cut family and the promised decision -/

variable {m a b : ℕ} {ι : Type*}

/-- **The hard core**: the union, over the cuts in `t`, of the parameters where the cut matrix of
that cut has rank at most one. -/
def core (B : ι → Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)) (t : Finset ι) :
    Set (Fin m → ℝ) := ⋃ S ∈ t, minorSet (B S)

/-- Every cut in `t` is non-degenerate: at some parameter point its cut matrix has rank at least
two. -/
def NonDegenerateOn (B : ι → Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)) (t : Finset ι) : Prop :=
  ∀ S ∈ t, ∃ p : Fin m → ℝ, 2 ≤ (polyMat (B S) p).rank

/-- **The core is closed, has empty interior, and its complement is open and dense.** -/
theorem core_closed_nowhere_dense (B : ι → Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (t : Finset ι) (h : NonDegenerateOn B t) :
    IsClosed (core B t) ∧ interior (core B t) = ∅ ∧ IsOpen (core B t)ᶜ ∧ Dense (core B t)ᶜ := by
  have hclosed : IsClosed (core B t) :=
    isClosed_biUnion t _ (fun S _ => isClosed_minorSet (B S))
  have hint : interior (core B t) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
    obtain ⟨x, hx⟩ := nonempty_diff_biUnion t _ (fun S hS =>
      ⟨isClosed_minorSet (B S), minorSet_interior_empty _ (h S hS)⟩)
      Metric.isOpen_ball (Metric.nonempty_ball.2 hε)
    exact hx.2 (interior_subset (hball hx.1))
  exact ⟨hclosed, hint, hclosed.isOpen_compl, interior_eq_empty_iff_dense_compl.mp hint⟩

/-- **The promised decision.** Outside the core, the cut matrix has rank at most one exactly for the
cuts outside `t`, provided the cuts outside `t` have rank at most one at every parameter point. -/
theorem generic_decision (B : ι → Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)) (t : Finset ι)
    (h : NonDegenerateOn B t)
    (hloc : ∀ S ∉ t, ∀ p : Fin m → ℝ, (polyMat (B S) p).rank ≤ 1)
    {p : Fin m → ℝ} (hp : p ∉ core B t) (S : ι) :
    (polyMat (B S) p).rank ≤ 1 ↔ S ∉ t := by
  constructor
  · intro hr hS
    refine hp (Set.mem_biUnion hS ((mem_minorSet_iff (B S) p).mpr hr))
  · intro hS
    exact hloc S hS p

/-! ### 4. The crossing test of a two-qubit-gate graph -/

/-- Some edge of `E` has one endpoint in `S` and the other one outside. -/
def Crosses {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : Prop :=
  ∃ u, u ∈ S ∧ ∃ v, v ∉ S ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)

/-- **The crossing test as a decision procedure**: keep the edges with one endpoint inside and one
endpoint outside; the cut is crossed iff something is left. It reads each edge of `E` once. -/
lemma crosses_iff_filter {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Crosses E S ↔
      (E.filter (fun e => decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)))).Nonempty := by
  constructor
  · rintro ⟨u, hu, v, hv, h | h⟩
    · exact ⟨(u, v), by simp [h, hu, hv]⟩
    · exact ⟨(v, u), by simp [h, hu, hv]⟩
  · rintro ⟨e, he⟩
    simp only [Finset.mem_filter, decide_eq_true_eq] at he
    rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨e.1, h1, e.2, h2, Or.inl he.1⟩
    · exact ⟨e.2, h2, e.1, h1, Or.inr he.1⟩

/-! ### 5. The all-`H` instance and the `V_alt` cut family -/

/-- **The all-`H` witness**: for the `V_alt` graph state every non-trivial cut has cut rank at least
two, so its rank-one locus is a proper subset of the parameter space. -/
theorem two_le_cutRank_gAltGraph (W H : ℕ) (hW : 2 ≤ W) (hH : 2 ≤ H)
    (S : Finset (Fin (W * H))) (hS : S ≠ ∅) (hS' : S ≠ Finset.univ) :
    2 ≤ cutRank (graphState (gAltEdgeFinset W H)) S := by
  have h1 := cutRank_gAltGraph_eq_one_iff W H hW hH S
  have hpos := one_le_cutRank_of_ne_zero (graphState_ne_zero_fun (gAltEdgeFinset W H)) S
  by_contra hc
  have h_eq1 : cutRank (graphState (gAltEdgeFinset W H)) S = 1 := by omega
  exact (h1.mp h_eq1).elim hS hS'

/-- **For `G_alt` (`W, H ≥ 2`) the cuts crossed by an edge are exactly the non-trivial cuts.** -/
theorem crosses_gAltEdgeFinset_iff (W H : ℕ) (hW : 2 ≤ W) (hH : 2 ≤ H)
    (S : Finset (Fin (W * H))) :
    Crosses (gAltEdgeFinset W H) S ↔ S ≠ ∅ ∧ S ≠ Finset.univ := by
  constructor
  · rintro ⟨u, hu, v, hv, -⟩
    exact ⟨Finset.Nonempty.ne_empty ⟨u, hu⟩, fun h => hv (by rw [h]; exact Finset.mem_univ v)⟩
  · rintro ⟨hne, hnu⟩
    obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
      by_contra hcon
      push Not at hcon
      exact hnu (Finset.ext (fun w => ⟨fun _ => Finset.mem_univ w, fun _ => hcon w⟩))
    obtain ⟨u, hu, v', hv', hadj⟩ :=
      exists_crossing_edge_of_connected (gAltGraphFin_connected W H hW hH)
        (Finset.nonempty_iff_ne_empty.mpr hne) ⟨v, hv⟩
    refine ⟨u, hu, v', hv', ?_⟩
    have hmem := (adj_iff_mem_graphEdgeFinset (G := gAltGraphFin W H)).mp hadj
    exact hmem

/-- The non-trivial cuts of a set of `n` vertices. -/
def nontrivialCuts {n : ℕ} : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => S ≠ ∅ ∧ S ≠ Finset.univ)

lemma mem_nontrivialCuts_iff {n : ℕ} (S : Finset (Fin n)) :
    S ∈ nontrivialCuts ↔ S ≠ ∅ ∧ S ≠ Finset.univ := by
  simp [nontrivialCuts]

/-- The family `B` reproduces the cut ranks of the state `ψ` at the parameter point `p₀`. -/
def SpecializesTo {n : ℕ} (B : Finset (Fin n) → Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (p₀ : Fin m → ℝ) (ψ : State n) : Prop :=
  ∀ S : Finset (Fin n), (polyMat (B S) p₀).rank = cutRank ψ S

/-- If the family reproduces the all-`H` graph state of `V_alt` at one parameter point, it is
non-degenerate on the non-trivial cuts. -/
theorem nonDegenerateOn_of_specializes (W H : ℕ) (hW : 2 ≤ W) (hH : 2 ≤ H)
    (B : Finset (Fin (W * H)) → Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (p₀ : Fin m → ℝ) (hspec : SpecializesTo B p₀ (graphState (gAltEdgeFinset W H))) :
    NonDegenerateOn B (nontrivialCuts (n := W * H)) := by
  intro S hS
  obtain ⟨hS1, hS2⟩ := (mem_nontrivialCuts_iff S).mp hS
  exact ⟨p₀, by rw [hspec S]; exact two_le_cutRank_gAltGraph W H hW hH S hS1 hS2⟩

/-- **P38-3 for `V_alt`, promised form.** If a polynomial cut-matrix family of `V_alt` reproduces
the cut ranks of the all-`H` graph state at one parameter point and has cut rank at most one on
every trivial cut for every parameter, then its hard core is closed with open dense complement, and
outside the core `rank ≤ 1` holds exactly at the two trivial cuts. -/
theorem valt_generic_promise (W H : ℕ) (hW : 2 ≤ W) (hH : 2 ≤ H)
    (B : Finset (Fin (W * H)) → Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (p₀ : Fin m → ℝ) (hspec : SpecializesTo B p₀ (graphState (gAltEdgeFinset W H)))
    (hloc : ∀ S ∉ nontrivialCuts (n := W * H), ∀ p : Fin m → ℝ, (polyMat (B S) p).rank ≤ 1) :
    IsClosed (core B nontrivialCuts) ∧ IsOpen (core B nontrivialCuts)ᶜ ∧
      Dense (core B nontrivialCuts)ᶜ ∧
      ∀ p ∉ core B nontrivialCuts, ∀ S : Finset (Fin (W * H)),
        (polyMat (B S) p).rank ≤ 1 ↔ (S = ∅ ∨ S = Finset.univ) := by
  have hnd := nonDegenerateOn_of_specializes W H hW hH B p₀ hspec
  obtain ⟨hc, -, ho, hd⟩ := core_closed_nowhere_dense B nontrivialCuts hnd
  refine ⟨hc, ho, hd, fun p hp S => ?_⟩
  rw [generic_decision B nontrivialCuts hnd hloc hp S, mem_nontrivialCuts_iff S]
  tauto

/-! ### 6. The number of `G_alt` edges -/

/-- The register index of the cell `(w, h)` is `h + H * w` (column-major). -/
lemma gridEquiv_val (W H : ℕ) (w : Fin W) (h : Fin H) :
    (gridEquiv W H (w, h)).val = h.val + H * w.val := rfl

/-- **Shape of a `G_alt` edge.** If the cells `u` and `v` are adjacent and `u` has the smaller
register index, then `v` is the right neighbour of `u` or the upper neighbour of `u`. -/
lemma edge_shape {W H : ℕ} (hH : 0 < H) {u v : GridV W H}
    (hlt : (gridEquiv W H u).val < (gridEquiv W H v).val)
    (hadj : (gAltGraph W H).Adj u v) :
    (v.1.val = u.1.val + 1 ∧ v.2 = u.2) ∨ (v.1 = u.1 ∧ v.2.val = u.2.val + 1) := by
  have ha : (gridEquiv W H u).val = u.2.val + H * u.1.val := gridEquiv_val W H u.1 u.2
  have hb : (gridEquiv W H v).val = v.2.val + H * v.1.val := gridEquiv_val W H v.1 v.2
  have hadj' : (SimpleGraph.fromRel (gAltAdj W H)).Adj u v := hadj
  rw [SimpleGraph.fromRel_adj] at hadj'
  obtain ⟨-, hadj | hadj⟩ := hadj'
  · rcases hadj with ⟨hrow, hhalf, hne⟩ | ⟨hcol, hup, -⟩ | ⟨hrow, hhalf, hne⟩
    · left
      rw [← hrow] at hb
      have hlt' : u.1.val < v.1.val := (Nat.mul_lt_mul_left hH).mp (by omega)
      have hne' : u.1.val ≠ v.1.val := fun h => hne (Fin.ext h)
      exact ⟨by omega, hrow.symm⟩
    · exact Or.inr ⟨hcol.symm, hup⟩
    · left
      rw [← hrow] at hb
      have hlt' : u.1.val < v.1.val := (Nat.mul_lt_mul_left hH).mp (by omega)
      have hne' : u.1.val ≠ v.1.val := fun h => hne (Fin.ext h)
      exact ⟨by omega, hrow.symm⟩
  · rcases hadj with ⟨hrow, hhalf, hne⟩ | ⟨hcol, hdown, -⟩ | ⟨hrow, hhalf, hne⟩
    · left
      rw [← hrow] at ha
      have hlt' : u.1.val < v.1.val := (Nat.mul_lt_mul_left hH).mp (by omega)
      have hne' : v.1.val ≠ u.1.val := fun h => hne (Fin.ext h)
      exact ⟨by omega, hrow⟩
    · exfalso
      rw [hcol] at hb
      omega
    · left
      rw [← hrow] at ha
      have hlt' : u.1.val < v.1.val := (Nat.mul_lt_mul_left hH).mp (by omega)
      have hne' : v.1.val ≠ u.1.val := fun h => hne (Fin.ext h)
      exact ⟨by omega, hrow⟩

/-- An edge is encoded by the cell of its lower index and by whether its two cells are in the same
column (i.e. whether it is vertical). -/
def edgeCode (W H : ℕ) (e : Fin (W * H) × Fin (W * H)) : GridV W H × Bool :=
  ((gridEquiv W H).symm e.1,
    decide (((gridEquiv W H).symm e.1).1 = ((gridEquiv W H).symm e.2).1))

/-- **`G_alt` has at most `2 · W · H` edges**: an edge is determined by the cell of its lower
register index and by whether it is horizontal or vertical. -/
theorem card_gAltEdgeFinset_le (W H : ℕ) : (gAltEdgeFinset W H).card ≤ 2 * (W * H) := by
  classical
  rcases Nat.eq_zero_or_pos (W * H) with h0 | hpos
  · have hE : gAltEdgeFinset W H = ∅ := by
      ext e
      constructor
      · intro he
        obtain ⟨hlt, -⟩ := mem_gAltEdgeFinset.mp he
        have hlt' := e.1.isLt
        omega
      · intro h
        exact absurd h (Finset.notMem_empty e)
    rw [hE, Finset.card_empty]
    omega
  have hH : 0 < H := Nat.pos_of_ne_zero fun h => hpos.ne' (by rw [h, Nat.mul_zero])
  have hinj : Set.InjOn (edgeCode W H) (↑(gAltEdgeFinset W H)) := by
    intro e he e' he' hfe
    simp only [edgeCode, Prod.mk.injEq, decide_eq_decide] at hfe
    obtain ⟨h1, h2⟩ := hfe
    obtain ⟨hlt, hadj⟩ := mem_gAltEdgeFinset.mp he
    obtain ⟨hlt', hadj'⟩ := mem_gAltEdgeFinset.mp he'
    have heq1 : e.1 = e'.1 := by
      have h3 := congrArg (gridEquiv W H) h1
      simpa only [Equiv.apply_symm_apply] using h3
    rw [← h1] at h2
    have hltIdx : (gridEquiv W H ((gridEquiv W H).symm e.1)).val <
        (gridEquiv W H ((gridEquiv W H).symm e.2)).val := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hlt
    have hltIdx' : (gridEquiv W H ((gridEquiv W H).symm e'.1)).val <
        (gridEquiv W H ((gridEquiv W H).symm e'.2)).val := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hlt'
    have hshape := edge_shape hH hltIdx hadj
    have hshape' := edge_shape hH hltIdx' hadj'
    rw [← h1] at hshape'
    have hb : ∀ c : Fin (W * H),
        ((gridEquiv W H).symm c).2.val + H * ((gridEquiv W H).symm c).1.val = c.val := by
      intro c
      have hcol : ((gridEquiv W H).symm c).1.val = c.val / H := rfl
      have hrow : ((gridEquiv W H).symm c).2.val = c.val % H := rfl
      rw [hcol, hrow]
      exact Nat.mod_add_div c.val H
    have hb1 := hb e.2
    have hb2 := hb e'.2
    rcases hshape with ⟨hw, hr⟩ | ⟨hc, hu⟩
    · have hP : ¬ ((gridEquiv W H).symm e.1).1 = ((gridEquiv W H).symm e.2).1 := by
        intro h
        rw [h] at hw
        omega
      rcases hshape' with ⟨hw', hr'⟩ | ⟨hc', hu'⟩
      · have hval : e.2.val = e'.2.val := by
          rw [hr'] at hb2
          rw [hw'.trans hw.symm] at hb2
          rw [hr] at hb1
          omega
        exact Prod.ext heq1 (Fin.ext hval)
      · exact absurd (h2.mpr hc'.symm) hP
    · rcases hshape' with ⟨hw', hr'⟩ | ⟨hc', hu'⟩
      · have hP' : ¬ ((gridEquiv W H).symm e.1).1 = ((gridEquiv W H).symm e'.2).1 := by
          intro h
          rw [h] at hw'
          omega
        exact absurd (h2.mp hc.symm) hP'
      · have hval : e.2.val = e'.2.val := by
          rw [hc] at hb1
          rw [hc'] at hb2
          rw [hu] at hb1
          rw [hu'] at hb2
          omega
        exact Prod.ext heq1 (Fin.ext hval)
  have hcard := Finset.card_le_card_of_injOn (edgeCode W H)
    (fun e _ => Finset.mem_univ (edgeCode W H e)) hinj
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, GridV] at hcard
  omega

/-- **P38-3, summary.** A finite family of non-degenerate polynomial cut matrices has a closed hard
core with empty interior and open dense complement, and outside it the rank-one decision is the
combinatorial test "`S ∉ t`". -/
theorem generic_promise_summary {ι : Type*}
    (B : ι → Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)) (t : Finset ι)
    (h : NonDegenerateOn B t)
    (hloc : ∀ S ∉ t, ∀ p : Fin m → ℝ, (polyMat (B S) p).rank ≤ 1) :
    (IsClosed (core B t) ∧ interior (core B t) = ∅ ∧ IsOpen (core B t)ᶜ ∧ Dense (core B t)ᶜ) ∧
      ∀ p ∉ core B t, ∀ S : ι, (polyMat (B S) p).rank ≤ 1 ↔ S ∉ t :=
  ⟨core_closed_nowhere_dense B t h, fun p hp => generic_decision B t h hloc hp⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.GenericPromiseAlgorithm
