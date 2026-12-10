/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import QuantumComplexityTheory.Shallow2DBoundary.BondByCrossing
import QuantumComplexityTheory.Shallow2DBoundary.CutRankBasic
import QuantumComplexityTheory.Shallow2DBoundary.EvenBond
import QuantumComplexityTheory.Shallow2DBoundary.OrderDPCorrectness

set_option autoImplicit false

/-!

# shallow-2d formalization: the cutwidth characterisation (`P9.56`)

This file formalizes Proposition `P9.56` of
the research draft (§9.28.2,
source document P22-2):

> `min_π max_k w_k = cw(G_alt)` (the definition of the cutwidth), and for every
> `π` the bond of **every** member of the class is `≤ 2 ^ cw`; for a fixed `π`
> only `χ ≤ 2 ^ {w(π)}` is guaranteed.

The statement has three parts, and each is handled separately here.

* **Definition.** `crossingCount G S` is the number of edges of the finite
  undirected graph `G` with exactly one endpoint in `S`; it is the `w_k` of
  `P9.55`.  `cutWidth G = dp (crossingCount G) univ` is the subset DP of
  `P9.57` applied to this weight, i.e. `min_π max_k w_k`.
* **The minimum is attained, and it is what `dp` computes**
  (`cutWidth_eq_min_orders`, `exists_order_orderMax_eq_cutWidth`,
  `cutWidth_le_orderMax`).  These are direct readings of
  `isLeast_orderMax`, `exists_order_orderMax_eq_dp` and `dp_le_orderMax` from
  `OrderDPCorrectness.lean`: no separate "minimum over all orders" object is
  introduced, the DP value is characterised by its two inequalities instead.
* **The bond bound.**  `cutRank_le_two_pow_orderMax` is the per-order statement
  `χ ≤ 2 ^ {w(π)}`: for a `CPhase`-free circuit `C` whose `CZ` gates are edges of
  `G` (and are listed without repetition), the bond at every cut of `l` is at
  most `2 ^ orderMax (crossingCount G) l` times the input bond.  Feeding the
  optimal order (`cutRank_le_two_pow_cutWidth`) gives the `2 ^ cw` bound of the
  second sentence, and for a product input (`allZeroState`) the bound is
  `χ ≤ 2 ^ cw` with no input factor
  (`cutRank_applyCircuit_allZero_le_two_pow_cutWidth`).  The concrete
  depth-three `H, CZ, H` class is `cutRank_brickworkHVH_le_two_pow_cutWidth`.

The counting bridge `crossingCZ_le_crossingCount` is where the circuit meets the
graph: `crossingCZ C S` counts `CZ` **occurrences** of `C` (the count `w_k` of
`P9.55` in `BondByCrossing.lean`), and `circuitCZEdges C` lists the edge of each
of those occurrences, so a repetition-free list of edges of `G` crosses a cut no
more often than `G` itself.

## Boundary

This module writes down the characterisation only.  The bond bound is **quoted**
from `P9.55` (`cutRank_applyCircuit_le_two_pow_crossing` in
`BondByCrossing.lean`) and is not reproved.  No complexity claim (`P9.57`'s
`O(2^n n^2 / 64)`) is made, no algorithm is implemented, and the exact shape
table `P9.58` and the square window `P9.59` are out of scope.  Nothing here
asserts that the cutwidth bound is attained, and nothing treats `CPhase` gates:
those are outside the `CZ`-only count, exactly as in `P9.55`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

variable {n : ℕ}

/-! ## 1. The crossing count and the cutwidth -/

/-- **The crossing count of a cut**: the number of edges of `G` with one endpoint
in `S` and the other outside `S`.  This is the quantity `w_k` of `P9.55`, counted
here on the edge set of the graph rather than on the gates of a circuit. -/
def crossingCount (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : ℕ :=
  (G.filter (fun e => crossesDecide S e)).card

/-- **The cutwidth of `G`**: the subset DP of `P9.57` applied to the crossing
count, i.e. `min_π max_k w_k` in the notation of `P9.56`. -/
def cutWidth (G : Finset (Fin n × Fin n)) : ℕ :=
  dp (crossingCount G) Finset.univ

/-- **`S` is a cut of the order `l`**: the first `k` entries of `l` form exactly
`S`.  These are the cuts at which an MPS in the site order `l` carries a bond. -/
def IsOrderCut (l : List (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∃ k : ℕ, k ≤ l.length ∧ (l.take k).toFinset = S

/-- The empty cut crosses no edge. -/
@[simp] lemma crossingCount_empty (G : Finset (Fin n × Fin n)) :
    crossingCount G ∅ = 0 := by
  simp [crossingCount, crossesDecide]

/-- **The crossing count vanishes exactly on the no-crossing cuts** of
`CutRankBasic.lean`. -/
theorem crossingCount_eq_zero_iff (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    crossingCount G S = 0 ↔ NoCrossing G S := by
  classical
  unfold crossingCount NoCrossing
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h e he
    have hno : ¬ CrossesEdge S e := h (x := e) he
    have hdisj := (crosses_iff S e).not.mp hno
    tauto
  · intro h e he
    have hiff : e.1 ∈ S ↔ e.2 ∈ S := h e he
    have hno : ¬ CrossesEdge S e := by
      rw [crosses_iff]
      tauto
    exact hno

/-! ## 2. The cutwidth is the minimum of the order maxima (`P9.56`, first sentence)

The first sentence of `P9.56` is the definition of the cutwidth.  Following
`OrderDPCorrectness.lean`, it is expressed as the least value of `orderMax` over
all linear orders of the vertex set, rather than through a "minimum over all
orders" object. -/

/-- **`P9.56`, first sentence**: `cutWidth G` is the least value of
`orderMax (crossingCount G) ·` over the linear orders of `Finset.univ`. -/
theorem cutWidth_eq_min_orders (G : Finset (Fin n × Fin n)) :
    IsLeast {m : ℕ | ∃ l : List (Fin n), IsOrder l Finset.univ ∧
        orderMax (crossingCount G) l = m} (cutWidth G) :=
  isLeast_orderMax (crossingCount G) (crossingCount_empty G)

/-- Some order of the vertex set attains the cutwidth. -/
theorem exists_order_orderMax_eq_cutWidth (G : Finset (Fin n × Fin n)) :
    ∃ l : List (Fin n), IsOrder l Finset.univ ∧
      orderMax (crossingCount G) l = cutWidth G :=
  exists_order_orderMax_eq_dp (crossingCount G) (crossingCount_empty G) Finset.univ

/-- **`cw ≤ w(π)`**: every linear order has `orderMax` at least the cutwidth. -/
theorem cutWidth_le_orderMax (G : Finset (Fin n × Fin n)) (l : List (Fin n))
    (hl : IsOrder l Finset.univ) :
    cutWidth G ≤ orderMax (crossingCount G) l :=
  dp_le_orderMax (crossingCount G) Finset.univ l hl

/-- Every cut of an order crosses at most `w(π) = orderMax` edges. -/
lemma crossingCount_le_orderMax_of_isOrderCut (G : Finset (Fin n × Fin n))
    {l : List (Fin n)} {S : Finset (Fin n)} (hS : IsOrderCut l S) :
    crossingCount G S ≤ orderMax (crossingCount G) l := by
  obtain ⟨k, hk, rfl⟩ := hS
  -- `le_orderMax r l hk : r (l.take k).toFinset ≤ orderMax r l`
  exact le_orderMax (crossingCount G) l hk

/-- **An optimal order exists**: one order of the vertex set such that every one
of its cuts has crossing count at most the cutwidth. -/
theorem exists_order_forall_isOrderCut_le_cutWidth (G : Finset (Fin n × Fin n)) :
    ∃ l : List (Fin n), IsOrder l Finset.univ ∧
      ∀ S : Finset (Fin n), IsOrderCut l S → crossingCount G S ≤ cutWidth G := by
  obtain ⟨l, hl, hopt⟩ := exists_order_orderMax_eq_cutWidth G
  refine ⟨l, hl, fun S hS => ?_⟩
  rw [← hopt]
  exact crossingCount_le_orderMax_of_isOrderCut G hS

/-! ## 3. The `CZ` edges of a circuit

`crossingCZ C S` of `BondByCrossing.lean` counts crossing `CZ` gate
**occurrences** of a circuit.  The list `circuitCZEdges C` records the edge of
each such occurrence, so that a repetition-free circuit edge list contained in
`G` yields `crossingCZ C S ≤ crossingCount G S`. -/

/-- The edge of a single gate, as a list: `[(i, j)]` for a `CZ` gate and `[]` for
every other gate (in particular for `CPhase`, which the `CZ` count ignores). -/
def gateCZEdges : Gate n → List (Fin n × Fin n)
  | Gate.CZ i j => [(i, j)]
  | _ => []

/-- The `CZ` edges of a layer, one entry per gate occurrence. -/
def layerCZEdges : Layer n → List (Fin n × Fin n)
  | [] => []
  | g :: t => gateCZEdges g ++ layerCZEdges t

/-- The `CZ` edges of a circuit, one entry per gate occurrence. -/
def circuitCZEdges : Circuit n → List (Fin n × Fin n)
  | [] => []
  | L :: t => layerCZEdges L ++ circuitCZEdges t

/-- The per-gate crossing count of `P9.55` is the length of the filtered edge
list of the gate. -/
lemma gateCZCrossing_eq_filter_length (S : Finset (Fin n)) (g : Gate n) :
    gateCZCrossing S g = ((gateCZEdges g).filter (crossesDecide S)).length := by
  cases g with
  | H i => simp [gateCZCrossing, gateCZEdges]
  | RY i θ => simp [gateCZCrossing, gateCZEdges]
  | RZ i φ => simp [gateCZCrossing, gateCZEdges]
  | CZ i j =>
      by_cases h : crossesDecide S (i, j) = true
      · simp [gateCZCrossing, gateCZEdges, h]
      · simp [gateCZCrossing, gateCZEdges, h]
  | CPhase i j θ => simp [gateCZCrossing, gateCZEdges]

/-- The layer crossing count is the length of the filtered edge list of the
layer. -/
lemma layerCrossing_eq_filter_length (L : Layer n) (S : Finset (Fin n)) :
    layerCrossing (gateCZCrossing S) L =
      ((layerCZEdges L).filter (crossesDecide S)).length := by
  induction L with
  | nil => rfl
  | cons g t ih =>
      show gateCZCrossing S g + layerCrossing (gateCZCrossing S) t =
        ((gateCZEdges g ++ layerCZEdges t).filter (crossesDecide S)).length
      rw [gateCZCrossing_eq_filter_length, ih, List.filter_append, List.length_append]

/-- **The circuit crossing count is a filtered edge count.** -/
theorem crossingCZ_eq_filter_length (C : Circuit n) (S : Finset (Fin n)) :
    crossingCZ C S = ((circuitCZEdges C).filter (crossesDecide S)).length := by
  induction C with
  | nil => rfl
  | cons L t ih =>
      show layerCrossing (gateCZCrossing S) L + crossingCZ t S =
        ((layerCZEdges L ++ circuitCZEdges t).filter (crossesDecide S)).length
      rw [layerCrossing_eq_filter_length, ih, List.filter_append, List.length_append]

/-- **A repetition-free list of edges of `G` crosses a cut no more often than
`G`.** -/
lemma length_filter_le_card_filter {α : Type*} [DecidableEq α]
    (l : List α) (G : Finset α) (p : α → Bool)
    (hnd : l.Nodup) (hsub : ∀ e ∈ l, e ∈ G) :
    (l.filter p).length ≤ (G.filter (fun e => p e)).card := by
  have hndf : (l.filter p).Nodup := hnd.filter p
  rw [← List.toFinset_card_of_nodup hndf]
  refine Finset.card_le_card ?_
  intro e he
  rw [List.mem_toFinset, List.mem_filter] at he
  exact Finset.mem_filter.mpr ⟨hsub e he.1, he.2⟩

/-- **The circuit crossing count is bounded by the graph crossing count**,
provided the circuit's `CZ` edges are edges of `G` and are listed without
repetition. -/
theorem crossingCZ_le_crossingCount (C : Circuit n) (G : Finset (Fin n × Fin n))
    (hnd : (circuitCZEdges C).Nodup)
    (hsub : ∀ e ∈ circuitCZEdges C, e ∈ G) (S : Finset (Fin n)) :
    crossingCZ C S ≤ crossingCount G S := by
  rw [crossingCZ_eq_filter_length]
  exact length_filter_le_card_filter (circuitCZEdges C) G (crossesDecide S) hnd hsub

/-! ## 4. The bond bounds (`P9.56`, second and third sentences)

The bond bound itself is `P9.55` (`cutRank_applyCircuit_le_two_pow_crossing`,
quoted from `BondByCrossing.lean`).  What is added here is the passage from the
gate count of the circuit to the crossing count of the graph, and the minimisation
over orders. -/

/-- **`P9.56`, third sentence**: for a fixed order `l`, the bond at every cut of
`l` is at most `2 ^ w(l)` times the input bond, where
`w(l) = orderMax (crossingCount G) l`. -/
theorem cutRank_le_two_pow_orderMax (C : Circuit n) (hC : CircuitNoCPhase C)
    (G : Finset (Fin n × Fin n)) (hnd : (circuitCZEdges C).Nodup)
    (hsub : ∀ e ∈ circuitCZEdges C, e ∈ G)
    (ψ : State n) {l : List (Fin n)} {S : Finset (Fin n)} (hS : IsOrderCut l S) :
    cutRank (applyCircuit C ψ) S ≤ 2 ^ orderMax (crossingCount G) l * cutRank ψ S := by
  refine (cutRank_applyCircuit_le_two_pow_crossing C ψ S hC).trans ?_
  refine Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by norm_num) ?_)
  exact (crossingCZ_le_crossingCount C G hnd hsub S).trans
    (crossingCount_le_orderMax_of_isOrderCut G hS)

/-- **`P9.56`, second sentence, order form**: at every cut of an order attaining
the cutwidth, the bond is at most `2 ^ cw` times the input bond. -/
theorem cutRank_le_two_pow_cutWidth (C : Circuit n) (hC : CircuitNoCPhase C)
    (G : Finset (Fin n × Fin n)) (hnd : (circuitCZEdges C).Nodup)
    (hsub : ∀ e ∈ circuitCZEdges C, e ∈ G)
    (ψ : State n) {l : List (Fin n)} (hopt : orderMax (crossingCount G) l = cutWidth G)
    {S : Finset (Fin n)} (hS : IsOrderCut l S) :
    cutRank (applyCircuit C ψ) S ≤ 2 ^ cutWidth G * cutRank ψ S := by
  have h := cutRank_le_two_pow_orderMax C hC G hnd hsub ψ hS
  rwa [hopt] at h

/-- **`P9.56`, second sentence**: for a product input the bond at every cut of an
optimal order is at most `2 ^ cw`, with no input factor. -/
theorem cutRank_applyCircuit_allZero_le_two_pow_cutWidth (C : Circuit n)
    (hC : CircuitNoCPhase C) (G : Finset (Fin n × Fin n))
    (hnd : (circuitCZEdges C).Nodup)
    (hsub : ∀ e ∈ circuitCZEdges C, e ∈ G)
    {l : List (Fin n)} (hopt : orderMax (crossingCount G) l = cutWidth G)
    {S : Finset (Fin n)} (hS : IsOrderCut l S) :
    cutRank (applyCircuit C (allZeroState n)) S ≤ 2 ^ cutWidth G := by
  have h := cutRank_le_two_pow_cutWidth C hC G hnd hsub (allZeroState n) hopt hS
  rwa [cutRank_allZero_eq_one, mul_one] at h

/-- **`P9.56`, second sentence, packaged form**: there is an order attaining the
cutwidth at whose every cut the bond of the member is at most `2 ^ cw`.  This is
the "for every `π` (optimal) the bond of every member is `≤ 2 ^ cw`" reading of
the proposition. -/
theorem exists_order_forall_cutRank_le_two_pow_cutWidth (C : Circuit n)
    (hC : CircuitNoCPhase C) (G : Finset (Fin n × Fin n))
    (hnd : (circuitCZEdges C).Nodup)
    (hsub : ∀ e ∈ circuitCZEdges C, e ∈ G) :
    ∃ l : List (Fin n), IsOrder l Finset.univ ∧
      orderMax (crossingCount G) l = cutWidth G ∧
      ∀ S : Finset (Fin n), IsOrderCut l S →
        cutRank (applyCircuit C (allZeroState n)) S ≤ 2 ^ cutWidth G := by
  obtain ⟨l, hl, hopt⟩ := exists_order_orderMax_eq_cutWidth G
  exact ⟨l, hl, hopt, fun S hS =>
    cutRank_applyCircuit_allZero_le_two_pow_cutWidth C hC G hnd hsub hopt hS⟩

/-! ## 5. The depth-three `H, CZ, H` class

The class of `P9.56` is the depth-three brickwork `H -- CZ -- H` of `Basic.lean`.
Its `CZ` edge list is the pair list of the middle layer, so the counting
hypotheses reduce to that list. -/

/-- The `CZ` edge list of a `CZ` layer is the pair list itself. -/
lemma layerCZEdges_czLayer (pairs : List (Fin n × Fin n)) :
    layerCZEdges (czLayer pairs) = pairs := by
  induction pairs with
  | nil => rfl
  | cons p t ih =>
      show gateCZEdges (Gate.CZ p.1 p.2) ++ layerCZEdges (czLayer t) = p :: t
      rw [ih]
      simp [gateCZEdges]

/-- A layer of Hadamards has no `CZ` edges. -/
lemma layerCZEdges_map_H (l : List (Fin n)) : layerCZEdges (l.map Gate.H) = [] := by
  induction l with
  | nil => rfl
  | cons i t ih => simp [layerCZEdges, gateCZEdges, ih]

/-- The Hadamard layer has no `CZ` edges. -/
lemma layerCZEdges_hadamardLayer : layerCZEdges (hadamardLayer n) = [] :=
  layerCZEdges_map_H (List.finRange n)

/-- **The `CZ` edge list of `H -- CZ -- H` is the middle pair list.** -/
theorem circuitCZEdges_brickworkHVH (pairs : List (Fin n × Fin n)) :
    circuitCZEdges (brickworkHVH pairs) = pairs := by
  simp [brickworkHVH, circuitCZEdges, layerCZEdges_czLayer, layerCZEdges_hadamardLayer]

/-- The depth-three brickwork has no `CPhase` gate. -/
theorem circuitNoCPhase_brickworkHVH (pairs : List (Fin n × Fin n)) :
    CircuitNoCPhase (brickworkHVH pairs) := by
  intro L hL
  simp only [brickworkHVH, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · exact layerNoCPhase_of_map_hadamard (List.finRange n)
  · exact layerNoCPhase_of_map_cz pairs
  · exact layerNoCPhase_of_map_hadamard (List.finRange n)

/-- **`P9.56` for the depth-three class**: if the `CZ` pairs of the brickwork are
a repetition-free list of edges of `G`, then the bond of the circuit output at
every cut of an optimal order of `G` is at most `2 ^ cutWidth G`. -/
theorem cutRank_brickworkHVH_le_two_pow_cutWidth (pairs : List (Fin n × Fin n))
    (G : Finset (Fin n × Fin n)) (hnd : pairs.Nodup)
    (hsub : ∀ p ∈ pairs, p ∈ G)
    {l : List (Fin n)} (hopt : orderMax (crossingCount G) l = cutWidth G)
    {S : Finset (Fin n)} (hS : IsOrderCut l S) :
    cutRank (applyCircuit (brickworkHVH pairs) (allZeroState n)) S ≤ 2 ^ cutWidth G := by
  refine cutRank_applyCircuit_allZero_le_two_pow_cutWidth (brickworkHVH pairs)
    (circuitNoCPhase_brickworkHVH pairs) G ?_ ?_ hopt hS
  · rwa [circuitCZEdges_brickworkHVH]
  · intro e he
    rw [circuitCZEdges_brickworkHVH] at he
    exact hsub e he

/-! ## 6. The `V_alt` instance -/

/-- **`P9.56` for `G_alt`**: the cutwidth of the `V_alt` gate graph
`gAltEdgeFinset W H` is the least value of the crossing-count order maximum. -/
theorem gAlt_cutWidth_eq_min_orders (W H : ℕ) :
    IsLeast {m : ℕ | ∃ l : List (Fin (W * H)), IsOrder l Finset.univ ∧
        orderMax (crossingCount (gAltEdgeFinset W H)) l = m}
      (cutWidth (gAltEdgeFinset W H)) :=
  cutWidth_eq_min_orders (gAltEdgeFinset W H)

end

end QuantumComplexityTheory.Shallow2DBoundary
