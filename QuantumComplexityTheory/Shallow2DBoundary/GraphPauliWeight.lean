import QuantumComplexityTheory.Shallow2DBoundary.GraphPauli

/-!

# shallow-2d formalization: the weight of one graph-state stabilizer generator

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `GraphPauli.lean`, which defines the Pauli
string `stabilizerPauli G i` of the generator `X_i ∏_{j ∈ N_G(i)} Z_j` and its weight
`pauliWeight P = |P.xset ∪ P.zset|`, and turns that weight into the explicit formula

`pauliWeight (stabilizerPauli G i) = |{i} ∪ N_G(i)|`,

which collapses to `1 + |N_G(i)|` when `G` is simple at `i`.

* §1 the neighbour set `neighborSet G i`: the far endpoints of the edges of `G` incident
  to `i`, i.e. a `Finset`-level reading of `N_G(i)`, with its membership criterion
  `mem_neighborSet`;
* §2 the two components of the generator, `stabilizerPauli_xset_eq_singleton` and
  `stabilizerPauli_zset_eq_neighborSet`, and the resulting weight formula
  `pauliWeight_stabilizerPauli`;
* §3 the simplification `pauliWeight_stabilizerPauli_simple` under `IsSimpleGraphAt G i`:
  no self-loop means `i ∉ neighborSet G i`, so the weight is `1 + |N_G(i)|`.

Boundary: this is the weight of a **single** generator only.  It does **not** define the
stabilizer *group*, does not prove that generators of different vertices commute, does
not treat the minimum weight of a stabilizer element (the quantity `P9.118` is about),
and does not touch `t_×`.  Nothing here is claimed as `P9.116`, `P9.117`, `P9.118` or
`P9.141`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. The neighbour set of a vertex -/

/-- **The neighbour set `N_G(i)`**: the far endpoints of the edges of `G` incident to
`i`.  This is the `Finset` behind the `Z` part of `stabilizerPauli G i`; a self-loop
`(i,i)` would put `i` itself into this set, which is why the simplification below assumes
`IsSimpleGraphAt G i`. -/
def neighborSet {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n) : Finset (Fin n) :=
  (G.filter (fun e : Fin n × Fin n => e.1 = i ∨ e.2 = i)).image (farEndpoint i)

/-- **Membership in the neighbour set**: `j` is a neighbour of `i` exactly when some
stored edge incident to `i` has far endpoint `j`. -/
lemma mem_neighborSet {n : ℕ} {G : Finset (Fin n × Fin n)} {i j : Fin n} :
    j ∈ neighborSet G i ↔
      ∃ e ∈ G, (e.1 = i ∨ e.2 = i) ∧ farEndpoint i e = j := by
  rw [neighborSet, Finset.mem_image]
  constructor
  · rintro ⟨e, he, hfar⟩
    exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2, hfar⟩
  · rintro ⟨e, he, hinc, hfar⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hinc⟩, hfar⟩

/-- The neighbour set is, by definition, the `Z` part of `stabilizerPauli G i`. -/
lemma stabilizerPauli_zset_eq_neighborSet {n : ℕ} (G : Finset (Fin n × Fin n))
    (i : Fin n) : (stabilizerPauli G i).zset = neighborSet G i := rfl

/-! ## 2. The two components and the weight formula -/

/-- **The `X` component** of the generator's Pauli string is the singleton `{i}`.  This
restates `GraphPauli.stabilizerPauli_xset` in this module so that both components appear
side by side. -/
lemma stabilizerPauli_xset_eq_singleton {n : ℕ} (G : Finset (Fin n × Fin n))
    (i : Fin n) : (stabilizerPauli G i).xset = {i} := stabilizerPauli_xset G i

/-- **The weight of the generator's Pauli string**: the number of qubits carrying a
nontrivial factor is the number of elements of `{i} ∪ N_G(i)`. -/
theorem pauliWeight_stabilizerPauli {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n) :
    pauliWeight (stabilizerPauli G i) = ({i} ∪ neighborSet G i).card := by
  unfold pauliWeight
  rw [stabilizerPauli_xset_eq_singleton, stabilizerPauli_zset_eq_neighborSet]

/-! ## 3. The simple-graph simplification -/

/-- **A vertex is not its own neighbour** when `G` is simple at `i`: if some incident
edge had far endpoint `i`, it would have to be the forbidden self-loop `(i,i)`. -/
lemma not_mem_neighborSet_self {n : ℕ} {G : Finset (Fin n × Fin n)} {i : Fin n}
    (h : IsSimpleGraphAt G i) : i ∉ neighborSet G i := by
  intro hi
  rw [mem_neighborSet] at hi
  obtain ⟨e, he, hinc, hfar⟩ := hi
  obtain ⟨a, b⟩ := e
  rcases hinc with h1 | h2
  · have hb : b = i := by
      have h' : farEndpoint i (a, b) = b := farEndpoint_of_left h1
      rw [h'] at hfar
      exact hfar
    have hloop : (i, i) ∈ G := by
      have : (a, b) = (i, i) := Prod.ext h1 hb
      rw [← this]
      exact he
    exact h.1 hloop
  · have ha : a ≠ i := by
      intro hai
      have hloop : (i, i) ∈ G := by
        have : (a, b) = (i, i) := Prod.ext hai h2
        rw [← this]
        exact he
      exact h.1 hloop
    have h' : farEndpoint i (a, b) = a := farEndpoint_of_right ha
    rw [h'] at hfar
    exact ha hfar

/-- **The weight of a generator at a simple vertex**: with no self-loop at `i` the `X`
and `Z` parts are disjoint, so the weight is `1 + |N_G(i)|`. -/
theorem pauliWeight_stabilizerPauli_simple {n : ℕ} (G : Finset (Fin n × Fin n))
    (i : Fin n) (h : IsSimpleGraphAt G i) :
    pauliWeight (stabilizerPauli G i) = 1 + (neighborSet G i).card := by
  rw [pauliWeight_stabilizerPauli, Finset.card_union_of_disjoint]
  · simp
  · exact Finset.disjoint_singleton_left.mpr (not_mem_neighborSet_self h)

end

end QuantumComplexityTheory.Shallow2DBoundary
