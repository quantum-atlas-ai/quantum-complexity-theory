import QuantumComplexityTheory.Shallow2DBoundary.GraphPauliWeight
import QuantumComplexityTheory.Shallow2DBoundary.GraphStabilizerAction

/-!

# Weight of a product of graph-state stabilizers

For the Pauli product, repeated neighbour contributions cancel in pairs.
The weight counts the generator vertices and the odd-neighbour vertices
outside that set. An earlier version used the ordinary neighbour union for a set-level
surrogate. The three-vertex regression distinguishes these two counts.
-/

set_option autoImplicit false

namespace QuantumComplexityTheory.Shallow2DBoundary

/-- A vertex lies in the Pauli product's `Z` support exactly when it is
a neighbour of an odd number of selected generators. -/
theorem mem_stabilizerPauliProd_zset_iff_odd {n : ℕ}
    (G : Finset (Fin n × Fin n)) (T : Finset (Fin n)) (j : Fin n) :
    j ∈ (stabilizerPauliProd G T).zset ↔ (T.filter fun i => j ∈ neighborSet G i).card % 2 = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [stabilizerPauliProd_insert G ha, mul_zset, stabilizerPauli_zset_eq_neighborSet,
      Finset.mem_symmDiff, Finset.filter_insert]
    by_cases hj : j ∈ neighborSet G a
    · rw [ite_eq_left hj, Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.mp hm).1)]
      simp only [hj, true_and, not_true_eq_false, and_false, or_false, ih]
      omega
    · simp [hj, ih]

/-- The weight is the selected vertex count plus the size of the
product's `Z` support outside the selected vertices. -/
theorem pauliWeight_stabilizerPauliProd_eq_add_card_sdiff {n : ℕ}
    (G : Finset (Fin n × Fin n)) (T : Finset (Fin n)) :
    pauliWeight (stabilizerPauliProd G T) = T.card + ((stabilizerPauliProd G T).zset \ T).card := by
  rw [pauliWeight, stabilizerPauliProd_xset, Finset.union_comm,
    ← Finset.card_sdiff_add_card, Nat.add_comm]

end QuantumComplexityTheory.Shallow2DBoundary
