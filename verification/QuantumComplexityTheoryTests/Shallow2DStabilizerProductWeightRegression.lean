import QuantumComplexityTheory.Shallow2DBoundary.GraphPauliProdWeight

set_option autoImplicit false

open QuantumComplexityTheory.Shallow2DBoundary

private def pathEdges : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2)}

private def pathEnds : Finset (Fin 3) := {0, 2}

private theorem centre_is_in_neighbour_union :
    (1 : Fin 3) ∈ pathEnds.biUnion (neighborSet pathEdges) := by
  decide

private theorem path_ends_have_no_product_z :
    (stabilizerPauliProd pathEdges pathEnds).zset = ∅ := by
  ext j
  rw [mem_stabilizerPauliProd_zset_iff_odd]
  fin_cases j <;> decide

private theorem path_ends_product_weight :
    pauliWeight (stabilizerPauliProd pathEdges pathEnds) = 2 := by
  rw [pauliWeight_stabilizerPauliProd_eq_add_card_sdiff, path_ends_have_no_product_z]
  decide

#print axioms mem_stabilizerPauliProd_zset_iff_odd
#print axioms pauliWeight_stabilizerPauliProd_eq_add_card_sdiff
#print axioms centre_is_in_neighbour_union
#print axioms path_ends_product_weight
