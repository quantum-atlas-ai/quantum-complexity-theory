import QuantumComplexityTheory.Shallow2DBoundary.PauliProductBasis

set_option autoImplicit false

open QuantumComplexityTheory.Shallow2DBoundary

private def leftSite : Finset (Fin 2) := {0}
private def rightSite : Finset (Fin 2) := {1}

private theorem sites_disjoint : Disjoint leftSite rightSite := by decide

private theorem pauli_products_span_two_sites :
    Submodule.span ℂ (Set.range (fun p =>
      (pauliProductFamily leftSite rightSite p).submatrix (unionAssignEquiv sites_disjoint)
        (unionAssignEquiv sites_disjoint))) = ⊤ :=
  span_pauliProducts_union_eq_top sites_disjoint

#print axioms pauliMul_pauliRestrict_union
#print axioms trace_conjTranspose_mul_pauliProductFamily
#print axioms pauli_products_span_two_sites
