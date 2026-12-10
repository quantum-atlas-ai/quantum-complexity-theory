import QuantumComplexityTheory.Shallow2DBoundary.RankProductInequality
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open scoped ComplexOrder

namespace QuantumComplexityTheory.Shallow2DBoundary

theorem rectangular_marginal_rank_bound
    (rho : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ)
    (positive : rho.PosSemidef) :
    rho.rank ≤ (partialTraceRight rho).rank * (partialTraceLeft rho).rank :=
  rank_le_rank_mul_rank positive

open Lean in
run_cmd do
  for decl in [``rectangular_marginal_rank_bound, ``rank_le_rank_mul_rank,
      ``mulVec_eq_zero_of_kron_one_mulVec_eq_zero,
      ``mulVec_eq_zero_of_one_kron_mulVec_eq_zero, ``range_subset_ranges] do
    for axiomName in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom in {decl}: {axiomName}"

end QuantumComplexityTheory.Shallow2DBoundary
