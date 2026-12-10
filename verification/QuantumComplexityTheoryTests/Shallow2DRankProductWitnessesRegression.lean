import QuantumComplexityTheory.Shallow2DBoundary.RankProductWitnesses
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Check the trace-one correlated witness and the role of positivity. -/

set_option autoImplicit false
set_option warningAsError true
open scoped ComplexOrder

open QuantumComplexityTheory.Shallow2DBoundary

example : rhoHalfTraceOne.PosSemidef ∧ rhoHalfTraceOne.trace = 1 :=
  ⟨rhoHalfTraceOne_posSemidef, rhoHalfTraceOne_trace⟩

example :
    rhoHalfTraceOne.rank = (marginalA rhoHalfTraceOne).rank * (marginalB rhoHalfTraceOne).rank ∧
      Corr rhoHalfTraceOne :=
  rankProductNotComplete_rhoHalfTraceOne

example :
    ∃ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (partialTraceRight M).rank * (partialTraceLeft M).rank < M.rank :=
  rank_product_fails_without_positivity

run_cmd
  for decl in [``rhoHalfTraceOne_posSemidef, ``rhoHalfTraceOne_trace, ``marginalA_rhoHalfTraceOne, ``marginalB_rhoHalfTraceOne,
      ``rankProductNotComplete_rhoHalfTraceOne, ``rank_product_fails_without_positivity,
      ``rank_eq_of_partialTrace_product] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
