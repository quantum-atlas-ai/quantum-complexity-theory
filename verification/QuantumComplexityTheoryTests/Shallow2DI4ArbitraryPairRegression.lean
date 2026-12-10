import QuantumComplexityTheory.Shallow2DBoundary.I4FamilyMarginal
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Check a pair that is not a crossing edge and shares an exterior neighbour. -/

set_option autoImplicit false
set_option warningAsError true

open QuantumComplexityTheory.Shallow2DBoundary

example :
    rho (graphState (i4Edges 1)) {(0 : Fin (4 * 1)), 2} = (1 / 4 : ℂ) • 1 :=
  rho_pair_i4Family 1 0 2 (mem_i4Cut.mpr (by decide))
    (fun h => (by decide : ¬ (2 : Fin (4 * 1)).val % 4 < 2) (mem_i4Cut.mp h))

example : (crossingEdgeSet (i4Edges 3) (i4Cut 3)).card = 3 :=
  card_i4Crossing 3

run_cmd
  for decl in [``rho_pair_i4Family, ``rho_graphState_pair,
      ``rho_i4Family_crossingPair_eq_smul_one, ``card_i4Crossing] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
