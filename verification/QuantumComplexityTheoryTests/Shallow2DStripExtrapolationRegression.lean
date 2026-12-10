import QuantumComplexityTheory.Shallow2DBoundary.StripExtrapolationCounterexample
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Check the first strip at the minimum height with a nontrivial upper side. -/

set_option autoImplicit false
set_option warningAsError true

open QuantumComplexityTheory.Shallow2DBoundary
open scoped BigOperators

example : cutRank (graphState (gAltEdgeFinset 4 3)) (firstStrip 4 3) = 4 := by
  simpa using cutRank_gAltGraph_firstStrip (W := 4) (H := 3) (by decide)

example :
    (∏ j ∈ Finset.range ((3 + 1) / 2),
      cutRank (graphState (stripEdgeFinset 4 3 j)) (firstStrip 4 3 ∩ stripQubits 4 3 j)) = 1 :=
  stripProduct_firstStrip_eq_one (W := 4)

run_cmd
  for decl in [``cutRank_gAltGraph_firstStrip, ``stripProduct_firstStrip_eq_one,
      ``stripExtrapolationCounterexample] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
