/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CPhaseRankGateGraph
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

/-! Check that the four-edge CPhase example has an exact rank mismatch. -/

namespace QuantumComplexityTheory.Shallow2DBoundary

open CPhaseGateGraph

/-- The physical crossing phase rank and the graph cut-rank are computed in Lean. -/
theorem cphaseGateGraphRegression :
    CPhaseGateGraph.phaseK22.rank = 3 ∧ f2Rank k22Edges k22Cut = 1 ∧
      CPhaseGateGraph.phaseK22.rank ≠ 2 ^ f2Rank k22Edges k22Cut :=
  ⟨rank_phaseK22, f2Rank_k22Edges, CPhaseGateGraph.p9_93_rank_formula_fails⟩

open Lean in
run_cmd do
  for decl in [``cphaseGateGraphRegression, ``phaseK22_eq_prod,
      ``CPhaseGateGraph.p9_93_rank_formula_fails] do
    for axiomName in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom in {decl}: {axiomName}"

end QuantumComplexityTheory.Shallow2DBoundary
