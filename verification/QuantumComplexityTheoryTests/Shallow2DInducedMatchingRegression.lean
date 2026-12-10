/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.InducedMatchingExtraction
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

/-! Consumers for the oriented graph correspondence and the P9.82 extraction bound. -/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-- The canonical oriented edges represent the undirected graph used by the cut. -/
theorem inducedMatchingRegression_graph (u v : GridV 3 3) :
    (gAltGraph 3 3).Adj u v ↔ (u, v) ∈ gAltEdges 3 3 ∨ (v, u) ∈ gAltEdges 3 3 :=
  gAltGraph_adj_iff_mem_or_mem u v

/-- Both horizontal and staggered vertical edges contribute to this nonempty cut. -/
theorem inducedMatchingRegression_crossing :
    (cutCrossingEdges (gAltEdges 2 2) ({(0, 0)} : Finset (GridV 2 2))).card = 2 := by
  decide

/-- Every cut of this rectangular grid has an induced matching with the claimed bound. -/
theorem inducedMatchingRegression_rectangularCut (S : Finset (GridV 3 2)) :
    ∃ M : Finset (GridEdge 3 2),
      IsInducedMatching (gAltEdges 3 2) S M ∧
        12 * M.card ≥ (cutCrossingEdges (gAltEdges 3 2) S).card :=
  exists_induced_matching_ge_div_twelve 3 2 S

open Lean in
run_cmd do
  for decl in [``inducedMatchingRegression_graph,
      ``inducedMatchingRegression_crossing,
      ``inducedMatchingRegression_rectangularCut,
      ``exists_horiz_matching,
      ``exists_vert_matching] do
    for axiomName in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom in {decl}: {axiomName}"

end QuantumComplexityTheory.Shallow2DBoundary
