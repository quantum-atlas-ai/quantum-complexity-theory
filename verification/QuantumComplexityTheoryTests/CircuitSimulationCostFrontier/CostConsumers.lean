import QuantumComplexityTheory.CircuitSimulationCostFrontier.DSOPConstruction

/-!
# Literal consumers of the retained circuit contracts

These types preserve the original source's vertex premises. They check the
retained circuit contracts; none asserts amplitude semantics or a lower bound.
-/

set_option autoImplicit false
set_option warningAsError true

open CircuitSimulationCostFrontier

namespace QuantumComplexityTheoryTests.CircuitSimulationCostFrontier

example {V : Type*} [DecidableEq V] (verts : List V)
    (E : List (V × V)) (T : List V) (hnd : verts.Nodup)
    (hE : ∀ u v, (u, v) ∈ E → u ∈ verts ∧ v ∈ verts) :
    (run (circuit verts E T) initialState).edges = E :=
  sopEdges_circuit verts E T hnd hE

example {V : Type*} [DecidableEq V] (verts : List V)
    (E : List (V × V)) (T : List V) :
    (circuit verts E T).length = 2 * verts.length + E.length + T.length :=
  gateCount_circuit verts E T

example {V : Type*} [DecidableEq V] (verts : List V)
    (E : List (V × V)) (T : List V) :
    tCount (circuit verts E T) = T.length :=
  tCount_circuit verts E T

end QuantumComplexityTheoryTests.CircuitSimulationCostFrontier
