import QuantumComplexityTheory.Shallow2DBoundary.SingleCrossing
import QuantumComplexityTheory.Shallow2DBoundary.EvenBond
import QuantumComplexityTheory.Shallow2DBoundary.BondByCrossing
import QuantumComplexityTheory.Shallow2DBoundary.GraphState
import QuantumComplexityTheory.Shallow2DBoundary.C1NotNecessary

/-!
Joint consumers of the layer and witness-state interfaces.
The imports catch duplicate public names, and the explicit types keep the
distinct layer and state models available to downstream results.
-/

set_option autoImplicit false

open QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

variable {n : ℕ}

-- A product layer supplies one matrix per qubit; a gate list may repeat a qubit.
#check (apply1qLayer : (Fin n → Matrix2) → State n → State n)
#check (apply1qList : List (Fin n × Matrix2) → State n → State n)

-- The endpoint and edge interfaces remain distinct and jointly available.
#check (Crosses : Finset (Fin n) → Fin n → Fin n → Prop)
#check (CrossesEdge : Finset (Fin n) → (Fin n × Fin n) → Prop)

-- A consumer uses both layer models without changing their argument types.
example (U : Fin n → Matrix2) (L : List (Fin n × Matrix2)) (ψ : State n) : State n :=
  apply1qList L (apply1qLayer U ψ)

-- Existing cut-rank consumers continue to use the original theorem names.
#check (cutRank_apply1qLayer_le :
  (L : List (Fin n × Matrix2)) → (ψ : State n) → (S : Finset (Fin n)) →
    cutRank (apply1qList L ψ) S ≤ cutRank ψ S)
#check cutRank_stripLayers_le_four
#check cutRank_applyCPhase_le_of_crosses

#check (plusState : (n : ℕ) → State n)
#check (unnormalizedPlusState : State 1)
#check plusState_ne_zero
#check unnormalizedPlusState_ne_zero

end
