import QuantumComplexityTheory.CircuitSimulationCostFrontier.DSOPConstruction

/-!
# Concrete `D_{m,g}` instances

The five instances `(m, g) = (2,2), (3,2), (2,3), (4,2), (3,3)` are the
fixed instances of the diagnostic script. For each instance we check:

* the oriented edge list is exactly the intended `K_m ∪ (g × g grid) + bridge`;
* the edge list is `Nodup` and has the Python edge count;
* the H-CZ-T-H gate list has the Python gate count and T-count;
* the SOP edge list computed by `sopEdges_finRange` is the intended edge list.

`decide` is used throughout; `native_decide` is deliberately avoided because
the repository's axiom audit does not allow its extra axiom.
-/

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

namespace CircuitSimulationCostFrontier

/-- Intended oriented edge relation of `D_{m,g}` on `Fin (m + g * g)`:
clique edges `i < j`, grid edges oriented by lexicographic `(row, col)`
order, and the bridge `0 → m` (clique vertex `0` to grid vertex `(0,0)`).
The undirected graph is the symmetric closure. -/
abbrev DAdj (m g : ℕ) (u v : Fin (m + g * g)) : Prop :=
  (u.val < v.val ∧ v.val < m) ∨
  (m ≤ u.val ∧ m ≤ v.val ∧
    let ui := (u.val - m) / g
    let uj := (u.val - m) % g
    let vi := (v.val - m) / g
    let vj := (v.val - m) % g
    ((ui = vi ∧ uj + 1 = vj) ∨
     (uj = vj ∧ ui + 1 = vi))) ∨
  (u.val = 0 ∧ v.val = m)

/-! ## `D_{2,2}`: `n = 6`, 6 edges, T-count 2, gate count 20 -/

def dEdges22 : List (Fin 6 × Fin 6) :=
  [(0, 1), (2, 3), (2, 4), (3, 5), (4, 5), (0, 2)]

def dT22 : List (Fin 6) := [0, 1]

theorem d22_validEdges : ∀ u v, (u, v) ∈ dEdges22 ↔ DAdj 2 2 u v := by
  decide

theorem d22_edgesNodup : dEdges22.Nodup := by decide

theorem d22_edgeCount : dEdges22.length = 6 := by decide

theorem d22_gateCount :
    (circuit (List.finRange 6) dEdges22 dT22).length = 20 := by decide

theorem d22_tCount : tCount (circuit (List.finRange 6) dEdges22 dT22) = 2 := by
  decide

theorem d22_sopEdges :
    (run (circuit (List.finRange 6) dEdges22 dT22) initialState).edges =
      dEdges22 := by
  apply sopEdges_finRange
  decide

/-! ## `D_{3,2}`: `n = 7`, 8 edges, T-count 3, gate count 25 -/

def dEdges32 : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 6), (5, 6), (0, 3)]

def dT32 : List (Fin 7) := [0, 1, 2]

theorem d32_validEdges : ∀ u v, (u, v) ∈ dEdges32 ↔ DAdj 3 2 u v := by
  decide

theorem d32_edgesNodup : dEdges32.Nodup := by decide

theorem d32_edgeCount : dEdges32.length = 8 := by decide

theorem d32_gateCount :
    (circuit (List.finRange 7) dEdges32 dT32).length = 25 := by decide

theorem d32_tCount : tCount (circuit (List.finRange 7) dEdges32 dT32) = 3 := by
  decide

theorem d32_sopEdges :
    (run (circuit (List.finRange 7) dEdges32 dT32) initialState).edges =
      dEdges32 := by
  apply sopEdges_finRange
  decide

/-! ## `D_{2,3}`: `n = 11`, 14 edges, T-count 2, gate count 38 -/

def dEdges23 : List (Fin 11 × Fin 11) :=
  [(0, 1), (2, 3), (3, 4), (5, 6), (6, 7), (8, 9), (9, 10),
   (2, 5), (5, 8), (3, 6), (6, 9), (4, 7), (7, 10), (0, 2)]

def dT23 : List (Fin 11) := [0, 1]

theorem d23_validEdges : ∀ u v, (u, v) ∈ dEdges23 ↔ DAdj 2 3 u v := by
  decide

theorem d23_edgesNodup : dEdges23.Nodup := by decide

theorem d23_edgeCount : dEdges23.length = 14 := by decide

theorem d23_gateCount :
    (circuit (List.finRange 11) dEdges23 dT23).length = 38 := by decide

theorem d23_tCount : tCount (circuit (List.finRange 11) dEdges23 dT23) = 2 := by
  decide

theorem d23_sopEdges :
    (run (circuit (List.finRange 11) dEdges23 dT23) initialState).edges =
      dEdges23 := by
  apply sopEdges_finRange
  decide

/-! ## `D_{4,2}`: `n = 8`, 11 edges, T-count 4, gate count 31 -/

def dEdges42 : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
   (4, 5), (4, 6), (5, 7), (6, 7), (0, 4)]

def dT42 : List (Fin 8) := [0, 1, 2, 3]

theorem d42_validEdges : ∀ u v, (u, v) ∈ dEdges42 ↔ DAdj 4 2 u v := by
  decide

theorem d42_edgesNodup : dEdges42.Nodup := by decide

theorem d42_edgeCount : dEdges42.length = 11 := by decide

theorem d42_gateCount :
    (circuit (List.finRange 8) dEdges42 dT42).length = 31 := by decide

theorem d42_tCount : tCount (circuit (List.finRange 8) dEdges42 dT42) = 4 := by
  decide

theorem d42_sopEdges :
    (run (circuit (List.finRange 8) dEdges42 dT42) initialState).edges =
      dEdges42 := by
  apply sopEdges_finRange
  decide

/-! ## `D_{3,3}`: `n = 12`, 16 edges, T-count 3, gate count 43 -/

def dEdges33 : List (Fin 12 × Fin 12) :=
  [(0, 1), (0, 2), (1, 2),
   (3, 4), (4, 5), (6, 7), (7, 8), (9, 10), (10, 11),
   (3, 6), (6, 9), (4, 7), (7, 10), (5, 8), (8, 11), (0, 3)]

def dT33 : List (Fin 12) := [0, 1, 2]

theorem d33_validEdges : ∀ u v, (u, v) ∈ dEdges33 ↔ DAdj 3 3 u v := by
  decide

theorem d33_edgesNodup : dEdges33.Nodup := by decide

theorem d33_edgeCount : dEdges33.length = 16 := by decide

theorem d33_gateCount :
    (circuit (List.finRange 12) dEdges33 dT33).length = 43 := by decide

theorem d33_tCount : tCount (circuit (List.finRange 12) dEdges33 dT33) = 3 := by
  decide

theorem d33_sopEdges :
    (run (circuit (List.finRange 12) dEdges33 dT33) initialState).edges =
      dEdges33 := by
  apply sopEdges_finRange
  decide

end CircuitSimulationCostFrontier
