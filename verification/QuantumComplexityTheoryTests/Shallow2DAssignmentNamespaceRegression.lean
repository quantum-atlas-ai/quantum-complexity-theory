import QuantumComplexityTheory.Shallow2DBoundary.SingleCrossing
import QuantumComplexityTheory.Shallow2DBoundary.EvenBond
import QuantumComplexityTheory.Shallow2DBoundary.DeltaStar
import QuantumComplexityTheory.Shallow2DBoundary.EffectiveGraph
import QuantumComplexityTheory.Shallow2DBoundary.DeltaStarGrid
import QuantumComplexityTheory.Shallow2DBoundary.RowPairStrip

/-!
The Bool subtype and the full-register assignments have different equivalences.
Both interfaces must remain available to a joint consumer of these legacy modules.
The grid modules share the existing vertex type and its row-major consumer.
-/

set_option autoImplicit false

namespace QuantumComplexityTheoryTests.Shallow2DAssignmentNamespaceRegression

open QuantumComplexityTheory.Shallow2DBoundary

#check (univBoolEquiv : ↥(Finset.univ : Finset Bool) ≃ Bool)
#check (univBitStringEquiv :
  (n : ℕ) → ((↥(Finset.univ : Finset (Fin n)) → Bool) ≃ BitString n))
#check (GridV : ℕ → ℕ → Type)
#check (gridIdx : (W H : ℕ) → GridV W H ≃ Fin (W * H))
#check (stripEdges : (W : ℕ) → Finset (Fin (2 * W) × Fin (2 * W)))
#check (rowPairStripEdges : (W H j : ℕ) → Finset (GridV W H × GridV W H))

example (W H : ℕ) : GridV W H = (Fin W × Fin H) := rfl

example (b : Bool) : univBoolEquiv ⟨b, Finset.mem_univ b⟩ = b := rfl

example (n : ℕ) (a : ↥(Finset.univ : Finset (Fin n)) → Bool) (i : Fin n) :
    univBitStringEquiv n a i = a ⟨i, Finset.mem_univ i⟩ := rfl

example (W H : ℕ) (i : Fin (W * H)) : gridDist W H i i = 0 := by
  simp

example {W H j : ℕ} (u : GridV W H) :
    u ∈ (stripCells W H j : Set (GridV W H)) ↔ u.2.val / 2 = j := by
  simp

end QuantumComplexityTheoryTests.Shallow2DAssignmentNamespaceRegression
