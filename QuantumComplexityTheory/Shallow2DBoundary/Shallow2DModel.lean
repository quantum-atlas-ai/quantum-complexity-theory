/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.DeltaStarGrid
import QuantumComplexityTheory.Shallow2DBoundary.DiagonalCPhase

set_option autoImplicit false

/-!

# A minimal model of shallow 2D circuits

`Shallow2DCircuit` records a `W × H` grid, a fixed depth `D`, one edge set per
layer, and one phase angle per layer and edge. Its semantics is the composition
of the `CPhase` layers applied to the all-zero state, followed by computational
basis measurement.

This is the model fixed in `MODEL.md`; every row of the inventory is expected to
state which strengthening or weakening of it is used.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

/-- A layered `CPhase` circuit on a `W × H` grid. -/
structure Shallow2DCircuit where
  /-- Number of columns. -/
  W : ℕ
  /-- Number of rows. -/
  H : ℕ
  /-- Number of layers (the depth). -/
  D : ℕ
  /-- The edges carrying a gate in each layer. -/
  layers : Fin D → Finset (Fin (W * H) × Fin (W * H))
  /-- The phase angle of each layer and edge. -/
  angle : Fin D → (Fin (W * H) × Fin (W * H)) → ℝ

/-- The all-zero state on `n` bits. -/
def zeroStateN (n : ℕ) : State n :=
  fun x => if (∀ i, x i = false) then 1 else 0

/-- The state produced by a shallow 2D circuit, layers applied from `0` to `D-1`. -/
noncomputable def applyShallow2DCircuit (C : Shallow2DCircuit) :
    State (C.W * C.H) → State (C.W * C.H) :=
  fun ψ =>
    (List.ofFn (fun d : Fin C.D => (C.layers d, C.angle d))).foldl
      (fun ψ p => applyCPhaseLayerE p.1 p.2 ψ) ψ

/-- The output distribution of a shallow 2D circuit: all-zero input, all-qubit
computational-basis measurement. -/
noncomputable def outputProb (C : Shallow2DCircuit)
    (x : BitString (C.W * C.H)) : ℝ :=
  Complex.normSq (applyShallow2DCircuit C (zeroStateN (C.W * C.H)) x)

/-- Every gate connects grid neighbours. -/
def IsNearestNeighbor (C : Shallow2DCircuit) : Prop :=
  ∀ (d : Fin C.D) (e : Fin (C.W * C.H) × Fin (C.W * C.H)),
    e ∈ C.layers d → gridDist C.W C.H e.1 e.2 = 1

/-- The depth is at most `Dmax`; `Dmax` is the "shallow" budget. -/
def IsShallow (C : Shallow2DCircuit) (Dmax : ℕ) : Prop := C.D ≤ Dmax

end QuantumComplexityTheory.Shallow2DBoundary
