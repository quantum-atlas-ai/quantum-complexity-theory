/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.Shallow2DModel
import QuantumComplexityTheory.Shallow2DBoundary.TensorWitness
import QuantumComplexityTheory.Shallow2DBoundary.IdentityMember

set_option autoImplicit false

/-!

# The tensor witness `t_×` of a shallow 2D circuit

`TensorWitness.tx` is defined for an arbitrary pure state and cut. This file
applies it to the state produced by `Shallow2DCircuit`, and records the basic
fact that a rank-one cut forces `t_× = ⊤` (no witness).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

/-- The state produced by a shallow 2D circuit on the all-zero input. -/
noncomputable def circuitState (C : Shallow2DCircuit) : State (C.W * C.H) :=
  applyShallow2DCircuit C (zeroStateN (C.W * C.H))

/-- The tensor witness `t_×` of a shallow 2D circuit at a cut. -/
noncomputable def circuitTx (C : Shallow2DCircuit)
    (S : Finset (Fin (C.W * C.H))) : WithTop ℕ :=
  tx (circuitState C) S

/-- The cut rank of a shallow 2D circuit at a cut. -/
noncomputable def circuitCutRank (C : Shallow2DCircuit)
    (S : Finset (Fin (C.W * C.H))) : ℕ :=
  cutRank (circuitState C) S

/-- **A rank-one cut has no tensor witness**: `t_× = ⊤`. -/
theorem circuitTx_eq_top_of_cutRank_le_one (C : Shallow2DCircuit)
    (S : Finset (Fin (C.W * C.H))) (h : circuitCutRank C S ≤ 1) :
    circuitTx C S = ⊤ :=
  tx_eq_top_of_cutRank_le_one h

/-- A depth-zero circuit leaves the all-zero state unchanged. -/
theorem circuitState_of_depth_zero (C : Shallow2DCircuit) (hD : C.D = 0) :
    circuitState C = zeroStateN (C.W * C.H) := by
  have hnil : (List.ofFn (fun d : Fin C.D => (C.layers d, C.angle d))) = [] := by
    simp [hD]
  unfold circuitState applyShallow2DCircuit
  rw [hnil]
  simp

/-- The all-zero state of `Shallow2DModel` is the all-zero state used by the
rest of the development. -/
lemma zeroStateN_eq_allZeroState (n : ℕ) : zeroStateN n = allZeroState n := rfl

/-- **Depth zero has cut rank one.** -/
theorem circuitCutRank_of_depth_zero (C : Shallow2DCircuit) (hD : C.D = 0)
    (S : Finset (Fin (C.W * C.H))) :
    circuitCutRank C S = 1 := by
  unfold circuitCutRank
  rw [circuitState_of_depth_zero C hD]
  rw [zeroStateN_eq_allZeroState]
  exact cutRank_allZero_eq_one S

/-- **Depth zero has no tensor witness**: `t_× = ⊤` on every nonempty, proper cut. -/
theorem circuitTx_of_depth_zero (C : Shallow2DCircuit) (hD : C.D = 0)
    (S : Finset (Fin (C.W * C.H))) (_hS : S.Nonempty) (_hS' : Sᶜ.Nonempty) :
    circuitTx C S = ⊤ :=
  circuitTx_eq_top_of_cutRank_le_one C S
    (le_of_eq (circuitCutRank_of_depth_zero C hD S))

end QuantumComplexityTheory.Shallow2DBoundary
