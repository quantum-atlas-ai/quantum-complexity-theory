/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.TransferPerronOne
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!

# P9.120, the ∞-norm contraction claim of `P32-2` is **false** as stated: an explicit 2×2 counterexample

Source: `DELTA2D3-P32.md` §2.2 (`P32-2`; inventory label P9.120). The source claims that a
trace-preserving CP map is a contraction in the operator ∞-norm:

`‖Φ(X)‖∞ ≤ ‖X‖∞` for every `X`, hence spectral radius `≤ 1`.

**The claim is false in this generality.** Take the Kraus family (on 2 qubits)

`M₀ = |0⟩⟨0|`,  `M₁ = |0⟩⟨1|`.

It is trace-preserving: `M₀ᴴ M₀ + M₁ᴴ M₁ = |0⟩⟨0| + |1⟩⟨1| = 1`. But

`Φ(1) = M₀ M₀ᴴ + M₁ M₁ᴴ = 2|0⟩⟨0|`,

which has squared-norm `4` on the unit vector `|0⟩`, while `‖1 · |0⟩‖² = 1`. So the map **expands**
the operator at the identity and is not an ∞-norm contraction.

What *is* true (and what the source actually uses) is the corollary `|λᵢ| ≤ 1` for the transfer
matrix: a trace-preserving channel is a contraction in the **trace norm**, which bounds the spectral
radius. That is a different statement; it is not formalised here.

**What is formalised.** The counterexample: the Kraus family, its trace preservation
(`M_tracePreserving`), the value `Φ(1) = 2|0⟩⟨0|` (`channel_one`), and the failure of the contraction
inequality on the unit vector `|0⟩` (`not_infinity_contraction`), packaged as
`claim_false_summary`.

**Not formalised.** The trace-norm contraction and the spectral radius bound `≤ 1` (the true
corollary); no operator-norm space is built — the failure is exhibited directly on the squared
Euclidean norm of the vector `Φ(1)|0⟩`, which is enough to refute the claimed inequality.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.CPInfinityContraction

open QuantumComplexityTheory.Shallow2DBoundary.TransferPerronOne
open scoped BigOperators Matrix

/-- `|0⟩⟨0|` as a `2 × 2` complex matrix. -/
def M0 : Matrix (Fin 2) (Fin 2) ℂ := fun a b => if a = 0 ∧ b = 0 then 1 else 0

/-- `|0⟩⟨1|` as a `2 × 2` complex matrix. -/
def M1 : Matrix (Fin 2) (Fin 2) ℂ := fun a b => if a = 0 ∧ b = 1 then 1 else 0

/-- The two Kraus operators of the counterexample, indexed by `Fin 2`. -/
def M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun x => if x = 0 then M0 else M1

/-- The unit vector `|0⟩`. -/
def e0 : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0

/-- `M₀ᴴ M₀ = |0⟩⟨0|`. -/
lemma M0_conj_mul : M0ᴴ * M0 = M0 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [M0, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- `M₁ᴴ M₁ = |1⟩⟨1|`. -/
lemma M1_conj_mul : M1ᴴ * M1 = Matrix.of fun a b : Fin 2 => if a = 1 ∧ b = 1 then 1 else 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [M1, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- **The Kraus family is trace-preserving**: `M₀ᴴ M₀ + M₁ᴴ M₁ = 1`. -/
theorem M_tracePreserving : TracePreserving M := by
  intro c d
  fin_cases c <;> fin_cases d <;>
    simp [M, M0, M1, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- `M₀ M₀ᴴ = |0⟩⟨0|`. -/
lemma M0_mul_conj : M0 * M0ᴴ = M0 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [M0, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- `M₁ M₁ᴴ = |0⟩⟨0|` as well. -/
lemma M1_mul_conj : M1 * M1ᴴ = M0 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [M0, M1, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- **The channel sends the identity to `2|0⟩⟨0|`**: `Φ(1) = 2|0⟩⟨0|`. -/
theorem channel_one : channel M (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 • M0 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [channel, M, M0, M1, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply];
      norm_num

/-- `Φ(1)` applied to `|0⟩` is `2|0⟩`. -/
theorem channel_one_apply_e0 :
    (channel M (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ e0 = fun i => if i = 0 then 2 else 0 := by
  funext i
  rw [channel_one]
  fin_cases i <;> simp [e0, M0, Matrix.mulVec, dotProduct]

/-- The squared Euclidean norm of `|0⟩` is `1`. -/
lemma normSq_e0 : ∑ i : Fin 2, Complex.normSq (e0 i) = 1 := by
  simp [e0]

/-- **The ∞-norm contraction fails**: `Φ(1)|0⟩` has squared norm `4 > 1`, so
`‖Φ(1)‖ = 2 > 1 = ‖1‖`. -/
theorem not_infinity_contraction :
    ∑ i : Fin 2, Complex.normSq (((channel M (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ e0) i) >
      ∑ i : Fin 2, Complex.normSq (((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e0) i) := by
  rw [channel_one_apply_e0]
  simp [e0, Matrix.one_mulVec, Fin.sum_univ_two]
  norm_num

/-- **P9.120, the summary**: the trace-preserving CP map `Φ(X) = ∑ᵢ Mᵢ X Mᵢᴴ` of the source's
`P32-2` is **not** an ∞-norm contraction — `Φ(1) = 2|0⟩⟨0|`, so `Φ` doubles the norm of the identity
(`M_tracePreserving`, `channel_one`, `not_infinity_contraction`). The source's claimed corollary
`|λᵢ| ≤ 1` is a different (true) statement via trace-norm contraction; it is not formalised here. -/
theorem claim_false_summary :
    TracePreserving M ∧
      channel M (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 • M0 ∧
      (∑ i : Fin 2, Complex.normSq (((channel M (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ e0) i) >
        ∑ i : Fin 2, Complex.normSq (((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e0) i)) :=
  ⟨M_tracePreserving, channel_one, not_infinity_contraction⟩

end QuantumComplexityTheory.Shallow2DBoundary.CPInfinityContraction
