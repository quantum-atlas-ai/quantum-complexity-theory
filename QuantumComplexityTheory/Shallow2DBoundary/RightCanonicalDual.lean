/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.146 (partial), right canonical form: unital channel, right eigenvector, dual adjointness

Source: `DELTA2D4-P36.md` §1.2 (proposition P36-2). The canonical form produced by the right-to-left
SVD sweep is **right canonical**: `Σ_x A(x) A(x)ᴴ = I`. Hence the column channel

`Φ(Z) = Σ_x M(x) · Z · M(x)ᴴ`   (`channel`)

is **unital**, `Φ(I) = I` (not trace-preserving), so the identity matrix is a **right** eigenvector
with eigenvalue `1` — the correction to the wording of P32-1 (which called it a left eigenvector).

The **dual** map is `Φ†(Z) = Σ_x M(x)ᴴ · Z · M(x)` (`dualChannel`); the channel commutes with the
dagger (`channel_dagger`): `Φ(Zᴴ) = Φ(Z)ᴴ`, so its spectrum is closed under complex conjugation
(`eigen_conj`).

**Status: partial.** Proved here: right-canonical ⇒ unital, `vec 1` right eigenvector, and the
conjugation-closure of the spectrum. **Not proved:** the dual as the Hilbert–Schmidt adjoint and the
full claim "the trace-preserving dual has the same eigenvalues" — those need the spectral theory of
the adjoint (matrix of the adjoint = conjugate transpose in the matrix-unit basis, plus the
conjugation-closure just established), which this module does not build.

**Not formalised at all.** The `∞`-norm contraction of the trace-preserving dual (`P9.120`, not done),
and the sweep algorithm itself.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.RightCanonicalDual

open scoped BigOperators
open Matrix

variable {n : ℕ} {X : Type*} [Fintype X]

/-- The Kraus channel of a column: `Φ(Z) = Σ_x M x * Z * (M x)ᴴ`. -/
noncomputable def channel (M : X → Matrix (Fin n) (Fin n) ℂ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ x, M x * Z * (M x)ᴴ

/-- The dual (trace-preserving side) of the column channel: `Φ†(Z) = Σ_x (M x)ᴴ * Z * M x`. -/
noncomputable def dualChannel (M : X → Matrix (Fin n) (Fin n) ℂ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ x, (M x)ᴴ * Z * M x

/-- **Right canonical form ⇒ unital**: `Σ_x M x * (M x)ᴴ = 1` implies `Φ(1) = 1`. -/
theorem channel_one (M : X → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∑ x, M x * (M x)ᴴ = 1) : channel M 1 = 1 := by
  unfold channel
  calc ∑ x, M x * 1 * (M x)ᴴ = ∑ x, M x * (M x)ᴴ := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Matrix.mul_one]
    _ = 1 := hM

/-- **The identity is a right eigenvector with eigenvalue `1`** (the P36-2 correction to P32-1). -/
theorem right_eigenvector (M : X → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∑ x, M x * (M x)ᴴ = 1) : channel M 1 = (1 : ℂ) • 1 := by
  rw [channel_one M hM, one_smul]

/-- **The channel commutes with the dagger**: `Φ(Zᴴ) = Φ(Z)ᴴ`. -/
theorem channel_dagger (M : X → Matrix (Fin n) (Fin n) ℂ)
    (Z : Matrix (Fin n) (Fin n) ℂ) : channel M Zᴴ = (channel M Z)ᴴ := by
  unfold channel
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- **The spectrum is closed under complex conjugation**: an eigenvector `Z` of eigenvalue `c` gives
the eigenvector `Zᴴ` of eigenvalue `conj c`. -/
theorem eigen_conj (M : X → Matrix (Fin n) (Fin n) ℂ)
    {Z : Matrix (Fin n) (Fin n) ℂ} {c : ℂ} (heig : channel M Z = c • Z) :
    channel M Zᴴ = (starRingEnd ℂ c) • Zᴴ := by
  rw [channel_dagger M Z, heig, Matrix.conjTranspose_smul]
  rw [starRingEnd_apply]

end QuantumComplexityTheory.Shallow2DBoundary.RightCanonicalDual
