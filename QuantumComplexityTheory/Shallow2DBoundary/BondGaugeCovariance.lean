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

# P9.145, covariance of the bond gauge: eigenvalues change only by similarity

Source: `RANK1-VERIFY2-P32` (P32-8/P36-2, lemma P9.145): "bond 规范的协变性与不变量：`P ↦ LPR` 下谱只在相似意义下改变（插入 `GG⁻¹` + `LTR`）".
A column of the MPS has Kraus operators `M x`; its channel (transfer map) is

`transfer M (Z) = Σ_x, M x * Z * (M x)ᴴ`

(the matrix of `P9.119`). A **bond gauge transformation** replaces `M x` by `L * M x * R` with
`R = L⁻¹`. Then

`transfer (x ↦ L * M x * R) = Φ_L ∘ transfer M ∘ Φ_R`,  `Φ_A(Z) = A * Z * Aᴴ`,

so with `Φ_R = Φ_L⁻¹` the transfer maps are **similar** (conjugate by the invertible linear map
`Φ_L`), and their eigen-equations agree: the spectrum only changes by similarity.

**What is formalised.** The gauge map `Φ_L` (conjugation by `L`), the transfer-map conjugation
identity `transfer_gauge`, the inverse property `Φ_R ∘ Φ_L = id` under `L * R = R * L = 1`, and the
eigen-equation invariance `eigen_transfer_gauge` (eigenvalues of the transfer maps coincide).

**Not formalised.** The spectral statement for general eigenvalues/spectral radius is recorded in the
"eigen-equation" form (`∃ v ≠ 0, T v = c v`), which is the content used by the source; no norm or
spectral-radius API is involved. The `LTR` bookkeeping of the source's three-matrix convention is the
same conjugation with the appropriate inverse pair.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.BondGaugeCovariance

open scoped BigOperators
open Matrix

variable {d : ℕ} {X : Type*} [Fintype X]

/-- The conjugation map `Φ_A(Z) = A * Z * Aᴴ` on matrices. -/
def conjLin (A : Matrix (Fin d) (Fin d) ℂ) (Z : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ := A * Z * Aᴴ

/-- **The transfer map** of a set of Kraus operators: `Z ↦ Σ x, M x * Z * (M x)ᴴ`. -/
noncomputable def transfer (M : X → Matrix (Fin d) (Fin d) ℂ) (Z : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ x, M x * Z * (M x)ᴴ

/-- `Φ_L` is linear: it sends zero to zero. -/
lemma conjLin_zero (L : Matrix (Fin d) (Fin d) ℂ) : conjLin L 0 = 0 := by
  unfold conjLin
  simp

/-- `Φ_L` commutes with scalar multiplication. -/
lemma conjLin_smul (L : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (Z : Matrix (Fin d) (Fin d) ℂ) :
    conjLin L (c • Z) = c • conjLin L Z := by
  unfold conjLin
  rw [mul_smul_comm, smul_mul_assoc]

/-- **`Φ_R ∘ Φ_L = id`** when `L * R = R * L = 1`. -/
lemma conjLin_comp_eq_id (L R : Matrix (Fin d) (Fin d) ℂ) (_hLR : L * R = 1) (hRL : R * L = 1) :
    ∀ Z, conjLin R (conjLin L Z) = Z := by
  intro Z
  unfold conjLin
  have hmul : Lᴴ * Rᴴ = (R * L)ᴴ := by rw [Matrix.conjTranspose_mul]
  calc R * (L * Z * Lᴴ) * Rᴴ = (R * L) * Z * (Lᴴ * Rᴴ) := by noncomm_ring
    _ = (1 : Matrix (Fin d) (Fin d) ℂ) * Z * 1 := by
        rw [hRL, hmul, hRL, Matrix.conjTranspose_one]
    _ = Z := by simp

/-- **`Φ_L ∘ Φ_R = id`** when `L * R = R * L = 1`. -/
lemma conjLin_comp_eq_id' (L R : Matrix (Fin d) (Fin d) ℂ) (hLR : L * R = 1) (hRL : R * L = 1) :
    ∀ Z, conjLin L (conjLin R Z) = Z :=
  conjLin_comp_eq_id R L hRL hLR

/-- **The gauge conjugation of the transfer map**: with `M' x = L * M x * R`,
`transfer M' Z = Φ_L (transfer M (Φ_R Z))`. -/
theorem transfer_gauge (M : X → Matrix (Fin d) (Fin d) ℂ) (L R : Matrix (Fin d) (Fin d) ℂ)
    (Z : Matrix (Fin d) (Fin d) ℂ) :
    transfer (fun x => L * M x * R) Z = conjLin L (transfer M (conjLin R Z)) := by
  unfold transfer conjLin
  have hterm : ∀ x : X,
      (L * M x * R) * Z * ((L * M x * R))ᴴ = L * (M x * (R * Z * Rᴴ) * (M x)ᴴ) * Lᴴ := by
    intro x
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    noncomm_ring
  have hsum : (∑ x, (L * M x * R) * Z * ((L * M x * R))ᴴ)
      = ∑ x, L * (M x * (R * Z * Rᴴ) * (M x)ᴴ) * Lᴴ :=
    Finset.sum_congr rfl (fun x _ => hterm x)
  rw [hsum]
  rw [Finset.mul_sum, Finset.sum_mul]

/-- **The gauge transformation preserves eigen-equations**: if `R` is the inverse of `L`, the
conjugated transfer map `Φ_L ∘ T ∘ Φ_R` has the same eigenvalues as `T` (in the "eigenvector" form). -/
theorem eigen_transfer_gauge (T : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (L R : Matrix (Fin d) (Fin d) ℂ) (hLR : L * R = 1) (hRL : R * L = 1) (c : ℂ) :
    (∃ v, v ≠ 0 ∧ conjLin L (T (conjLin R v)) = c • v) ↔ (∃ w, w ≠ 0 ∧ T w = c • w) := by
  constructor
  · rintro ⟨v, hv, heig⟩
    refine ⟨conjLin R v, ?_, ?_⟩
    · intro hzero
      have : conjLin L (conjLin R v) = 0 := by rw [hzero, conjLin_zero]
      rw [conjLin_comp_eq_id' L R hLR hRL v] at this
      exact hv this
    · have h1 : conjLin R (conjLin L (T (conjLin R v))) = conjLin R (c • v) := by rw [heig]
      rw [conjLin_comp_eq_id L R hLR hRL, conjLin_smul] at h1
      exact h1
  · rintro ⟨w, hw, heig⟩
    refine ⟨conjLin L w, ?_, ?_⟩
    · intro hzero
      have : conjLin R (conjLin L w) = 0 := by rw [hzero, conjLin_zero]
      rw [conjLin_comp_eq_id L R hLR hRL w] at this
      exact hw this
    · rw [conjLin_comp_eq_id L R hLR hRL w, heig, conjLin_smul]

/-- **P9.145, the summary**: the bond gauge `M x ↦ L * M x * R` conjugates the transfer map by
`Φ_L` (`transfer_gauge`), and when `R` is the inverse of `L` the eigenvalue equations are unchanged
(`eigen_transfer_gauge`) — the spectrum changes only by similarity. -/
theorem bond_gauge_covariance_summary (M : X → Matrix (Fin d) (Fin d) ℂ)
    (L R : Matrix (Fin d) (Fin d) ℂ) (hLR : L * R = 1) (hRL : R * L = 1) (c : ℂ) :
    (∀ Z, transfer (fun x => L * M x * R) Z = conjLin L (transfer M (conjLin R Z))) ∧
      ((∃ v, v ≠ 0 ∧ conjLin L (transfer M (conjLin R v)) = c • v) ↔
        ∃ w, w ≠ 0 ∧ transfer M w = c • w) :=
  ⟨fun Z => transfer_gauge M L R Z,
    eigen_transfer_gauge (transfer M) L R hLR hRL c⟩

end QuantumComplexityTheory.Shallow2DBoundary.BondGaugeCovariance
