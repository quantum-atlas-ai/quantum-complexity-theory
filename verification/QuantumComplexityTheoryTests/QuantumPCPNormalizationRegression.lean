import QuantumComplexityTheory.QuantumPCP.Normalization
import Qatlib.Foundations.PureStateMath.MixedState
import Mathlib.Tactic.NormNum
import Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.Definitions
open Qatlib.Foundations.PureStateMath

/-!
# Frozen normalization contracts and physical consumers

These examples test matrix-valued identities, exact term counts, physical
expectations, and the zero-count boundary. They do not encode QMA hardness.
-/

set_option autoImplicit false

open scoped ComplexOrder

namespace Qatlib.Tests.QuantumPCPNormalizationRegression

open QuantumComplexityTheory.QuantumPCP

section Contracts

variable {n : Type*} [Fintype n] [DecidableEq n]

example {m r : ℕ} (h : Fin m → Matrix n n ℂ) (hm : 0 < m) (hr : 0 < r) :
    Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copiedChecks (r := r) h) = Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator h :=
  meanOperator_copiedChecks h hm hr

example {m r : ℕ} (h : Fin m → Matrix n n ℂ) (t : ℕ) (hm : 0 < m) (hr : 0 < r) :
    Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copiedPaddedChecks (r := r) h t) =
      Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor m r t • Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator h :=
  meanOperator_copiedPaddedChecks h t hm hr

example {m r : ℕ} (t : ℕ) (hm : 0 < m) (hr : 0 < r) :
    0 < Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor m r t := copyPaddingFactor_pos t hm hr

example {m r : ℕ} (t : ℕ) (hm : 0 < m) (hr : 0 < r) :
    Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor m r t ≤ 1 := copyPaddingFactor_le_one t hm hr

example {m r : ℕ} (h : Fin m → Matrix n n ℂ) (t : ℕ)
    (hm : 0 < m) (hr : 0 < r) (rho : Matrix n n ℂ) :
    Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.traceEnergy (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copiedPaddedChecks (r := r) h t)) rho =
      Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor m r t * Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.traceEnergy (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator h) rho :=
  traceEnergy_copiedPaddedChecks h t hm hr rho

end Contracts

/-- Use the existing physical state subtype, not a scalar energy surrogate. -/
example {D m r : ℕ} (h : Fin m → Operator D) (rho : DensityOperator D)
    (t : ℕ) (hm : 0 < m) (hr : 0 < r) :
    Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.traceEnergy (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copiedPaddedChecks (r := r) h t)) rho.val =
      Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor m r t * Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.traceEnergy (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator h) rho.val :=
  traceEnergy_copiedPaddedChecks h t hm hr rho.val

private def oneCheck : Fin 1 → Operator 1 := fun _ => 1

example : IsDensityOperator (1 : Operator 1) :=
  ⟨Matrix.PosSemidef.one, by simp⟩

example : Fintype.card ((Fin 3 × Fin 1) ⊕ Fin 2) = 5 := by decide

example : Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copiedChecks (r := 3) oneCheck) = Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator oneCheck :=
  meanOperator_copiedChecks oneCheck (by norm_num) (by norm_num)

example : Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copiedPaddedChecks (r := 3) oneCheck 2) =
    (3 / 5 : ℝ) • Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator oneCheck := by
  simpa [Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor] using
    meanOperator_copiedPaddedChecks oneCheck 2 (by norm_num) (by norm_num : 0 < 3)

example : Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.traceEnergy (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copiedPaddedChecks (r := 3) oneCheck 2)) 1 =
    3 / 5 := by
  rw [traceEnergy_copiedPaddedChecks oneCheck 2 (by norm_num) (by norm_num)]
  norm_num [Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor, Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.traceEnergy, Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator, oneCheck, Matrix.trace]

example {D m r : ℕ} (h : Fin m → Operator D) (hm : 0 < m) (hr : 0 < r) :
    Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copiedPaddedChecks (r := r) h 0) = Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator h := by
  rw [meanOperator_copiedPaddedChecks h 0 hm hr]
  have hcount : (r : ℝ) * m ≠ 0 :=
    mul_ne_zero (ne_of_gt (Nat.cast_pos.mpr hr)) (ne_of_gt (Nat.cast_pos.mpr hm))
  simp [Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor, hcount]

example : Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor 1 3 2 < 1 := by norm_num [Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor]

/-- The positive-count assumptions exclude the empty-family division convention. -/
example : Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor 1 0 2 = 0 := by norm_num [Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor]
example : Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor 0 3 2 = 0 := by norm_num [Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor]
example : Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copiedChecks (r := 0) oneCheck) = 0 := by
  simp [Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator]
example : Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator oneCheck ≠ 0 := by
  norm_num [Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator, oneCheck]

/-- Two distinct checks exercise both factors in the copied term count. -/
private def twoChecks : Fin 2 → Operator 1 := fun i => if i = 0 then 1 else 0

example : Fintype.card ((Fin 3 × Fin 2) ⊕ Fin 2) = 8 := by decide
example : Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor 2 3 2 = 3 / 4 := by norm_num [Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor]
example : Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.traceEnergy (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator twoChecks) 1 = 1 / 2 := by
  norm_num [Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.traceEnergy, Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator, twoChecks, Matrix.trace, Fin.sum_univ_two]
example : Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.traceEnergy (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copiedPaddedChecks (r := 3) twoChecks 2)) 1 =
    3 / 8 := by
  rw [traceEnergy_copiedPaddedChecks twoChecks 2 (by norm_num) (by norm_num)]
  norm_num [Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor, Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.traceEnergy, Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator, twoChecks, Matrix.trace,
    Fin.sum_univ_two]

#print axioms QuantumComplexityTheory.QuantumPCP.meanOperator_copiedChecks
#print axioms QuantumComplexityTheory.QuantumPCP.meanOperator_copiedPaddedChecks
#print axioms QuantumComplexityTheory.QuantumPCP.copyPaddingFactor_pos
#print axioms QuantumComplexityTheory.QuantumPCP.copyPaddingFactor_le_one
#print axioms QuantumComplexityTheory.QuantumPCP.traceEnergy_copiedPaddedChecks

end Qatlib.Tests.QuantumPCPNormalizationRegression
