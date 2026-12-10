import Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.Definitions
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
/-!
# Exact normalization under copying and zero padding

Copying every term equally leaves the normalized matrix unchanged. Appending
literal zero checks reduces the normalized matrix by the ratio of the original
copied term count to the new term count. The same identity holds for the real
trace expectation against any matrix, hence in particular every density operator.

These identities concern this explicit transformation only. They do not assert
a spectral reduction, an efficient construction, or quantum-PCP hardness.
-/

set_option autoImplicit false

namespace QuantumComplexityTheory.QuantumPCP

variable {n : Type*}

private theorem sum_copiedChecks {m r : ℕ} (h : Fin m → Matrix n n ℂ) :
    (∑ p, Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copiedChecks (r := r) h p) = (r : ℝ) • ∑ i, h i := by
  simp only [Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copiedChecks, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  exact (Nat.cast_smul_eq_nsmul ℝ r _).symm

private theorem sum_copiedPaddedChecks {m r : ℕ}
    (h : Fin m → Matrix n n ℂ) (t : ℕ) :
    (∑ p, Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copiedPaddedChecks (r := r) h t p) = (r : ℝ) • ∑ i, h i := by
  simp only [Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copiedPaddedChecks, Fintype.sum_sumElim, Finset.sum_const_zero,
    add_zero]
  exact sum_copiedChecks h

/-- Equal positive copy counts preserve the term-count-normalized operator. -/
theorem meanOperator_copiedChecks [Fintype n] [DecidableEq n] {m r : ℕ}
    (h : Fin m → Matrix n n ℂ) (hm : 0 < m) (hr : 0 < r) :
    Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copiedChecks (r := r) h) = Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator h := by
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  have hr0 : (r : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hr)
  simp only [Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator, Fintype.card_prod, Fintype.card_fin,
    sum_copiedChecks, smul_smul, Nat.cast_mul]
  apply congrArg (fun a : ℝ => a • ∑ i, h i)
  field_simp [hm0, hr0]

/-- The exact operator factor accounts for both copied terms and zero terms. -/
theorem meanOperator_copiedPaddedChecks [Fintype n] [DecidableEq n] {m r : ℕ}
    (h : Fin m → Matrix n n ℂ) (t : ℕ) (hm : 0 < m) (hr : 0 < r) :
    Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copiedPaddedChecks (r := r) h t) =
      Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor m r t • Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator h := by
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  have hr0 : (r : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hr)
  have htotal : (r : ℝ) * m + t ≠ 0 := ne_of_gt (by positivity)
  simp only [Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, sum_copiedPaddedChecks, smul_smul, Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor,
    Nat.cast_add, Nat.cast_mul]
  apply congrArg (fun a : ℝ => a • ∑ i, h i)
  field_simp [hm0, hr0, htotal]

/-- Positive original and copy counts give a strictly positive factor. -/
theorem copyPaddingFactor_pos {m r : ℕ} (t : ℕ)
    (hm : 0 < m) (hr : 0 < r) : 0 < Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor m r t := by
  unfold Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor
  apply div_pos <;> positivity

/-- Appending zero checks cannot increase the normalized operator's multiplier. -/
theorem copyPaddingFactor_le_one {m r : ℕ} (t : ℕ)
    (hm : 0 < m) (hr : 0 < r) : Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor m r t ≤ 1 := by
  unfold Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast Nat.le_add_right (r * m) t

variable [Fintype n] [DecidableEq n]

/-- The matrix normalization identity is respected by real trace expectation. -/
theorem traceEnergy_copiedPaddedChecks {m r : ℕ}
    (h : Fin m → Matrix n n ℂ) (t : ℕ) (hm : 0 < m) (hr : 0 < r)
    (rho : Matrix n n ℂ) :
    Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.traceEnergy (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copiedPaddedChecks (r := r) h t)) rho =
      Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.copyPaddingFactor m r t * Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.traceEnergy (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.meanOperator h) rho := by
  rw [meanOperator_copiedPaddedChecks h t hm hr]
  simp only [Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.traceEnergy, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re,
    smul_eq_mul]

end QuantumComplexityTheory.QuantumPCP
