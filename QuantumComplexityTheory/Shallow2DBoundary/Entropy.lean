import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Density

/-!

# shallow-2d formalization: the von Neumann entropy (B-class infrastructure)

The B-class rows of the shallow-2d inventory (mutual information, conditional
mutual information and entropy inequalities) need the **von Neumann entropy** of
the reduced density matrix built in `Density.lean`. This file supplies the
definition and its elementary bounds:

* `vnEntropy ρ hρ` is `-∑ i, λ i * log (λ i)` over the eigenvalues `λ` of a
  Hermitian matrix, exactly the textbook `S(ρ) = -tr(ρ log ρ)` written through
  the Mathlib eigenvalue list (`Matrix.IsHermitian.eigenvalues`);
* `vnEntropy_eq_sum_negMulLog` rewrites it as `∑ i, Real.negMulLog (λ i)`, the
  Mathlib form of the same sum that avoids any `0 * log 0` convention question
  (`Real.negMulLog 0 = 0`);
* `trace_eq_sum_eigenvalues_real` and `sum_eigenvalues_eq_one` record the trace
  as the real sum of the eigenvalues, so that `tr ρ = 1` is a normalization of
  the eigenvalue list;
* `vnEntropy_nonneg` proves `0 ≤ S(ρ)` for a positive semidefinite matrix of
  trace one, using only `0 ≤ λ i ≤ 1` for the individual eigenvalues;
* `vnEntropy_eq_zero_of_rank_le_one` proves that a positive semidefinite matrix
  of trace one and rank at most one has zero entropy, `vnEntropy_pure` applies it
  to the projector `|ψ⟩⟨ψ|` of a normalized vector, and
  `vnEntropy_rho_productVec` applies it to the reduced density matrix of a
  product state from `Density.lean`;
* `vnEntropy_le_log_rank` proves the general bound `S(ρ) ≤ log (rank ρ)` (the
  rank is Mathlib's matrix rank), and `vnEntropy_le_log_card` specializes it to
  `S(ρ) ≤ log (card ι)`.

Scope. This file only defines the entropy and proves the elementary properties
above. It does **not** prove additivity for tensor products
(`vnEntropy_product_add`), does not prove subadditivity or strong subadditivity,
and does not touch any inventory row. In particular it makes no claim about
`P9.78` or about the shallow-2d problem as a whole. The missing step for tensor
additivity is spelled out in the directory README (phase 2ac): Mathlib has no
statement that the eigenvalues of a Kronecker product are the products of the
eigenvalues, and this file does not attempt that spectral result.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open Matrix

open scoped BigOperators

noncomputable section

/-! ### The definition -/

/-- **The von Neumann entropy** of a Hermitian matrix, computed from its
eigenvalue list: `S(ρ) = -∑ i, λ i * log (λ i)`.

This is `-tr(ρ log ρ)` written through `Matrix.IsHermitian.eigenvalues`, which
indexes the eigenvalues of a Hermitian `ι × ι` matrix by the same type `ι`. No
positivity or normalization is assumed in the definition itself; the theorems
below add `ρ.PosSemidef` and `ρ.trace = 1` where they are needed.

The proof argument `hρ` is a proof of a proposition (`Matrix.IsHermitian` is a
`Prop`), so the value depends on it only up to proof irrelevance. -/
noncomputable def vnEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  -∑ i, hρ.eigenvalues i * Real.log (hρ.eigenvalues i)

/-! ### Rewriting the definition as a sum of `Real.negMulLog` -/

/-- **The entropy as a sum of `Real.negMulLog`.** Mathlib's `Real.negMulLog x`
is `-x * log x` with `Real.negMulLog 0 = 0`, so this form is the convenient one
for the inequalities below. -/
theorem vnEntropy_eq_sum_negMulLog {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) :
    vnEntropy ρ hρ = ∑ i, Real.negMulLog (hρ.eigenvalues i) := by
  rw [vnEntropy, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => by simp [Real.negMulLog])

/-! ### The trace is the sum of the eigenvalues -/

/-- **The trace is the sum of the eigenvalues**, in real form: the Mathlib
identity `Matrix.IsHermitian.trace_eq_sum_eigenvalues` read through the coercion
`ℝ → ℂ`. -/
theorem trace_eq_sum_eigenvalues_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) :
    ρ.trace = ((∑ i, hρ.eigenvalues i : ℝ) : ℂ) := by
  rw [hρ.trace_eq_sum_eigenvalues]
  push_cast
  rfl

/-- **A density matrix has eigenvalues summing to one**: `tr ρ = 1` becomes
`∑ i, λ i = 1` for the real eigenvalue list. -/
theorem sum_eigenvalues_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    ∑ i, hρ.eigenvalues i = 1 := by
  have h : ((∑ i, hρ.eigenvalues i : ℝ) : ℂ) = 1 := by
    rw [← trace_eq_sum_eigenvalues_real ρ hρ, htr]
  exact Complex.ofReal_injective (by simpa using h)

section ComplexOrder

open scoped ComplexOrder

/-! ### Nonnegativity -/

/-- **The von Neumann entropy is nonnegative** for a positive semidefinite
matrix of trace one: every eigenvalue satisfies `0 ≤ λ i ≤ 1`, and
`Real.negMulLog` is nonnegative on that interval.

The upper bound `λ i ≤ 1` is where `tr ρ = 1` enters: the eigenvalues are
nonnegative and sum to one, so each of them is at most the full sum. -/
theorem vnEntropy_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hpsd : ρ.PosSemidef) (htr : ρ.trace = 1) :
    0 ≤ vnEntropy ρ hpsd.1 := by
  rw [vnEntropy_eq_sum_negMulLog]
  have hsum : ∑ i, hpsd.1.eigenvalues i = 1 :=
    sum_eigenvalues_eq_one ρ hpsd.1 htr
  refine Finset.sum_nonneg (fun i _ => ?_)
  refine Real.negMulLog_nonneg (hpsd.eigenvalues_nonneg i) ?_
  rw [← hsum]
  exact Finset.single_le_sum (fun j _ => hpsd.eigenvalues_nonneg j) (Finset.mem_univ i)

/-! ### Rank one (pure) density matrices -/

/-- **The entropy vanishes for a positive semidefinite matrix of trace one and
rank at most one.** Such a matrix has at most one nonzero eigenvalue; since the
eigenvalues are nonnegative and sum to one, that eigenvalue (if present) is
exactly one, and `Real.negMulLog 1 = 0`. The trace condition also excludes the
zero matrix, so a nonzero eigenvalue does exist. -/
theorem vnEntropy_eq_zero_of_rank_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hpsd : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hrank : ρ.rank ≤ 1) : vnEntropy ρ hpsd.1 = 0 := by
  rw [vnEntropy_eq_sum_negMulLog]
  have hsum : ∑ i, hpsd.1.eigenvalues i = 1 :=
    sum_eigenvalues_eq_one ρ hpsd.1 htr
  have hcard : Fintype.card {i // hpsd.1.eigenvalues i ≠ 0} ≤ 1 := by
    rw [← hpsd.1.rank_eq_card_non_zero_eigs]
    exact hrank
  have hex : ∃ i, hpsd.1.eigenvalues i ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∑ i, hpsd.1.eigenvalues i = 0 := Finset.sum_eq_zero (fun i _ => h i)
    rw [hsum] at h0
    exact one_ne_zero h0
  obtain ⟨i₀, hi₀⟩ := hex
  have huniq : ∀ (i : ι), hpsd.1.eigenvalues i ≠ 0 → i = i₀ := by
    intro i hi
    exact congrArg Subtype.val (Fintype.card_le_one_iff.mp hcard ⟨i, hi⟩ ⟨i₀, hi₀⟩)
  have hzero : ∀ i, i ≠ i₀ → hpsd.1.eigenvalues i = 0 := by
    intro i hi
    by_contra hne
    exact hi (huniq i hne)
  have hval : hpsd.1.eigenvalues i₀ = 1 := by
    rw [← hsum, Finset.sum_eq_single i₀]
    · intro b _ hb
      exact hzero b hb
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  rw [Finset.sum_eq_single i₀]
  · rw [hval, Real.negMulLog_one]
  · intro b _ hb
    rw [hzero b hb, Real.negMulLog_zero]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

/-- **A pure state has zero entropy**: for the rank-one projector
`|ψ⟩⟨ψ| = vecMulVec ψ (star ψ)` normalized so that `∑ i, ‖ψ i‖² = 1`, the von
Neumann entropy vanishes. This is the `vnEntropy_pure` item of the phase-2ac
plan, built from `Matrix.posSemidef_vecMulVec_self_star`,
`Matrix.rank_vecMulVec_le` and `vnEntropy_eq_zero_of_rank_le_one`. -/
theorem vnEntropy_pure {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ)
    (hψ : ∑ i, Complex.normSq (ψ i) = 1) :
    vnEntropy (Matrix.vecMulVec ψ (fun j => star (ψ j)))
      (Matrix.posSemidef_vecMulVec_self_star ψ).1 = 0 := by
  have htr : (Matrix.vecMulVec ψ (fun j => star (ψ j))).trace = 1 := by
    rw [Matrix.trace_vecMulVec, dotProduct]
    have hone : ((∑ i, Complex.normSq (ψ i) : ℝ) : ℂ) = 1 := by
      rw [hψ]
      norm_num
    rw [← hone]
    push_cast
    exact Finset.sum_congr rfl (fun i _ => Complex.mul_conj (ψ i))
  exact vnEntropy_eq_zero_of_rank_le_one _ (Matrix.posSemidef_vecMulVec_self_star ψ) htr
    (Matrix.rank_vecMulVec_le _ _)

/-- **A rank-one density matrix has zero entropy**: the special case
`rank ρ = 1` of `vnEntropy_eq_zero_of_rank_le_one`. -/
theorem vnEntropy_eq_zero_of_rank_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hpsd : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hrank : ρ.rank = 1) : vnEntropy ρ hpsd.1 = 0 :=
  vnEntropy_eq_zero_of_rank_le_one ρ hpsd htr (le_of_eq hrank)

/-! ### The entropy is at most the logarithm of the rank -/

/-- **A density matrix has positive rank.** The trace is one, hence at least one
eigenvalue is nonzero, hence the rank (the number of nonzero eigenvalues) is
positive. -/
theorem rank_pos_of_trace_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hpsd : ρ.PosSemidef) (htr : ρ.trace = 1) :
    0 < ρ.rank := by
  have hsum : ∑ i, hpsd.1.eigenvalues i = 1 :=
    sum_eigenvalues_eq_one ρ hpsd.1 htr
  have hex : ∃ i, hpsd.1.eigenvalues i ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∑ i, hpsd.1.eigenvalues i = 0 := Finset.sum_eq_zero (fun i _ => h i)
    rw [hsum] at h0
    exact one_ne_zero h0
  obtain ⟨i, hi⟩ := hex
  rw [hpsd.1.rank_eq_card_non_zero_eigs]
  exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩

/-- **A positive semidefinite matrix of trace zero has zero entropy.** Mathlib's
`Matrix.PosSemidef.trace_eq_zero_iff` identifies such a matrix with `0`, whose
eigenvalues all vanish. -/
theorem vnEntropy_eq_zero_of_trace_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hpsd : ρ.PosSemidef) (htr : ρ.trace = 0) :
    vnEntropy ρ hpsd.1 = 0 := by
  have hzero : ρ = 0 := hpsd.trace_eq_zero_iff.mp htr
  have heigs : hpsd.1.eigenvalues = 0 := hpsd.1.eigenvalues_eq_zero_iff.mpr hzero
  rw [vnEntropy_eq_sum_negMulLog]
  simp [heigs]

/-- **The von Neumann entropy is at most the logarithm of the rank**:
`S(ρ) ≤ log (rank ρ)`.

The proof only uses the eigenvalues: let `s` be the support of the eigenvalue
list and `k = card s` the rank. On the support the elementary inequality
`log x ≤ x - 1` applied to `x = 1 / (k * λ i)` gives
`λ i * log (1 / (k * λ i)) ≤ 1/k - λ i`; summing and using `∑ λ i = 1` yields
`∑ λ i * log (1 / (k * λ i)) ≤ 0`. Rewriting
`λ * log (1 / (k * λ)) = -λ * log λ - λ * log k` then turns this into
`S(ρ) - log k ≤ 0`. -/
theorem vnEntropy_le_log_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hpsd : ρ.PosSemidef) (htr : ρ.trace = 1) :
    vnEntropy ρ hpsd.1 ≤ Real.log (ρ.rank : ℝ) := by
  set p : ι → ℝ := hpsd.1.eigenvalues with hpdef
  have hp : ∀ i, 0 ≤ p i := fun i => hpsd.eigenvalues_nonneg i
  have hsum : ∑ i, p i = 1 := sum_eigenvalues_eq_one ρ hpsd.1 htr
  set s : Finset ι := Finset.univ.filter (fun i => p i ≠ 0) with hsdef
  set k : ℕ := s.card with hkdef
  have hrank : ρ.rank = k := by
    rw [hpsd.1.rank_eq_card_non_zero_eigs]
    show Fintype.card {i // p i ≠ 0} = k
    rw [Fintype.card_subtype]
  have hsum_s : ∑ i ∈ s, p i = 1 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
      (fun i => p i ≠ 0) (fun i => p i)
    have hnot : ∑ i ∈ Finset.univ.filter (fun i => ¬ (p i ≠ 0)), p i = 0 :=
      Finset.sum_eq_zero (fun i hi => by simpa using (Finset.mem_filter.mp hi).2)
    rw [hnot, add_zero] at hsplit
    rw [← hsum]
    exact hsplit
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · have hcard : s.card = 0 := by rw [hkdef] at h; exact h
      have : ∑ i ∈ s, p i = 0 := by
        rw [Finset.card_eq_zero] at hcard
        simp [hcard]
      rw [hsum_s] at this
      exact absurd this one_ne_zero
    · exact h
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hkne : (k : ℝ) ≠ 0 := hkR.ne'
  -- The pointwise identity on the support
  have hkey : ∀ i ∈ s, p i * Real.log (1 / ((k : ℝ) * p i)) =
      Real.negMulLog (p i) - p i * Real.log (k : ℝ) := by
    intro i hi
    have hpi : p i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hlog : Real.log ((k : ℝ) * p i) = Real.log (k : ℝ) + Real.log (p i) :=
      Real.log_mul hkne hpi
    rw [one_div, Real.log_inv, hlog, Real.negMulLog]
    ring
  -- The Jensen-type inequality on the support
  have hineq : ∑ i ∈ s, p i * Real.log (1 / ((k : ℝ) * p i)) ≤ 0 := by
    have hterm : ∀ i ∈ s, p i * Real.log (1 / ((k : ℝ) * p i)) ≤ (k : ℝ)⁻¹ - p i := by
      intro i hi
      have hpi : 0 < p i :=
        lt_of_le_of_ne (hp i) (Ne.symm (Finset.mem_filter.mp hi).2)
      have hlogineq : Real.log (1 / ((k : ℝ) * p i)) ≤ 1 / ((k : ℝ) * p i) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      refine (mul_le_mul_of_nonneg_left hlogineq hpi.le).trans (le_of_eq ?_)
      field_simp
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_const, hsum_s, nsmul_eq_mul]
    have hcast : (s.card : ℝ) = (k : ℝ) := by exact_mod_cast hkdef.symm
    rw [hcast, mul_inv_cancel₀ hkne, sub_self]
  -- The entropy is the support sum `∑ Real.negMulLog (p i)`
  have hS : vnEntropy ρ hpsd.1 = ∑ i ∈ s, Real.negMulLog (p i) := by
    rw [vnEntropy_eq_sum_negMulLog]
    have hsubset : s ⊆ (Finset.univ : Finset ι) := Finset.subset_univ s
    have hzero : ∀ x ∈ (Finset.univ : Finset ι), x ∉ s → Real.negMulLog (p x) = 0 := by
      intro x _ hx
      have hpx : p x = 0 := by
        by_contra hne
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
      rw [hpx, Real.negMulLog_zero]
    rw [← Finset.sum_subset hsubset hzero]
  have hsplit : ∑ i ∈ s, p i * Real.log (1 / ((k : ℝ) * p i)) =
      (∑ i ∈ s, Real.negMulLog (p i)) - Real.log (k : ℝ) := by
    calc ∑ i ∈ s, p i * Real.log (1 / ((k : ℝ) * p i))
        = ∑ i ∈ s, (Real.negMulLog (p i) - p i * Real.log (k : ℝ)) :=
          Finset.sum_congr rfl hkey
      _ = (∑ i ∈ s, Real.negMulLog (p i)) - ∑ i ∈ s, p i * Real.log (k : ℝ) := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ i ∈ s, Real.negMulLog (p i)) - Real.log (k : ℝ) := by
          rw [← Finset.sum_mul, hsum_s, one_mul]
  rw [hS, hrank]
  linarith

/-- **The von Neumann entropy is at most `log` of the size of the matrix**:
`S(ρ) ≤ log (card ι)`. This follows from `vnEntropy_le_log_rank` and
`Matrix.rank_le_card_height`. -/
theorem vnEntropy_le_log_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hpsd : ρ.PosSemidef) (htr : ρ.trace = 1) :
    vnEntropy ρ hpsd.1 ≤ Real.log (Fintype.card ι : ℝ) := by
  refine (vnEntropy_le_log_rank ρ hpsd htr).trans (Real.log_le_log ?_ ?_)
  · exact_mod_cast rank_pos_of_trace_eq_one ρ hpsd htr
  · exact_mod_cast Matrix.rank_le_card_height ρ

end ComplexOrder

/-! ### The reduced density matrix of a product state -/

/-- **The reduced density matrix of a product state has zero entropy.** This
combines the rank bound `rho_productVec_rank_le_one` of `Density.lean` with
`vnEntropy_eq_zero_of_rank_le_one`; the only extra input is the normalization
`tr ρ = 1`, which `Density.lean` does not assume (it has no normalization
predicate on states). -/
theorem vnEntropy_rho_productVec {n : ℕ} (φ : Fin n → Bool → ℂ) (S : Finset (Fin n))
    (htr : (rho (productVec φ) S).trace = 1) :
    vnEntropy (rho (productVec φ) S) (rho_isHermitian (productVec φ) S) = 0 := by
  rw [show rho_isHermitian (productVec φ) S = (rho_posSemidef (productVec φ) S).1 from
    Subsingleton.elim _ _]
  exact vnEntropy_eq_zero_of_rank_le_one _ (rho_posSemidef (productVec φ) S) htr
    (rho_productVec_rank_le_one φ S)

end

end QuantumComplexityTheory.Shallow2DBoundary
