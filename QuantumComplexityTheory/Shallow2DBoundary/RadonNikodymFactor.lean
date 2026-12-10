/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.155, the Radon–Nikodym factor: exact zero and `sup ρ ≥ 2` in `ℤ[√2, i]`

Source: `C1ENUMI4-P37.md` §4.5 (proposition P37-4; inventory label P9.155). The transfer weight is

`ρ(m) = Σ_p |Z_I(p,m)|² / 2^n`, and `Z_I` is a sum of powers of `ζ = e^{iπ/4}` with integer
coefficients, so `Z = (A' + B'√2)/2 + i(C' + D'√2)/2` and

`|Z|² = ((A' + B'√2)² + (C' + D'√2)²)/4`,  `Σ_p |Z|² = (N + M√2)/4`,
`ρ = (N + M√2)/(4·2^n)` with integers `N, M`.

**What is formalised.**
* the algebraic-number model `Q2 = ℚ × ℚ` for `a + b√2` with its evaluation in `ℝ`
  (`evalQ2`), and the **exact-zero criterion** `evalQ2 x = 0 ↔ x.1 = 0 ∧ x.2 = 0`
  (`evalQ2_eq_zero_iff`), which uses the irrationality of `√2`
  (`irrational_sqrt_two`, `Irrational.ne_rat`) — this is the source's
  "`|Z|² = 0` iff `A'=B'=C'=D'=0`" step;
* the same criterion for `ρ` itself (`rho_eq_zero_iff`): `ρ = 0 ↔ N = 0 ∧ M = 0`, the **exact zero**
  of the device measure (the source's `inf ρ = 0` witness);
* the nine exact values of the source table (`tableValues`), with `0` and `2` among them and
  `0 ≤ ρ ≤ 2` on the table (`table_bounds`), so `sup ρ ≥ 2` and `inf ρ = 0` on the sampled fields
  (`table_sup_two`, `table_inf_zero`).

**Not formalised.** That the nine values are the values of the actual `Z_I` sums (that is the
source's 1200-field numeric computation, not re-derived here); the lack of a global upper bound on
`M`'s field space (`2.2e12` points) is a documented open point of the source.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.RadonNikodymFactor

open Real

/-- The algebraic numbers `a + b√2` with rational `a, b`. -/
abbrev Q2 : Type := ℚ × ℚ

/-- Evaluation of `a + b√2` in `ℝ`. -/
noncomputable def evalQ2 (x : Q2) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 2

/-- **The exact-zero criterion**: `a + b√2 = 0` iff `a = b = 0` (irrationality of `√2`). -/
theorem evalQ2_eq_zero_iff (x : Q2) : evalQ2 x = 0 ↔ x.1 = 0 ∧ x.2 = 0 := by
  constructor
  · intro h
    rcases eq_or_ne x.2 0 with h2 | h2
    · have hsum : evalQ2 x = (x.1 : ℝ) := by simp [evalQ2, h2]
      have hx1 : (x.1 : ℝ) = 0 := by rw [← hsum]; exact h
      exact ⟨by exact_mod_cast hx1, h2⟩
    · exfalso
      have hb : (x.2 : ℝ) ≠ 0 := by exact_mod_cast h2
      have hreal : (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 2 = 0 := h
      have hval : Real.sqrt 2 = -((x.1 : ℝ) / (x.2 : ℝ)) := by
        field_simp
        linarith
      have hq : Real.sqrt 2 = ((((-x.1 : ℚ) / x.2 : ℚ)) : ℝ) := by
        rw [hval]
        push_cast
        ring
      exact (irrational_sqrt_two.ne_rat ((-x.1 : ℚ) / x.2)) hq
  · rintro ⟨h1, h2⟩
    unfold evalQ2
    rw [h1, h2]
    simp

/-- The Radon–Nikodym factor `ρ = (N + M√2)/(4·2^n)`. -/
noncomputable def rho (N M : ℤ) (n : ℕ) : ℝ := ((N : ℝ) + (M : ℝ) * Real.sqrt 2) / (4 * 2 ^ n)

/-- **`ρ` is exactly zero iff both integer coefficients vanish** — the exact zero of the device
measure (source: `inf ρ = 0`). -/
theorem rho_eq_zero_iff (N M : ℤ) (n : ℕ) : rho N M n = 0 ↔ N = 0 ∧ M = 0 := by
  have hden : (4 * 2 ^ n : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have hzero : (N : ℝ) + (M : ℝ) * Real.sqrt 2 = 0 := by
      have h' := h
      unfold rho at h'
      field_simp at h'
      linarith
    rcases eq_or_ne M 0 with hM | hM
    · subst hM
      have hN : (N : ℝ) = 0 := by simpa using hzero
      exact ⟨by exact_mod_cast hN, rfl⟩
    · exfalso
      have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM
      have hval : Real.sqrt 2 = -((N : ℝ) / (M : ℝ)) := by
        field_simp
        linarith
      have hq : Real.sqrt 2 = ((((-N : ℚ) / (M : ℚ) : ℚ)) : ℝ) := by
        rw [hval]
        push_cast
        ring
      exact (irrational_sqrt_two.ne_rat ((-N : ℚ) / (M : ℚ))) hq
  · rintro ⟨rfl, rfl⟩
    simp [rho]

/-- The nine exact values of the source table (`m = 3`): `0`, `1−√2/2`, `1/2`, `1−√2/4`, `1`,
`1+√2/4`, `3/2`, `1+√2/2`, `2`. -/
def tableValues : List Q2 :=
  [(0, 0), (1, -1 / 2), (1 / 2, 0), (1, -1 / 4), (1, 0), (1, 1 / 4), (3 / 2, 0), (1, 1 / 2),
    (2, 0)]

/-- `√2 ≤ 2`. -/
lemma sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  have h : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 from by norm_num, Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
  linarith

/-- **The table bounds**: every value lies in `[0, 2]`. -/
theorem table_bounds (x : Q2) (hx : x ∈ tableValues) : 0 ≤ evalQ2 x ∧ evalQ2 x ≤ 2 := by
  simp only [tableValues, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [evalQ2, Rat.cast_zero, Rat.cast_one, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat,
      ] <;>
    constructor <;> nlinarith [sqrt_two_le_two, Real.sqrt_nonneg 2, sqrt_two_le_two]

/-- **`sup ρ ≥ 2` on the table**: the value `2` is attained (`tableValues` contains `(2,0)`). -/
theorem table_sup_two : evalQ2 (2, 0) = 2 ∧ (2, 0) ∈ tableValues := by
  constructor
  · simp [evalQ2]
  · simp [tableValues]

/-- **`inf ρ = 0` on the table**: the value `0` is attained (`tableValues` contains `(0,0)`) and all
values are nonnegative. -/
theorem table_inf_zero : evalQ2 (0, 0) = 0 ∧ (0, 0) ∈ tableValues ∧
    ∀ x ∈ tableValues, 0 ≤ evalQ2 x := by
  refine ⟨by simp [evalQ2], by simp [tableValues], ?_⟩
  intro x hx
  exact (table_bounds x hx).1

/-- **P9.155, the summary**: the exact-zero criterion for `a + b√2` (`evalQ2_eq_zero_iff`) and for
`ρ` (`rho_eq_zero_iff`), and the nine-value table with `0 ≤ ρ ≤ 2`, `2` attained and `0` attained
(`table_bounds`, `table_sup_two`, `table_inf_zero`) — the exact arithmetic behind `sup ρ ≥ 2` and
the exact-zero witnesses. -/
theorem radon_nikodym_factor_summary :
    (∀ x : Q2, evalQ2 x = 0 ↔ x.1 = 0 ∧ x.2 = 0) ∧
      (∀ N M : ℤ, ∀ n : ℕ, rho N M n = 0 ↔ N = 0 ∧ M = 0) ∧
        (evalQ2 (2, 0) = 2 ∧ evalQ2 (0, 0) = 0) :=
  ⟨evalQ2_eq_zero_iff, rho_eq_zero_iff, table_sup_two.1, table_inf_zero.1⟩

end QuantumComplexityTheory.Shallow2DBoundary.RadonNikodymFactor
