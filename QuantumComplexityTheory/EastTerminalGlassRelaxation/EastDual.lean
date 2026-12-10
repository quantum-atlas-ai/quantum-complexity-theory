module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!

Single-site East duality and the finite matrix-power observation identity.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumComplexityTheory.EastTerminalGlassRelaxation

open scoped Matrix

@[expose] public section

/-- Multiplication by the single-site vacancy indicator. -/
def vacancy : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 0, 1]

/-- Identity minus the single-site heat-bath update kernel. -/
def heatDefect (q : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![q, -q; -(1 - q), 1 - q]

/-- Single-site matrix that intertwines the vacancy and heat-bath operators. -/
def duality (q : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 1, 1 - 1 / q]

/-- Single-site vacancy multiplication exchanges with the transpose of the
heat-bath defect under the East duality matrix. -/
theorem vacancy_mul_duality (q : ℚ) (hq : q ≠ 0) :
    vacancy * duality q = duality q * (heatDefect q).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, vacancy, duality, heatDefect] <;>
    field_simp <;> ring

/-- Single-site heat-bath defect becomes dual vacancy multiplication. -/
theorem heatDefect_mul_duality (q : ℚ) (hq : q ≠ 0) :
    heatDefect q * duality q = duality q * vacancy := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, vacancy, duality, heatDefect] <;>
    field_simp <;> ring

end
end QuantumComplexityTheory.EastTerminalGlassRelaxation
