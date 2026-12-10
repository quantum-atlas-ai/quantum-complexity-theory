module

public import QuantumComplexityTheory.EastTerminalGlassRelaxation.EastDual
public import Qatlib.Foundations.MatrixObserve.PowerObserve.MatrixPowerObservation
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix

open QuantumComplexityTheory.EastTerminalGlassRelaxation
open Qatlib.Foundations.MatrixObserve.PowerObserve

@[expose] public section

example (q : ℚ) (hq : q ≠ 0) :
    vacancy * duality q = duality q * (heatDefect q).transpose :=
  vacancy_mul_duality q hq

example (q : ℚ) (hq : q ≠ 0) :
    heatDefect q * duality q = duality q * vacancy :=
  heatDefect_mul_duality q hq

example {α : Type} [Fintype α] [DecidableEq α]
    (K R H : Matrix α α ℚ) (π : α → ℚ) (x : α) (m : ℕ)
    (hK : K * H = H * R.transpose) (hcol : ∀ i, H i x = 1)
    (hrow : π ᵥ* H = Pi.single x 1) :
    (π ᵥ* (K ^ m)) ⬝ᵥ (fun _ : α => 1) = (R ^ m) x x :=
  moment_eq_return K R H π x m hK hcol hrow

example (q : ℚ) : duality q 0 0 = 1 := rfl

example (m : ℕ) :
    ((Pi.single (0 : Fin 2) (1 : ℚ)) ᵥ* ((1 : Matrix (Fin 2) (Fin 2) ℚ) ^ m)) ⬝ᵥ
        (fun _ : Fin 2 => 1) = ((1 : Matrix (Fin 2) (Fin 2) ℚ) ^ m) 0 0 :=
  moment_eq_return 1 1 !![1, 0; 1, 0] (Pi.single 0 1) 0 m
    (by simp) (by intro i; fin_cases i <;> rfl) (by
      rw [Matrix.single_one_vecMul]
      funext i
      fin_cases i <;> simp [Matrix.row])

end
