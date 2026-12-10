module

public import Mathlib.Analysis.Normed.Ring.Basic

import Mathlib.Tactic.NoncommRing

public section

/-!

# Left-relative composition through the reference heat operator
-/

set_option autoImplicit false

namespace QuantumComplexityTheory.LCHSCommutatorScaling.GraphRemainderRelativeComposition

/-- The left-relative error of the three-factor loss construction is
controlled by the heat-weighted errors in its loss and rotation factors.
The only inverse norms in the bound are those of the left factor and of
the loss relative to the reference heat. -/
theorem norm_leftRelative_mul_three_le {A : Type*} [NormedRing A]
    (F S D Fi Si Di H Hi F' S' D' : A)
    (hS : S * Si = 1) (hD : D * Di = 1) (hHeat : Hi * H = 1) :
    ‖(F' * S' * D' - F * S * D) * (Di * Si * Fi)‖ ≤
      ‖F' - F‖ * ‖Fi‖ +
        ‖F'‖ * ((‖(S' - S) * Hi‖ + ‖S' * Hi‖ * ‖H * (D' * Di - 1) * Hi‖) *
          ‖H * Si‖) * ‖Fi‖ := by
  let W := (S' - S) * Hi + (S' * Hi) * (H * (D' * Di - 1) * Hi)
  have hcancel (X : A) : Hi * (H * X) = X := by
    rw [← mul_assoc, hHeat, one_mul]
  have hW : W * (H * Si) = (S' - S) * Si + S' * (D' * Di - 1) * Si := by
    simp only [W, add_mul, mul_assoc, hcancel]
  have hDi : D * (Di * (Si * Fi)) = Si * Fi := by rw [← mul_assoc, hD, one_mul]
  have hSi : S * (Si * Fi) = Fi := by rw [← mul_assoc, hS, one_mul]
  have heq : (F' * S' * D' - F * S * D) * (Di * Si * Fi) =
      (F' - F) * Fi + F' * (W * (H * Si)) * Fi := by
    rw [hW]
    simp only [add_mul, sub_mul, mul_assoc, hDi, hSi]
    noncomm_ring
  have hnorm : ‖W‖ ≤ ‖(S' - S) * Hi‖ + ‖S' * Hi‖ * ‖H * (D' * Di - 1) * Hi‖ :=
    (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _)
    (norm_mul_le_of_le (norm_mul_le_of_le le_rfl (norm_mul_le_of_le hnorm le_rfl)) le_rfl))

end QuantumComplexityTheory.LCHSCommutatorScaling.GraphRemainderRelativeComposition
