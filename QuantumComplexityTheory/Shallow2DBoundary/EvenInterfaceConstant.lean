/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.EvenLinearInverseL
import QuantumComplexityTheory.Shallow2DBoundary.WidthAccounting

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.99, the improved `V_even` constant

Source: `DELTA2D-P25.md` §9.35.3 (theorem P9.99, source label P29-1). The interface counting of
`P9.76` pays `2 log D` per gap; the refinement of `P9.97` pays only one cut for an end gap, and the
width accounting of `P9.98` gives `2 g_int + g_end ≤ (W - 1)/l`. Together they improve the per-strip
constant from `(W/l + 6) log 16` to `((W - 1)/l) log 16`, hence

  `δ_*(l) ≤ ⌈H/2⌉ · ((W - 1)/l) log 16`     (for `l ≥ 2`),

which is `(H/2) ((W - 1)/l) log 16` in the source's form (equal for even `H`, where the number of
row-pair strips is `H/2`).

**What is formalised.**
* `strip_bound_improved`: if a strip's CMI is at most `(2 g_int + g_end) log 16` and the width
  accounting gives `2 g_int + g_end ≤ (W - 1)/l`, then the strip contributes at most
  `((W - 1)/l) log 16`;
* `improved_le_former`: the improved strip constant is at most the `P9.78` one, `(W/l + 6)`;
* `deltaStar_even_le_improved`: the assembly for `l ≥ 2`, by applying `deltaStar_even_le` with the
  improved per-strip bound;
* `deltaStar_even_le_one`: the `l = 1` case of the source, `δ_*(1) ≤ ⌈H/2⌉ 2 (W + 1) log 16`.

**Not formalised.** The per-strip improved bound is a hypothesis `hB` (as in `P9.78`): the bridge from
the rank argument of `P9.75` to the classical CMI of the actual `V_even` strip distribution is not
built. The composition `P9.97` + `P9.98` is recorded by `strip_bound_improved`; identifying the gaps
and the geometry for the actual strip is the checker's job.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.EvenInterfaceConstant

open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.EvenLinearInverseL
open scoped BigOperators
noncomputable section

/-- **The improved per-strip bound.** A strip whose CMI is at most `(2 g_int + g_end) log 16`, with the
width accounting `2 g_int + g_end ≤ (W - 1)/l`, contributes at most `((W - 1)/l) log 16`. -/
theorem strip_bound_improved {W l : ℕ} {gInt gEnd : ℕ} {I : ℝ}
    (hI : I ≤ (2 * (gInt : ℝ) + (gEnd : ℝ)) * Real.log 16)
    (hwidth : 2 * gInt + gEnd ≤ (W - 1) / l) :
    I ≤ (((W - 1 : ℕ) : ℝ) / l) * Real.log 16 := by
  have hlog : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hle : (2 * (gInt : ℝ) + (gEnd : ℝ)) ≤ (((W - 1) / l : ℕ) : ℝ) := by
    exact_mod_cast hwidth
  have hR : (((W - 1) / l : ℕ) : ℝ) ≤ ((W - 1 : ℕ) : ℝ) / l := Nat.cast_div_le
  exact le_trans hI (mul_le_mul_of_nonneg_right (le_trans hle hR) hlog)

/-- **The improved constant is no worse than the `P9.78` one**: `(W - 1)/l ≤ W/l + 6`. -/
theorem improved_le_former (W l : ℕ) :
    (((W - 1 : ℕ) : ℝ) / l) ≤ (W : ℝ) / l + 6 := by
  have hW : ((W - 1 : ℕ) : ℝ) ≤ (W : ℝ) := by
    exact_mod_cast Nat.sub_le W 1
  have : (((W - 1 : ℕ) : ℝ) / l) ≤ (W : ℝ) / l := by
    by_cases hl : l = 0
    · simp [hl]
    · have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero hl
      exact div_le_div_of_nonneg_right hW hl0.le
  linarith

variable {W H : ℕ}

/-- **P9.99, `l ≥ 2`**: the improved constant form, conditional on the per-strip improved interface
bound. -/
theorem deltaStar_even_le_improved (l : ℕ) (hl : 2 ≤ l) (L₁ L₂ L₃ L₄ : List (Gate (W * H)))
    (h₁ : IsOneQubitLayer L₁) (h₂ : IsOneQubitLayer L₂)
    (h₃ : IsOneQubitLayer L₃) (h₄ : IsOneQubitLayer L₄)
    (φ : (A : ↥(gridStripFamily W H)) → (↥(A : Finset (Fin (W * H))) → Bool) → ℂ)
    (hq : ∀ A : ↥(gridStripFamily W H),
      ∑ a : ↥(A : Finset (Fin (W * H))) → Bool,
        localProb φ (evenCircuit W H L₁ L₂ L₃ L₄) A a = 1)
    (hB : ∀ (A : ↥(gridStripFamily W H)) (X Y Z : Finset (Fin (W * H))),
      IsDeltaCandidate (gridDist W H) l X Y Z →
      gCMI (localProb φ (evenCircuit W H L₁ L₂ L₃ L₄) A)
        (partIn (A : Finset (Fin (W * H))) X)
        (partIn (A : Finset (Fin (W * H))) Y)
        (partIn (A : Finset (Fin (W * H))) Z) ≤ (((W - 1 : ℕ) : ℝ) / l) * Real.log 16) :
    deltaStar
      (fun x : BitString (W * H) =>
        prob (applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄)
          (blockProduct (gridStripFamily W H) φ)) x)
      (gridDist W H) l ≤ ((H + 1) / 2 : ℕ) * ((((W - 1 : ℕ) : ℝ) / l) * Real.log 16) := by
  refine deltaStar_even_le l L₁ L₂ L₃ L₄ h₁ h₂ h₃ h₄ φ hq ?_ hB
  have hlog : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hW1 : (0 : ℝ) ≤ ((W - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  exact mul_nonneg (div_nonneg hW1 hl0.le) hlog

/-- **P9.99, the `l = 1` case of the source**: `δ_*(1) ≤ ⌈H/2⌉ · 2 (W + 1) log 16`, conditional on the
trivial per-strip bound. -/
theorem deltaStar_even_le_one (L₁ L₂ L₃ L₄ : List (Gate (W * H)))
    (h₁ : IsOneQubitLayer L₁) (h₂ : IsOneQubitLayer L₂)
    (h₃ : IsOneQubitLayer L₃) (h₄ : IsOneQubitLayer L₄)
    (φ : (A : ↥(gridStripFamily W H)) → (↥(A : Finset (Fin (W * H))) → Bool) → ℂ)
    (hq : ∀ A : ↥(gridStripFamily W H),
      ∑ a : ↥(A : Finset (Fin (W * H))) → Bool,
        localProb φ (evenCircuit W H L₁ L₂ L₃ L₄) A a = 1)
    (hB : ∀ (A : ↥(gridStripFamily W H)) (X Y Z : Finset (Fin (W * H))),
      IsDeltaCandidate (gridDist W H) 1 X Y Z →
      gCMI (localProb φ (evenCircuit W H L₁ L₂ L₃ L₄) A)
        (partIn (A : Finset (Fin (W * H))) X)
        (partIn (A : Finset (Fin (W * H))) Y)
        (partIn (A : Finset (Fin (W * H))) Z) ≤ 2 * (((W : ℝ) + 1) * Real.log 16)) :
    deltaStar
      (fun x : BitString (W * H) =>
        prob (applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄)
          (blockProduct (gridStripFamily W H) φ)) x)
      (gridDist W H) 1 ≤ ((H + 1) / 2 : ℕ) * (2 * (((W : ℝ) + 1) * Real.log 16)) := by
  refine deltaStar_even_le 1 L₁ L₂ L₃ L₄ h₁ h₂ h₃ h₄ φ hq ?_ hB
  have hlog : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hW : (0 : ℝ) ≤ (W : ℝ) + 1 := by positivity
  nlinarith

end

end QuantumComplexityTheory.Shallow2DBoundary.EvenInterfaceConstant
