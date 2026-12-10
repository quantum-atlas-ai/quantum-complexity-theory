/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.EvenRowPairAdditivity
import QuantumComplexityTheory.Shallow2DBoundary.DeltaStarGrid

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.78, the unconditional `O(n / l)` bound for `V_even`

Source: `DELTA2D-P25.md` §2.4 (theorem P25-3′). For the depth-3 `H,V,H` circuit with the
`V_even` layout, product input and a `W × H` grid,

  `δ_*(l) ≤ (H/2) (W/l + 6) log 16 = O(n/l)`.

The proof: the output distribution factorises over the `⌈H/2⌉` row-pair strips
(`T9.53`), the CMI is additive over them (`evenOutput_cmi_additive`), each strip
contributes at most `(W/l + 6) log 16` (interface counting `P9.76` + the distance–segment
lemma `P9.77`), and `δ_*` is a maximum over the candidate triples.

**What is formalised.**
* `gridStripFamily_card_le`: the row-pair strip family has at most `(H + 1) / 2` members
  (which equals `H / 2` for even `H`);
* `strip_bound_arith`: a strip whose interface cost is `2 k log 16` with `k ≤ W/(2l) + 3`
  contributes at most `(W/l + 6) log 16`;
* `deltaStar_even_le`: the assembly — if every strip has CMI at most `B` on every candidate
  triple, then `δ_*(l) ≤ ⌈H/2⌉ · B` for the `V_even` output distribution;
* `deltaStar_even_le_const`: the source's constant form, `δ_*(l) ≤ ⌈H/2⌉ (W/l + 6) log 16`,
  conditional on the per-strip interface bound.

**Not formalised.** The per-strip interface bound itself is a hypothesis `hB`: it combines
the rank bound of `P9.75` (bond `D = 16` for a `2 × W` strip) with the interface counting
of `P9.76`/`P9.97` and the distance–segment lemma `P9.77`; the bridge from the rank argument
to the classical CMI of the actual strip distribution is not built (as in `P9.76`). The
`l = 1` case of the source uses a different (looser) constant; the statement here is
uniform in `l` because `hB` is a hypothesis for every `l`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.EvenLinearInverseL

open QuantumComplexityTheory.Shallow2DBoundary
open scoped BigOperators
noncomputable section

/-! ## 1. The number of row-pair strips -/

/-- **The row-pair strip family has at most `(H + 1) / 2` members** (equal to `H / 2` when
`H` is even). -/
theorem gridStripFamily_card_le (W H : ℕ) : (gridStripFamily W H).card ≤ (H + 1) / 2 := by
  have h1 : (gridStripFamily W H).card ≤ (gridStripIndexSet W H).card := Finset.card_image_le
  have h2 : (gridStripIndexSet W H).card ≤ (H + 1) / 2 := by
    have hsub : gridStripIndexSet W H ⊆ Finset.range ((H + 1) / 2) := by
      intro j hj
      obtain ⟨q, rfl⟩ := mem_gridStripIndexSet.mp hj
      rw [Finset.mem_range]
      unfold gridStripOf
      by_cases hW : W = 0
      · subst hW
        exact absurd q.isLt (by simp)
      · have hW0 : 0 < W := Nat.pos_of_ne_zero hW
        have hq : q.val < W * H := q.isLt
        have hrow : q.val / W < H := by
          rw [Nat.div_lt_iff_lt_mul hW0]
          simp [Nat.mul_comm]
        have hle : H ≤ ((H + 1) / 2) * 2 := by omega
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
        exact lt_of_lt_of_le hrow hle
    exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_range _))
  exact h1.trans h2

/-! ## 2. The per-strip constant -/

/-- **A strip with interface cost `2 k log 16` and `k ≤ W/(2l) + 3` contributes at most
`(W/l + 6) log 16`.** This is the arithmetic of the interface counting: `2 (W/(2l) + 3) =
W/l + 6` up to the integer division. -/
theorem strip_bound_arith (W l k : ℕ) (hl : 0 < l) {I : ℝ}
    (hI : I ≤ 2 * (k : ℝ) * Real.log 16) (hk : k ≤ W / (2 * l) + 3) :
    I ≤ ((W : ℝ) / l + 6) * Real.log 16 := by
  have hlog : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  -- `2 * (W/(2l)) ≤ W/l` over the naturals
  have hdiv : 2 * (W / (2 * l)) ≤ W / l := by
    rw [Nat.le_div_iff_mul_le hl]
    calc 2 * (W / (2 * l)) * l = (W / (2 * l)) * (2 * l) := by ring
      _ ≤ W := Nat.div_mul_le_self W (2 * l)
  -- the same over the reals
  have hdivR : 2 * ((W / (2 * l) : ℕ) : ℝ) ≤ (W : ℝ) / l := by
    have h1 : ((2 * (W / (2 * l)) : ℕ) : ℝ) ≤ ((W / l : ℕ) : ℝ) := by exact_mod_cast hdiv
    have h2 : ((W / l : ℕ) : ℝ) ≤ (W : ℝ) / l := Nat.cast_div_le
    calc 2 * ((W / (2 * l) : ℕ) : ℝ) = ((2 * (W / (2 * l)) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((W / l : ℕ) : ℝ) := h1
      _ ≤ (W : ℝ) / l := h2
  -- `2 k ≤ W/l + 6`
  have hk' : 2 * (k : ℝ) ≤ (W : ℝ) / l + 6 := by
    have hk'' : (k : ℝ) ≤ ((W / (2 * l) : ℕ) : ℝ) + 3 := by
      have h3 : ((k : ℝ)) ≤ ((W / (2 * l) + 3 : ℕ) : ℝ) := by exact_mod_cast hk
      push_cast at h3
      linarith
    linarith
  calc I ≤ 2 * (k : ℝ) * Real.log 16 := hI
    _ = (2 * (k : ℝ)) * Real.log 16 := by ring
    _ ≤ ((W : ℝ) / l + 6) * Real.log 16 := mul_le_mul_of_nonneg_right hk' hlog

/-! ## 3. The assembly -/

variable {W H : ℕ}

/-- **P9.78, assembly form.** If every row-pair strip of the `V_even` output distribution has
CMI at most `B` on every candidate triple, then `δ_*(l) ≤ ⌈H/2⌉ · B`. -/
theorem deltaStar_even_le (l : ℕ) (L₁ L₂ L₃ L₄ : List (Gate (W * H)))
    (h₁ : IsOneQubitLayer L₁) (h₂ : IsOneQubitLayer L₂)
    (h₃ : IsOneQubitLayer L₃) (h₄ : IsOneQubitLayer L₄)
    (φ : (A : ↥(gridStripFamily W H)) → (↥(A : Finset (Fin (W * H))) → Bool) → ℂ)
    (hq : ∀ A : ↥(gridStripFamily W H),
      ∑ a : ↥(A : Finset (Fin (W * H))) → Bool,
        localProb φ (evenCircuit W H L₁ L₂ L₃ L₄) A a = 1)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (A : ↥(gridStripFamily W H)) (X Y Z : Finset (Fin (W * H))),
      IsDeltaCandidate (gridDist W H) l X Y Z →
      gCMI (localProb φ (evenCircuit W H L₁ L₂ L₃ L₄) A)
        (partIn (A : Finset (Fin (W * H))) X)
        (partIn (A : Finset (Fin (W * H))) Y)
        (partIn (A : Finset (Fin (W * H))) Z) ≤ B) :
    deltaStar
      (fun x : BitString (W * H) =>
        prob (applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄)
          (blockProduct (gridStripFamily W H) φ)) x)
      (gridDist W H) l ≤ ((H + 1) / 2 : ℕ) * B := by
  refine deltaStar_le_of_forall_le _ _ _ ?_ ?_
  · exact mul_nonneg (Nat.cast_nonneg _) hB0
  · intro X Y Z hcand
    rw [evenOutput_cmi_additive (W := W) (H := H) L₁ L₂ L₃ L₄ h₁ h₂ h₃ h₄ φ hq X Y Z]
    calc ∑ A : ↥(gridStripFamily W H),
          gCMI (localProb φ (evenCircuit W H L₁ L₂ L₃ L₄) A)
            (partIn (A : Finset (Fin (W * H))) X)
            (partIn (A : Finset (Fin (W * H))) Y)
            (partIn (A : Finset (Fin (W * H))) Z)
        ≤ ∑ _A : ↥(gridStripFamily W H), B :=
          Finset.sum_le_sum (fun A _ => hB A X Y Z hcand)
      _ = ((gridStripFamily W H).card : ℝ) * B := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      _ ≤ (((H + 1) / 2 : ℕ) : ℝ) * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB0
          exact_mod_cast gridStripFamily_card_le W H

/-- **P9.78, the source's constant form**: `δ_*(l) ≤ ⌈H/2⌉ (W/l + 6) log 16` for the `V_even`
output distribution, conditional on the per-strip interface bound. -/
theorem deltaStar_even_le_const (l : ℕ) (L₁ L₂ L₃ L₄ : List (Gate (W * H)))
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
        (partIn (A : Finset (Fin (W * H))) Z) ≤ ((W : ℝ) / l + 6) * Real.log 16) :
    deltaStar
      (fun x : BitString (W * H) =>
        prob (applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄)
          (blockProduct (gridStripFamily W H) φ)) x)
      (gridDist W H) l ≤ ((H + 1) / 2 : ℕ) * (((W : ℝ) / l + 6) * Real.log 16) := by
  refine deltaStar_even_le l L₁ L₂ L₃ L₄ h₁ h₂ h₃ h₄ φ hq ?_ hB
  have hlog : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hW : (0 : ℝ) ≤ (W : ℝ) / l := by positivity
  exact mul_nonneg (by linarith) hlog

end

end QuantumComplexityTheory.Shallow2DBoundary.EvenLinearInverseL
