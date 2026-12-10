/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.FrontierCeiling

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The direction of the tolerance: additive error at a fine scale is relative error

Source: `C1ENUMI3-P33.md`, §5.3 (inventory label P33-7, P9.131).

**The inclusion.** An additive error `δ` on an output of probability `p` is a relative error of `1 / 4` as soon
as `δ ≤ p / 4` (`add_succ_subset_rel_succ`): on such outputs every additive-`δ` approximation is a
relative-`1 / 4` approximation. Hence "no relative-`1 / 4` algorithm" implies "no additive-`δ` algorithm"
(`no_rel_imp_no_add`), and the converse fails (`not_converse`): the constant estimate `6 / 5` of the target `1`
has relative error `1 / 5 ≤ 1 / 4` but additive error `1 / 5`, not `1 / 8`.

**The scales** (`scales`). Krovi's additive hardness is at `δ = 2 ^ (-2n - 2)`; the additive error of the
consumer's side (Stockmeyer, `ε = 1 / 192`, `δ_S = 1 / 24`) is `2 ^ (-n - 3)`, which is the scale of `p / 4` for a
heavy output `p = 1 / (2N) = 2 ^ (-n - 1)`. The two differ by the factor `2 ^ (n - 1)`.

**Not formalised.** Whether a conversion from the additive hardness of Krovi to the relative hardness the
consumer needs exists: the source leaves it open.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ToleranceDirection

open scoped _root_.Matrix BigOperators
open C1enumiMonotonicity (RelSuccess)
open FrontierCeiling (AddSuccess)

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ### 1. The inclusion -/

omit [DecidableEq Ω] in
/-- **An additive error below a quarter of the target is a relative error of `1 / 4`.** -/
lemma add_succ_subset_rel_succ {f B : Ω → ℝ} {δ : ℝ} (hδ : ∀ β, δ ≤ f β / 4) :
    AddSuccess f δ B ⊆ RelSuccess f (1 / 4) B := by
  intro β hβ
  simp only [AddSuccess, Finset.mem_filter, Finset.mem_univ, true_and] at hβ
  simp only [RelSuccess, Finset.mem_filter, Finset.mem_univ, true_and]
  calc |B β - f β| ≤ δ := hβ
    _ ≤ f β / 4 := hδ β
    _ = (1 / 4) * f β := by ring

omit [DecidableEq Ω] in
/-- **No relative-`1 / 4` algorithm implies no additive-`δ` algorithm**, when `δ` is below a quarter of the
target everywhere. -/
theorem no_rel_imp_no_add {f : Ω → ℝ} {δ : ℝ} (hδ : ∀ β, δ ≤ f β / 4) (ℬ : Set (Ω → ℝ))
    (hrel : ∀ B ∈ ℬ, RelSuccess f (1 / 4) B ≠ Finset.univ) :
    ∀ B ∈ ℬ, AddSuccess f δ B ≠ Finset.univ := by
  intro B hB hadd
  refine hrel B hB (Finset.ext fun x => ?_)
  constructor
  · intro _
    exact Finset.mem_univ _
  · intro _
    refine add_succ_subset_rel_succ hδ ?_
    rw [hadd]
    exact Finset.mem_univ _

/-! ### 2. The converse fails -/

/-- The estimate `6 / 5` of the constant target `1` is a relative-`1 / 4` approximation but not an
additive-`1 / 8` one. -/
lemma sixth_fifths :
    RelSuccess (fun _ : Fin 1 => (1 : ℝ)) (1 / 4) (fun _ => 6 / 5) = Finset.univ ∧
      AddSuccess (fun _ : Fin 1 => (1 : ℝ)) (1 / 8) (fun _ => 6 / 5) = ∅ := by
  constructor
  · ext i
    fin_cases i
    simp only [RelSuccess, Finset.mem_filter, Finset.mem_univ, true_and]
    norm_num
  · ext i
    fin_cases i
    simp only [AddSuccess, Finset.mem_filter, Finset.mem_univ, true_and]
    norm_num

/-- **The converse fails**: "no additive-`δ` algorithm" does not imply "no relative-`1 / 4` algorithm". -/
theorem not_converse :
    ¬ (∀ (ℬ : Set (Fin 1 → ℝ)) (f : Fin 1 → ℝ) (δ : ℝ), (∀ B ∈ ℬ, AddSuccess f δ B ≠ Finset.univ) →
        ∀ B ∈ ℬ, RelSuccess f (1 / 4) B ≠ Finset.univ) := by
  intro h
  obtain ⟨h1, h2⟩ := sixth_fifths
  refine h {fun _ => 6 / 5} (fun _ => 1) (1 / 8) ?_ (fun _ => 6 / 5) (Set.mem_singleton _) ?_
  · intro B hB
    simp only [Set.mem_singleton_iff] at hB
    subst hB
    rw [h2]
    simp
  · exact h1

/-! ### 3. The scales -/

/-- **The scales.** For a heavy output `p = 1 / (2N)` with `N = 2 ^ n`, `p / 4 = 2 ^ (-n - 3)`: the additive
error of the consumer's side. Krovi's `δ = 2 ^ (-2n - 2)` is smaller by the factor `2 ^ (n - 1)`. -/
lemma scales (n : ℕ) :
    ((1 : ℝ) / (2 * (2 ^ n : ℝ)) / 4 = (2 : ℝ) ^ (-((n : ℤ) + 3))) ∧
      ((2 : ℝ) ^ (-((n : ℤ) + 3)) / (2 : ℝ) ^ (-(2 * (n : ℤ) + 2)) = (2 : ℝ) ^ ((n : ℤ) - 1)) := by
  constructor
  · have hpow : ((2 : ℝ) * (2 : ℝ) ^ n) * 4 = (2 : ℝ) ^ (n + 3) := by
      rw [show n + 3 = (n + 1) + 2 by omega, pow_add, pow_succ, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
      ring
    rw [zpow_neg, show ((n : ℤ) + 3) = ((n + 3 : ℕ) : ℤ) by rw [Nat.cast_add]; rfl, zpow_natCast, div_div,
      ← hpow, one_div]
  · rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    omega

end

end QuantumComplexityTheory.Shallow2DBoundary.ToleranceDirection
