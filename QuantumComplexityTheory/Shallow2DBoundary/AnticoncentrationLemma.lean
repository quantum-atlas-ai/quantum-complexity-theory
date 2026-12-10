/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic

set_option autoImplicit false

/-!

# `L9.42`: `ℓ₁` closeness plus a relative approximation gives a good-set mass bound

This file formalizes the inventory row `L9.42` (source document `P19-1`, quoted
in `PAPER-STRUCTURED-v20.md` §9.25.2).  Let `p, p'` be real weight functions on
a finite type `α`, let `‖p - p'‖₁ ≤ ε` and let `p̃` be a relative `ν`
approximation of `p'`, i.e. `|p̃ x - p' x| ≤ ν * p' x`.  For `η > 0` put

  `goodSet p p' η = {x | |p' x - p x| ≤ η * p x}`.

The source lemma has two conclusions:

1. `p (goodSet p p' η) ≥ 1 - ε / η`, formalized as
   `one_sub_le_goodSet_mass`;
2. for `x ∈ goodSet p p' η`,
   `|p̃ x - p x| ≤ (η + ν * (1 + η)) * p x`,
   formalized as `abs_error_le_on_goodSet`.

`goodSet_quality_and_error` packages the two statements under one set of
hypotheses, matching the source notation.

Scope: only the two estimates of `L9.42`.  This file says nothing about the
combination `P9.43`, about `μ(S ∩ H)`, about `BPP^NP` machines, or about the
anti-concentration statements `T9.44`; it also does not attempt to sharpen the
constants `η` and `ν` discussed after the lemma in the source.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open Finset

open scoped BigOperators

noncomputable section

/-- **`L9.42`, the good set.**  `goodSet p p' η` is the set of outputs `x` on
which the pointwise deviation of `p'` from `p` is at most the relative
threshold `η p x`, i.e. `{x | |p' x - p x| ≤ η * p x}`. -/
def goodSet {α : Type*} [Fintype α] (p p' : α → ℝ) (η : ℝ) : Finset α :=
  Finset.univ.filter (fun x => |p' x - p x| ≤ η * p x)

/-- Membership in `goodSet p p' η` is the defining pointwise inequality. -/
theorem mem_goodSet_iff {α : Type*} [Fintype α] (p p' : α → ℝ) (η : ℝ) {x : α} :
    x ∈ goodSet p p' η ↔ |p' x - p x| ≤ η * p x := by
  classical
  simp [goodSet]

/-- **`L9.42`, first conclusion (complement form).**  If `p` is nonnegative,
`∑ p = 1`, `‖p - p'‖₁ ≤ ε` and `η > 0`, then the complement of the good set
carries `p`-mass at most `ε / η`.

This is the intermediate estimate `p(G_η^c) < ε/η` of the source proof, in the
non-strict form needed for the final mass bound.  It is an auxiliary statement:
`one_sub_le_goodSet_mass` is the conclusion stated in the source lemma. -/
theorem goodSet_compl_mass_le {α : Type*} [Fintype α] [DecidableEq α]
    {p p' : α → ℝ} {ε η : ℝ}
    (hl1 : ∑ x, |p' x - p x| ≤ ε) (hη : 0 < η) :
    ∑ x ∈ (goodSet p p' η)ᶜ, p x ≤ ε / η := by
  classical
  set G : Finset α := goodSet p p' η with hG
  -- On the complement, `η p x < |p' x - p x|`, hence `p x ≤ |p' x - p x| / η`.
  have hterm : ∀ x ∈ Gᶜ, p x ≤ |p' x - p x| / η := by
    intro x hx
    have hxG : x ∉ G := by simpa [Finset.mem_compl] using hx
    have hnot : ¬ |p' x - p x| ≤ η * p x := by
      simpa [hG, goodSet] using hxG
    have hlt : η * p x < |p' x - p x| := not_le.mp hnot
    refine (le_div_iff₀ hη).mpr ?_
    nlinarith [hlt]
  calc
    ∑ x ∈ Gᶜ, p x ≤ ∑ x ∈ Gᶜ, |p' x - p x| / η := sum_le_sum hterm
    _ = (∑ x ∈ Gᶜ, |p' x - p x|) / η := by rw [sum_div]
    _ ≤ (∑ x, |p' x - p x|) / η := by
          refine div_le_div_of_nonneg_right ?_ hη.le
          exact sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Gᶜ)
            (fun x _ _ => abs_nonneg (p' x - p x))
    _ ≤ ε / η := div_le_div_of_nonneg_right hl1 hη.le

/-- **`L9.42`, first conclusion.**  If `p` is nonnegative, `∑ p = 1`,
`‖p - p'‖₁ ≤ ε` and `η > 0`, then the good set carries `p`-mass at least
`1 - ε / η`:

  `1 - ε / η ≤ ∑ x ∈ goodSet p p' η, p x`.

The source proof bounds the complement mass by `ε / η` and uses `∑ p = 1`. -/
theorem one_sub_le_goodSet_mass {α : Type*} [Fintype α] [DecidableEq α]
    {p p' : α → ℝ} {ε η : ℝ}
    (_hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (hl1 : ∑ x, |p' x - p x| ≤ ε) (hη : 0 < η) :
    1 - ε / η ≤ ∑ x ∈ goodSet p p' η, p x := by
  classical
  have hcomp : ∑ x ∈ (goodSet p p' η)ᶜ, p x ≤ ε / η :=
    goodSet_compl_mass_le hl1 hη
  have hsplit : (∑ x ∈ goodSet p p' η, p x) + ∑ x ∈ (goodSet p p' η)ᶜ, p x = ∑ x, p x :=
    sum_add_sum_compl _ _
  linarith

/-- **`L9.42`, second conclusion.**  Suppose `q` (the source's `p̃`) is a
relative `ν` approximation of `p'` (that is, `|q x - p' x| ≤ ν * p' x` for
every `x`) with `ν ≥ 0`.  Then on the good set `goodSet p p' η` the deviation
of `q` from `p` is relatively bounded:

  `|p̃ x - p x| ≤ (η + ν * (1 + η)) * p x`.

The source proof is the triangle inequality
`|p̃ - p| ≤ |p̃ - p'| + |p' - p| ≤ ν p' + η p`, together with
`p' ≤ (1 + η) p` on the good set.  Nonnegativity of `p` is not needed: the
estimate is a consequence of `ν ≥ 0` and the two pointwise bounds. -/
theorem abs_error_le_on_goodSet {α : Type*} [Fintype α]
    {p p' q : α → ℝ} {η ν : ℝ}
    (hν : 0 ≤ ν) (hrel : ∀ x, |q x - p' x| ≤ ν * p' x)
    {x : α} (hx : x ∈ goodSet p p' η) :
    |q x - p x| ≤ (η + ν * (1 + η)) * p x := by
  classical
  have hx' : |p' x - p x| ≤ η * p x := mem_goodSet_iff p p' η |>.mp hx
  -- On the good set, `p' ≤ (1 + η) p`.
  have hpt : p' x ≤ (1 + η) * p x := by
    have h1 : p' x - p x ≤ |p' x - p x| := le_abs_self _
    nlinarith [hx', h1]
  -- Hence `ν p' ≤ ν (1 + η) p`.
  have hνp : ν * p' x ≤ ν * ((1 + η) * p x) :=
    mul_le_mul_of_nonneg_left hpt hν
  calc
    |q x - p x| ≤ |q x - p' x| + |p' x - p x| := abs_sub_le _ _ _
    _ ≤ ν * p' x + η * p x := add_le_add (hrel x) hx'
    _ ≤ (η + ν * (1 + η)) * p x := by nlinarith [hνp]

/-- **`L9.42`, packaged.**  Under the hypotheses of the source lemma — `p` is a
distribution (`0 ≤ p x`, `∑ p x = 1`), `‖p - p'‖₁ ≤ ε`, `η > 0`, and `q` (the
source's `p̃`) is a relative `ν` approximation of `p'` with `ν ≥ 0` — the good
set simultaneously carries `p`-mass at least `1 - ε / η` and satisfies the
relative error bound `|q x - p x| ≤ (η + ν * (1 + η)) * p x` on that set. -/
theorem goodSet_quality_and_error {α : Type*} [Fintype α] [DecidableEq α]
    {p p' q : α → ℝ} {ε η ν : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (hl1 : ∑ x, |p' x - p x| ≤ ε) (hη : 0 < η)
    (hν : 0 ≤ ν) (hrel : ∀ x, |q x - p' x| ≤ ν * p' x) :
    1 - ε / η ≤ ∑ x ∈ goodSet p p' η, p x ∧
      ∀ x ∈ goodSet p p' η, |q x - p x| ≤ (η + ν * (1 + η)) * p x :=
  ⟨one_sub_le_goodSet_mass hp hsum hl1 hη,
    fun _ hx => abs_error_le_on_goodSet hν hrel hx⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
