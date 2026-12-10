/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.SingleCrossingFormula

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# Angle and support are invisible: on a fixed support layer the rank-one predicate is constant

Source: `VALT-CLOSURE-P38.md`, §3.3, proposition P38-7 (inventory label P38-7).

**The claim of the source.** Fix a support layer: for `K_single`, the crossing matching `M`, the support
below and the pinning pattern `P_q = supp(u_{0,q} |0⟩) ⊆ {0,1}`. On the continuous angle parameters that
realise that support layer, `U ↦ [rank B_S(U) = 1]` is constant (independent of all continuous angles). In
particular any continuous, support-preserving encoding `x ↦ U(x)` makes the predicate constant on every
connected interval of the source parameter `x`. Corollary: a non-trivial real-analytic Ising value cannot be
encoded this way, because the indicator of a level set of such a function is not constant on an interval.

**What is formalised** (in the model of the item `P9.135`: one crossing `CZ` layer, given by a matching `M`,
on a product input whose one-qubit gates are absorbed into the local vectors `u`).
* `rank_eq_of_support_eq` : the rank of the cut matrix depends only on the support layer `(Pu u q)_q`: for two
  inputs with the same local supports the ranks are equal (both are `2 ^ freeCount`, and the free count only
  reads the sizes of the supports).
* `rank_one_iff_of_support_eq` : so `rank = 1` is the same for both — the predicate (3.2) is constant on a
  support layer.
* `constant_on_interval` : for a family `U : ℝ → …` that realises one support layer on an interval, the
  predicate is the same at every two points of the interval (no continuity is needed; the statement is
  stronger than the one of the source).
* `not_encodable` : if such a family realises `[Z = v]` through `rank = 1` on an interval, then `Z` is equal
  to `v` on the whole interval. So for a `Z` that is not constant on the interval the encoding is impossible;
  a non-constant real-analytic function is not constant on any interval (identity theorem, not formalised here).

**Not formalised.** The half of the source about `K_diag` (the rank `2 ^ ρ(S)` of the item P30-3, whose model
is not in the repository), the identity theorem for real-analytic functions, and the numerical shadow (E5).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.AngleInvisibility

open scoped _root_.Matrix BigOperators
open QuantumComplexityTheory.Shallow2DBoundary (Matching Pu cutMatrix applyCZLayer localProductState
  freeCount)

noncomputable section

variable {n : ℕ}

/-- **The rank depends only on the support layer.** Two product inputs whose local supports agree (`Pu u q =
Pu v q` for every qubit) and are nonempty give the same cut rank. -/
theorem rank_eq_of_support_eq (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (u v : Fin n → Bool → ℂ) (hu : ∀ q, (Pu u q).Nonempty) (hv : ∀ q, (Pu v q).Nonempty)
    (h : ∀ q, Pu u q = Pu v q) :
    (cutMatrix (applyCZLayer M (localProductState u)) S).rank =
      (cutMatrix (applyCZLayer M (localProductState v)) S).rank := by
  rw [rank_cutMatrix_applyCZLayer_localProduct_freeCount S M u hcross hmatch hu,
    rank_cutMatrix_applyCZLayer_localProduct_freeCount S M v hcross hmatch hv]
  congr 1
  unfold freeCount
  congr 1
  apply Finset.ext
  intro e
  simp only [Finset.mem_filter, h e.1, h e.2]

/-- **The predicate (3.2) is constant on a support layer**: `rank = 1` holds for one input iff it holds for
every input with the same local supports. -/
theorem rank_one_iff_of_support_eq (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (u v : Fin n → Bool → ℂ) (hu : ∀ q, (Pu u q).Nonempty) (hv : ∀ q, (Pu v q).Nonempty)
    (h : ∀ q, Pu u q = Pu v q) :
    (cutMatrix (applyCZLayer M (localProductState u)) S).rank = 1 ↔
      (cutMatrix (applyCZLayer M (localProductState v)) S).rank = 1 := by
  rw [rank_eq_of_support_eq S M hcross hmatch u v hu hv h]

/-- **The predicate is constant on an interval of the source parameter.** If the family `U x` of gates
realises one and the same support layer `P` at every point `x` of the open interval `(a, b)`, then `rank = 1`
holds at `x` iff it holds at `y`, for any two points of the interval. -/
theorem constant_on_interval (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (U : ℝ → Fin n → Bool → ℂ) (P : Fin n → Finset Bool) (hP : ∀ q, (P q).Nonempty)
    {a b : ℝ} (hI : ∀ x ∈ Set.Ioo a b, ∀ q, Pu (U x) q = P q) {x y : ℝ}
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    (cutMatrix (applyCZLayer M (localProductState (U x))) S).rank = 1 ↔
      (cutMatrix (applyCZLayer M (localProductState (U y))) S).rank = 1 := by
  have hn : ∀ z ∈ Set.Ioo a b, ∀ q, (Pu (U z) q).Nonempty := by
    intro z hz q
    rw [hI z hz q]
    exact hP q
  exact rank_one_iff_of_support_eq S M hcross hmatch _ _ (hn x hx) (hn y hy)
    (fun q => by rw [hI x hx q, hI y hy q])

/-- **A value that is not constant on the interval cannot be encoded.** If a family that realises one support
layer on `(a, b)` encodes `[Z = v]` through `rank = 1` on that interval, then `Z` is equal to `v` on the
whole interval; so when `Z` takes some other value at some point of the interval, no such encoding exists. -/
theorem not_encodable (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (U : ℝ → Fin n → Bool → ℂ) (P : Fin n → Finset Bool) (hP : ∀ q, (P q).Nonempty)
    {a b : ℝ} (hI : ∀ x ∈ Set.Ioo a b, ∀ q, Pu (U x) q = P q) (Z : ℝ → ℝ) (v : ℝ)
    {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) (hx₁ : x₁ ∈ Set.Ioo a b)
    (hx₀v : Z x₀ = v) (hx₁v : Z x₁ ≠ v) :
    ¬ ∀ x ∈ Set.Ioo a b,
      ((cutMatrix (applyCZLayer M (localProductState (U x))) S).rank = 1 ↔ Z x = v) := by
  intro henc
  have h₀ : (cutMatrix (applyCZLayer M (localProductState (U x₀))) S).rank = 1 :=
    (henc x₀ hx₀).mpr hx₀v
  have h₁ : Z x₁ = v := by
    have h : (cutMatrix (applyCZLayer M (localProductState (U x₁))) S).rank = 1 :=
      (constant_on_interval S M hcross hmatch U P hP hI hx₁ hx₀).mpr h₀
    exact (henc x₁ hx₁).mp h
  exact hx₁v h₁

end

end QuantumComplexityTheory.Shallow2DBoundary.AngleInvisibility
