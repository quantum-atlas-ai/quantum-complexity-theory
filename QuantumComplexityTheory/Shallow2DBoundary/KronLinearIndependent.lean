import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.PSDPartialTrace

set_option autoImplicit false

/-!

# shallow-2d formalization: tensor products of independent families are independent

This module proves the linear-algebraic fact used to count dimensions in the
support inequality behind the rank-product statement tracked as `P9.143`: if
`u : ι → (ι' → ℂ)` and `v : κ → (κ' → ℂ)` are linearly independent families of
vectors, then the family of tensor vectors

`p ↦ kronVec (u p.1) (v p.2)`,  `p : ι × κ`,

is again linearly independent, where `kronVec a b = fun z => a z.1 * b z.2` is the
tensor vector introduced in `PSDPartialTrace.lean`.

The proof is elementary and does not build a basis of either factor. Grouping the
coefficients of a vanishing combination by the first index reduces it to
`∑ i, kronVec (u i) (W i) = 0`, where `W i = ∑ j, c (i, j) • v j`. Evaluating at a
fixed second-factor coordinate `y` gives `∑ i, (W i y) • u i = 0`, so
independence of `u` forces `W i y = 0` for every `y` and hence `W i = 0`; then
independence of `v` forces all coefficients `c (i, j)` to vanish.

Degenerate index types need no separate treatment: when `κ'` is empty the functions
`W i` are already zero, and when `ι'` is empty the family `u` can only be linearly
independent if `ι` is empty (so the product index type is empty as well). The
statements below hold for arbitrary `ι, κ, ι', κ'`.

* `kronVec_sum_smul`: `kronVec` is linear in its second argument, in the pointwise
  form `kronVec a (fun y => ∑ j, c j * vs j y) = ∑ j, c j • kronVec a (vs j)`.
* `eq_zero_of_sum_kronVec_eq_zero`: a vanishing sum `∑ i, kronVec (a i) (W i) = 0`
  of tensor vectors with `a` linearly independent has all `W i = 0`.
* `linearIndependent_kronVec`: the tensor family of two independent families is
  linearly independent.
* `finrank_span_kronVec`: the span of the tensor family has dimension
  `card ι * card κ`.
* `finrank_span_kronVec_le`: the corresponding upper bound.

This module is confined to the independence of the tensor family and its dimension
count. It proves no rank inequality, no support-dimension comparison, contains no
density operator, no bond cut `t_×`, and makes no claim that `P9.143` is complete.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

/-! ## Bilinearity of `kronVec` in the second argument -/

/-- **`kronVec` is linear in its second argument.** Written in pointwise form, so
that no module structure on `κ → ℂ` has to be unfolded by hand. -/
lemma kronVec_sum_smul {κ κ' ι' : Type*} [Fintype κ]
    (a : ι' → ℂ) (c : κ → ℂ) (vs : κ → (κ' → ℂ)) :
    kronVec a (fun y => ∑ j, c j * vs j y) = ∑ j, c j • kronVec a (vs j) := by
  funext z
  simp only [kronVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ## Extracting the coefficients -/

/-- **A vanishing sum of tensor vectors has vanishing second factors.** If the
family `a` is linearly independent and `∑ i, kronVec (a i) (W i) = 0`, then every
`W i` is zero.

Evaluating the sum at a fixed second-factor coordinate `y` produces the linear
combination `∑ i, (W i y) • a i = 0` of the independent family `a`, so each
coefficient `W i y` vanishes; since `y` is arbitrary, `W i = 0`. -/
lemma eq_zero_of_sum_kronVec_eq_zero
    {ι ι' κ' : Type*} [Fintype ι] {a : ι → (ι' → ℂ)} (ha : LinearIndependent ℂ a)
    {W : ι → (κ' → ℂ)} (h : ∑ i, kronVec (a i) (W i) = 0) :
    ∀ i, W i = 0 := by
  have ha' := (Fintype.linearIndependent_iff (R := ℂ) (v := a)).mp ha
  intro i
  funext y
  refine ha' (fun k => W k y) ?_ i
  funext x
  have hpt := congrFun h (x, y)
  simp only [Finset.sum_apply, Pi.zero_apply] at hpt ⊢
  calc ∑ k, ((W k y) • a k) x = ∑ k, a k x * W k y := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Pi.smul_apply, smul_eq_mul, mul_comm]
    _ = ∑ k, kronVec (a k) (W k) (x, y) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [kronVec]
    _ = 0 := hpt

/-! ## The main independence statement -/

/-- **The tensor family of two linearly independent families is linearly
independent.**

Given `hu : LinearIndependent ℂ u` and `hv : LinearIndependent ℂ v`, the family
`p ↦ kronVec (u p.1) (v p.2)` indexed by `ι × κ` is linearly independent.

For a vanishing combination `∑ p, c p • kronVec (u p.1) (v p.2) = 0`, regroup the
sum over the product index type and use linearity of `kronVec` in the second
argument to obtain `∑ i, kronVec (u i) (W i) = 0` with
`W i = ∑ j, c (i, j) • v j`. `eq_zero_of_sum_kronVec_eq_zero` gives `W i = 0` for
all `i`, and independence of `v` then gives `c (i, j) = 0`. -/
theorem linearIndependent_kronVec
    {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ]
    {u : ι → (ι' → ℂ)} {v : κ → (κ' → ℂ)}
    (hu : LinearIndependent ℂ u) (hv : LinearIndependent ℂ v) :
    LinearIndependent ℂ (fun p : ι × κ => kronVec (u p.1) (v p.2)) := by
  have hv' := (Fintype.linearIndependent_iff (R := ℂ) (v := v)).mp hv
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_prod_type] at hc
  have hW : ∀ i, (fun y => ∑ j, c (i, j) * v j y) = 0 := by
    refine eq_zero_of_sum_kronVec_eq_zero hu ?_
    calc ∑ i, kronVec (u i) (fun y => ∑ j, c (i, j) * v j y)
        = ∑ i, ∑ j, c (i, j) • kronVec (u i) (v j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact kronVec_sum_smul (u i) (fun j => c (i, j)) v
      _ = 0 := hc
  rintro ⟨i, j⟩
  refine hv' (fun k => c (i, k)) ?_ j
  funext y
  have hpt := congrFun (hW i) y
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hpt

/-! ## The dimension of the span -/

/-- **The span of the tensor family has dimension `card ι * card κ`.**

This is `finrank_span_eq_card` applied to `linearIndependent_kronVec`, together
with `Fintype.card_prod`. -/
theorem finrank_span_kronVec
    {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ]
    {u : ι → (ι' → ℂ)} {v : κ → (κ' → ℂ)}
    (hu : LinearIndependent ℂ u) (hv : LinearIndependent ℂ v) :
    Module.finrank ℂ
        (Submodule.span ℂ (Set.range (fun p : ι × κ => kronVec (u p.1) (v p.2))))
      = Fintype.card ι * Fintype.card κ := by
  rw [finrank_span_eq_card (linearIndependent_kronVec hu hv), Fintype.card_prod]

/-- **The dimension of the span is at most `card ι * card κ`.** -/
theorem finrank_span_kronVec_le
    {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ]
    {u : ι → (ι' → ℂ)} {v : κ → (κ' → ℂ)}
    (hu : LinearIndependent ℂ u) (hv : LinearIndependent ℂ v) :
    Module.finrank ℂ
        (Submodule.span ℂ (Set.range (fun p : ι × κ => kronVec (u p.1) (v p.2))))
      ≤ Fintype.card ι * Fintype.card κ :=
  le_of_eq (finrank_span_kronVec hu hv)

end QuantumComplexityTheory.Shallow2DBoundary
