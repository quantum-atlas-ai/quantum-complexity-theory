import QuantumComplexityTheory.Shallow2DBoundary.BirkhoffH3
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!

# Birkhoff contraction along a finite family of positive matrices

`BirkhoffH3.lean` applies Birkhoff's contraction theorem to a **single**
strictly positive matrix `A` and derives the `A₀ ρ^l` shape of `(H3-unif)` for
the iterates `(A)^[l] u`, `(A)^[l] v`.

The source statement of proposition P9.49 of the shallow-2d paper is slightly
more general: at every step the update uses the matrix `N_j(x)` attached to the
**symbol** `x` observed at that step, so the iterated map is a composition of
possibly different positive matrices.  This module formalises that
"one matrix per step" abstraction: a finite sequence
`Ms : Fin L → Matrix ι ι ℝ` of strictly positive matrices, all with projective
diameter bounded by a common `Δmax`, together with the evolving vectors

```
evolve Ms u 0     = u
evolve Ms u (k+1) = mulVec (Ms k) (evolve Ms u k)   for k < L,
```

and it proves

* `evolve_hilbertDist_le`: the stepwise contraction
  ```
  hilbertDist (evolve Ms u k) (evolve Ms v k) ≤ ρ^k * hilbertDist u v,
  ρ = tanh (Δmax / 4),  for all k ≤ L;
  ```
* `evolve_dev_le`: the stepwise conditional-distribution deviation
  ```
  |beliefCond (Ms k) (evolve Ms u k) i c / beliefCond (Ms k) (evolve Ms v k) i c - 1|
    ≤ exp (2 * ρ^k * hilbertDist u v) - 1    for all k < L;
  ```
* `dev_le_A0_rho_pow`: the `A₀ ρ^k` form of `(H3-unif)`, with the elementary
  exponential estimate `exp x - 1 ≤ x * exp x` (`exp_sub_one_le_self_mul_exp`)
  supplying `A₀ = 2 d₀ exp (2 d₀)`, `d₀ = hilbertDist u v`, under `ρ ≤ 1`.

## Honesty boundary

This module is an **abstraction of the "one MPD tensor per symbol" reading of
the source statement**: the positive tensors `N_j(x)` of the source are
replaced by a bare finite family of strictly positive matrices, and the belief
vectors are abstract positive real vectors.  In particular

* nothing here is a concrete circuit family, MPD decomposition or symbol
  assignment;
* the transfer matrix / spectral gap hypotheses (H1), (H2) and the period-2
  block structure of the transfer matrix are **not** touched;
* the average version `(H3-avg)` is not treated, and neither are the complex
  Haar families `F3`/`B` on which `(H3-unif)` numerically fails;
* it does **not** claim that P9.49 is completely formalised.

See `BirkhoffSequence.README.md` for the precise statement of what is covered.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

namespace Birkhoff

/-! ## 1. The evolving vector along a finite matrix family -/

section Evolve

variable {ι : Type*} [Fintype ι]

/-- **Evolution along a finite family of matrices.**  `evolve Ms u 0 = u` and,
as long as the step index `k` is `< L`, the next vector is obtained by applying
`Ms k` with `mulVec`.  For `k ≥ L` the definition stops and returns `u`; every
statement below only refers to indices `k ≤ L`, so the fallback value is never
used.

The source paper writes the same object as a composition of the symbol matrices
`N_0(x_0) ⋯ N_{l-1}(x_{l-1})`; here the symbol sequence is folded into the
index `k` of the family. -/
def evolve {L : ℕ} (Ms : Fin L → Matrix ι ι ℝ) (u : ι → ℝ) : ℕ → ι → ℝ
  | 0 => u
  | k + 1 => if h : k < L then mulVec (Ms ⟨k, h⟩) (evolve Ms u k) else u

@[simp]
theorem evolve_zero {L : ℕ} (Ms : Fin L → Matrix ι ι ℝ) (u : ι → ℝ) :
    evolve Ms u 0 = u := rfl

/-- **Unfolding lemma.**  For a step index `k < L`, the evolution at `k + 1` is
the image of the evolution at `k` under the matrix `Ms k`. -/
theorem evolve_succ {L : ℕ} (Ms : Fin L → Matrix ι ι ℝ) (u : ι → ℝ) {k : ℕ}
    (hk : k < L) :
    evolve Ms u (k + 1) = mulVec (Ms ⟨k, hk⟩) (evolve Ms u k) := by
  rw [evolve]
  simp only [dite_eq_left hk]

end Evolve

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Positivity is preserved by the evolution.**  If all matrices of the family
are strictly positive and `u` is positive, then every `evolve Ms u k` is
positive.  The claim holds for all `k : ℕ`; for `k ≥ L` the fallback value is
`u` itself. -/
theorem evolve_pos {L : ℕ} (Ms : Fin L → Matrix ι ι ℝ)
    (hA : ∀ k, ∀ i j, 0 < Ms k i j) {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    ∀ k i, 0 < evolve Ms u k i := by
  intro k
  induction k with
  | zero => simpa using hu
  | succ n ih =>
      by_cases hn : n < L
      · rw [evolve_succ (Ms := Ms) (u := u) hn]
        exact fun i => mulVec_pos (hA ⟨n, hn⟩) ih i
      · rw [evolve]
        simp only [dite_eq_right hn]
        exact hu

/-! ## 2. Stepwise contraction -/

/-- **Stepwise Hilbert contraction along the family.**  If every `Ms k` is
strictly positive with `projDiam (Ms k) ≤ Δmax`, then after `k ≤ L` steps the
Hilbert distance of the two evolving vectors is at most `ρ^k * d₀` with
`ρ = tanh (Δmax / 4)` and `d₀ = hilbertDist u v`. -/
theorem evolve_hilbertDist_le {L : ℕ} (Ms : Fin L → Matrix ι ι ℝ)
    (hA : ∀ k, ∀ i j, 0 < Ms k i j) (Δmax : ℝ) (hΔ : ∀ k, projDiam (Ms k) ≤ Δmax)
    (u v : ι → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    ∀ k ≤ L,
      hilbertDist (evolve Ms u k) (evolve Ms v k) ≤
        (Real.tanh (Δmax / 4))^k * hilbertDist u v := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ n ih =>
      intro hk
      have hn : n < L := Nat.lt_of_succ_le hk
      have ihn := ih (Nat.le_of_succ_le hk)
      rw [evolve_succ (Ms := Ms) (u := u) hn, evolve_succ (Ms := Ms) (u := v) hn]
      have hposu := evolve_pos (Ms := Ms) hA hu n
      have hposv := evolve_pos (Ms := Ms) hA hv n
      have hcontr := birkhoff_contraction (Ms ⟨n, hn⟩) (hA ⟨n, hn⟩)
        (evolve Ms u n) (evolve Ms v n) hposu hposv
      have hΔ0 : 0 ≤ Δmax :=
        le_trans (projDiam_nonneg (hA ⟨n, hn⟩)) (hΔ ⟨n, hn⟩)
      have hρ0 : 0 ≤ Real.tanh (Δmax / 4) := tanh_nonneg (by linarith)
      have hmono : Real.tanh (projDiam (Ms ⟨n, hn⟩) / 4) ≤ Real.tanh (Δmax / 4) :=
        tanh_le_tanh (by linarith [hΔ ⟨n, hn⟩])
      have hstep :
          Real.tanh (projDiam (Ms ⟨n, hn⟩) / 4) *
              hilbertDist (evolve Ms u n) (evolve Ms v n) ≤
            Real.tanh (Δmax / 4) *
              ((Real.tanh (Δmax / 4))^n * hilbertDist u v) :=
        mul_le_mul hmono ihn (hilbertDist_nonneg hposu hposv) hρ0
      calc hilbertDist (mulVec (Ms ⟨n, hn⟩) (evolve Ms u n))
            (mulVec (Ms ⟨n, hn⟩) (evolve Ms v n))
          ≤ Real.tanh (projDiam (Ms ⟨n, hn⟩) / 4) *
              hilbertDist (evolve Ms u n) (evolve Ms v n) := hcontr
        _ ≤ Real.tanh (Δmax / 4) *
              ((Real.tanh (Δmax / 4))^n * hilbertDist u v) := hstep
        _ = (Real.tanh (Δmax / 4))^(n + 1) * hilbertDist u v := by
            rw [pow_succ]; ring

/-! ## 3. Stepwise conditional-distribution deviation -/

/-- **Stepwise deviation of the conditional distributions.**  At step `k < L`
the two conditional distributions obtained by updating `evolve Ms u k` and
`evolve Ms v k` with the *same* matrix `Ms k` differ multiplicatively by at most
`exp (2 * ρ^k * d₀) - 1`, with `ρ = tanh (Δmax / 4)` and `d₀ = hilbertDist u v`.

This is the `(H3-unif)` per-step form for a sequence of symbol matrices: the
bound depends on the step `k` only through `ρ^k`, and it is obtained by feeding
the contraction estimate `evolve_hilbertDist_le` into the single-matrix
deviation bound `dev_le_exp_two` of `BirkhoffH3.lean`. -/
theorem evolve_dev_le {L : ℕ} (Ms : Fin L → Matrix ι ι ℝ)
    (hA : ∀ k, ∀ i j, 0 < Ms k i j) (Δmax : ℝ) (hΔ : ∀ k, projDiam (Ms k) ≤ Δmax)
    (u v : ι → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    ∀ (k : ℕ) (hk : k < L) (i c : ι),
      |beliefCond (Ms ⟨k, hk⟩) (evolve Ms u k) i c /
          beliefCond (Ms ⟨k, hk⟩) (evolve Ms v k) i c - 1| ≤
        Real.exp (2 * (Real.tanh (Δmax / 4))^k * hilbertDist u v) - 1 := by
  intro k hk i c
  have hdev := dev_le_exp_two (Ms ⟨k, hk⟩) (hA ⟨k, hk⟩) Δmax (hΔ ⟨k, hk⟩)
    (evolve Ms u k) (evolve Ms v k)
    (evolve_pos (Ms := Ms) hA hu k) (evolve_pos (Ms := Ms) hA hv k) i c
  have hd := evolve_hilbertDist_le Ms hA Δmax hΔ u v hu hv k (le_of_lt hk)
  have hexp : Real.exp (2 * hilbertDist (evolve Ms u k) (evolve Ms v k)) ≤
      Real.exp (2 * (Real.tanh (Δmax / 4))^k * hilbertDist u v) :=
    Real.exp_le_exp.2 (by linarith)
  linarith

/-! ## 4. The elementary exponential estimate behind `A₀` -/

/-- **`exp x - 1 ≤ x * exp x` for `x ≥ 0`.**  This is the elementary inequality
`e^{2ε} - 1 ≤ 2 ε e^{2ε}` used in the source proof to read off the prefactor
`A₀` of `(H3-unif)`.  It follows from `1 + y ≤ exp y` at `y = -x`, multiplied
by `exp x > 0`. -/
theorem exp_sub_one_le_self_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have h1 : 1 - Real.exp (-x) ≤ x := by
    have h := Real.add_one_le_exp (-x)
    linarith
  have h2 : Real.exp x * (1 - Real.exp (-x)) ≤ Real.exp x * x :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos x))
  have h3 : Real.exp x * (1 - Real.exp (-x)) = Real.exp x - 1 := by
    have hmul : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add]
      simp
    nlinarith
  have h2' : Real.exp x - 1 ≤ Real.exp x * x := by
    rw [← h3]
    exact h2
  have hxexp : 0 ≤ x * Real.exp x := mul_nonneg hx (le_of_lt (Real.exp_pos x))
  linarith

/-! ## 5. The `A₀ ρ^k` form -/

/-- **`(H3-unif)` in `A₀ ρ^k` form for a matrix family.**  Under the additional
hypothesis `ρ = tanh (Δmax / 4) ≤ 1`, the stepwise deviation is bounded by the
explicit geometric majorant

```
A₀ * ρ^k,    A₀ = 2 d₀ exp (2 d₀),  d₀ = hilbertDist u v.
```

The proof combines `evolve_dev_le` with `exp_sub_one_le_self_mul_exp`, using
`ρ^k ≤ 1` and `d₀ ≥ 0` to compare the exponents `2 ρ^k d₀ ≤ 2 d₀`. -/
theorem dev_le_A0_rho_pow {L : ℕ} (Ms : Fin L → Matrix ι ι ℝ)
    (hA : ∀ k, ∀ i j, 0 < Ms k i j) (Δmax : ℝ) (hΔ : ∀ k, projDiam (Ms k) ≤ Δmax)
    (u v : ι → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hρ1 : Real.tanh (Δmax / 4) ≤ 1) :
    ∀ (k : ℕ) (hk : k < L) (i c : ι),
      |beliefCond (Ms ⟨k, hk⟩) (evolve Ms u k) i c /
          beliefCond (Ms ⟨k, hk⟩) (evolve Ms v k) i c - 1| ≤
        (2 * hilbertDist u v * Real.exp (2 * hilbertDist u v)) *
          (Real.tanh (Δmax / 4))^k := by
  intro k hk i c
  have hdev := evolve_dev_le Ms hA Δmax hΔ u v hu hv k hk i c
  have hd0 : 0 ≤ hilbertDist u v := hilbertDist_nonneg hu hv
  have hΔ0 : 0 ≤ Δmax := le_trans (projDiam_nonneg (hA ⟨k, hk⟩)) (hΔ ⟨k, hk⟩)
  have hρ0 : 0 ≤ Real.tanh (Δmax / 4) := tanh_nonneg (by linarith)
  have hρk : (Real.tanh (Δmax / 4))^k ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hkd : (Real.tanh (Δmax / 4))^k * hilbertDist u v ≤ hilbertDist u v :=
    mul_le_of_le_one_left hd0 hρk
  have hx0 : 0 ≤ 2 * (Real.tanh (Δmax / 4))^k * hilbertDist u v := by
    have := pow_nonneg hρ0 k
    linarith [mul_nonneg hd0 this]
  have hexp_le : Real.exp (2 * (Real.tanh (Δmax / 4))^k * hilbertDist u v) ≤
      Real.exp (2 * hilbertDist u v) :=
    Real.exp_le_exp.2 (by linarith)
  have hkey : Real.exp (2 * (Real.tanh (Δmax / 4))^k * hilbertDist u v) - 1 ≤
      (2 * (Real.tanh (Δmax / 4))^k * hilbertDist u v) *
        Real.exp (2 * (Real.tanh (Δmax / 4))^k * hilbertDist u v) :=
    exp_sub_one_le_self_mul_exp hx0
  have hstep :
      (2 * (Real.tanh (Δmax / 4))^k * hilbertDist u v) *
          Real.exp (2 * (Real.tanh (Δmax / 4))^k * hilbertDist u v) ≤
        (2 * hilbertDist u v * Real.exp (2 * hilbertDist u v)) *
          (Real.tanh (Δmax / 4))^k := by
    have h2 : (2 * (Real.tanh (Δmax / 4))^k * hilbertDist u v) *
          Real.exp (2 * (Real.tanh (Δmax / 4))^k * hilbertDist u v) ≤
        (2 * (Real.tanh (Δmax / 4))^k * hilbertDist u v) *
          Real.exp (2 * hilbertDist u v) :=
      mul_le_mul_of_nonneg_left hexp_le hx0
    have h3 : (2 * (Real.tanh (Δmax / 4))^k * hilbertDist u v) *
          Real.exp (2 * hilbertDist u v) =
        (2 * hilbertDist u v * Real.exp (2 * hilbertDist u v)) *
          (Real.tanh (Δmax / 4))^k := by ring
    linarith
  linarith

end Birkhoff

end

end QuantumComplexityTheory.Shallow2DBoundary
