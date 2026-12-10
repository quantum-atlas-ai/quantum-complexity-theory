/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CutRankGeneratorBound
import QuantumComplexityTheory.Shallow2DBoundary.DiagonalCPhase
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

/-!

# shallow-2d formalization: a counterexample to the literal rank formula of P9.93

Source: the research draft,
proposition P9.93 (inventory row `P9.93`, source doc P27-8), equation (9.59):

> **[Proposition] P9.93 (source doc P27-8; merge / collapse).** If every two-qubit
> gate of the circuit is diagonal in the computational basis (`CZ`, `CPhase`, …)
> and every one-qubit layer strictly between two two-qubit layers is the identity,
> then `|ψ⟩ = W_out D_E |φ⟩` with `W_out` and `|φ⟩` product, and
> `rank(B_S) = 2 ^ rk_{𝔽₂} Γ_E[S', S'ᶜ]`, **independent of all one-qubit gates**;
> it depends only on their support.

This file records a **counterexample to the literal formula** for general
`CPhase` angles.  It does **not** refute the `CZ` case, which is covered by
`T9.64` (`GraphStateRank.lean`, `FieldPhaseInvariance.lean`), and it does not
touch the rank-one criterion `P9.107` (`DiagonalCPhase.lean`).

## The example

Take `S = {u₀, u₁}`, `Sᶜ = {v₀, v₁}`, so the effective graph is the complete
bipartite graph `K_{2,2}` on the four crossing edges.  Give every crossing edge
the angle `π/2`.  The crossing phase matrix of `DiagonalCPhase.lean` is then
indexed by `x : S → Bool` (rows) and `y : Sᶜ → Bool` (columns), with entry

  `exp(i · (π/2) · (x₀y₀ + x₀y₁ + x₁y₀ + x₁y₁)) = i^((x₀+x₁)·(y₀+y₁))`.

`phaseK22` below is exactly this matrix, written with `Complex.I ^ (m * n)`.
Writing `s x = x₀ + x₁` for the number of `true` bits, the rows only depend on
`s x ∈ {0, 1, 2}`:

* `s = 0` gives the all-ones row;
* `s = 1` gives the row `(1, i, i, -1)` (columns of weights `0, 1, 1, 2`);
* `s = 2` gives the row `(1, -1, -1, 1)`.

The two rows with `s = 1` coincide, so the rank is at most three, and the `3 × 3`
minor on the rows and columns of weights `0, 1, 2` (i.e. `(x₀,x₁)` equal to
`(0,0)`, `(1,0)`, `(1,1)`) is `!![1, 1, 1; 1, i, -1; 1, -1, 1]`, whose
determinant is `-4 ≠ 0`; hence the rank is exactly three.  On the other hand
`Γ_E[S, Sᶜ] = !![1, 1; 1, 1]` has `𝔽₂`-rank one, so the formula predicts
`2 ^ 1 = 2 ≠ 3`.

## What is proved here

* `phaseK22` and `bitCount2` — the crossing phase matrix and the bit weight;
* `cphaseEdgeKernel_pi_div_two` and `phaseK22_eq_prod` — each entry is the product
  of the four crossing `CPhase (π/2)` phases `i^{x_u y_v}` of `DiagonalCPhase.lean`;
* `phaseK22_rank_le_three` — the rank is at most three (three distinct rows);
* `phaseK22_submatrix_eq_minor`, `k22Minor_det`, `k22Minor_rank`,
  `phaseK22_rank_ge_three` — the rank is at least three (a nonzero `3 × 3`
  minor);
* `rank_phaseK22 : phaseK22.rank = 3`;
* `k22Edges`, `k22Cut` — the `K_{2,2}` crossing graph `{u₀,u₁} | {v₀,v₁}`;
* `cutMat_k22Edges_k22Cut`, `graphCutRank_k22Edges`, `f2Rank_k22Edges` — the
  `𝔽₂` cut-rank is one;
* `two_pow_f2Rank_k22Edges` and `p9_93_rank_formula_fails` — the literal formula
  fails on this instance, since `3 ≠ 2 ^ 1`.

## Boundary

The input is a single accumulated phase diagonal on a fully supported product
state, as in `P9.107`; `DiagonalCPhase.lean` identifies such a cut matrix with
the crossing phase matrix up to nonzero row and column diagonals, so a rank-three
phase matrix gives a rank-three cut matrix.  The `CZ` case (phases `±1`) remains
covered by `T9.64`: there the entries are the character matrix of the `𝔽₂` group
and the rank formula holds.  The failure is caused precisely by the phase
`i = e^{iπ/2}`: the entries are no longer characters, so equal row weights no
longer force equal rows in the way the character argument needs.  Nothing here
claims that the merge/collapse step or the three gadget obstructions of P9.93 are
wrong, and no existing module is modified.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.CPhaseGateGraph

noncomputable section

open scoped Matrix BigOperators

/-! ## 1. The crossing phase matrix of `K_{2,2}` at angle `π/2` -/

/-- The number of `true` bits in a two-bit string, as a natural number.  This is
the `0/1` weight that appears in the phase `i^{s(x)s(y)}`. -/
def bitCount2 (x : Fin 2 → Bool) : ℕ := (x 0).toNat + (x 1).toNat

/-- **The crossing phase matrix of the `K_{2,2}` cut at angle `π/2`.**  Rows are
the assignments `x : {u₀,u₁} → Bool`, columns the assignments
`y : {v₀,v₁} → Bool`, and the entry is
`i^{(x₀+x₁)(y₀+y₁)} = exp(i(π/2)(x₀y₀ + x₀y₁ + x₁y₀ + x₁y₁))`, i.e. the product
of the four `CPhase (π/2)` phases over the crossing edges. -/
def phaseK22 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  fun x y => Complex.I ^ (bitCount2 x * bitCount2 y)

/-- The `CPhase` phase at angle `π/2` is `i`: `exp(iπ/2) = i`. -/
lemma exp_pi_div_two_mul_I :
    Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

/-- **One crossing edge at angle `π/2` carries the phase `i^{x y}`.**  This is the
one-edge kernel `cphaseEdgeKernel (π/2)` of `DiagonalCPhase.lean` at bits
`a, b ∈ {0,1}`, with `bitWeight a · bitWeight b = a · b`. -/
lemma cphaseEdgeKernel_pi_div_two (a b : Bool) :
    cphaseEdgeKernel (Real.pi / 2) a b = Complex.I ^ (a.toNat * b.toNat) := by
  unfold cphaseEdgeKernel
  have hkw : bitWeight a * bitWeight b = ((a.toNat * b.toNat : ℕ) : ℝ) := by
    cases a <;> cases b <;> simp [bitWeight]
  rw [hkw]
  rw [show (((Real.pi / 2 : ℝ) : ℂ)) * Complex.I * (((a.toNat * b.toNat : ℕ) : ℝ) : ℂ)
      = (((a.toNat * b.toNat : ℕ) : ℝ) : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by ring]
  have hcast : (((a.toNat * b.toNat : ℕ) : ℝ) : ℂ) = ((a.toNat * b.toNat : ℕ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.exp_nat_mul, exp_pi_div_two_mul_I]

/-- **The `K_{2,2}` entry is the product of the four crossing `CPhase (π/2)`
phases.**  This is the physical reading of `phaseK22`: the four crossing edges
`u₀v₀`, `u₀v₁`, `u₁v₀`, `u₁v₁` contribute `i^{x_u y_v}` each. -/
lemma phaseK22_eq_prod (x y : Fin 2 → Bool) :
    phaseK22 x y =
      cphaseEdgeKernel (Real.pi / 2) (x 0) (y 0) *
        cphaseEdgeKernel (Real.pi / 2) (x 0) (y 1) *
        cphaseEdgeKernel (Real.pi / 2) (x 1) (y 0) *
        cphaseEdgeKernel (Real.pi / 2) (x 1) (y 1) := by
  simp only [cphaseEdgeKernel_pi_div_two]
  simp only [phaseK22, bitCount2]
  rw [show ((x 0).toNat + (x 1).toNat) * ((y 0).toNat + (y 1).toNat) =
        (x 0).toNat * (y 0).toNat + (x 0).toNat * (y 1).toNat +
          (x 1).toNat * (y 0).toNat + (x 1).toNat * (y 1).toNat by ring,
    pow_add, pow_add, pow_add]

/-- The three selected rows/columns of weights `0`, `1`, `2`, concretely
`(false,false)`, `(true,false)`, `(true,true)`. -/
def k22Sel : Fin 3 → (Fin 2 → Bool)
  | 0 => ![false, false]
  | 1 => ![true, false]
  | 2 => ![true, true]

/-- The `3 × 3` minor matrix `!![1, 1, 1; 1, i, -1; 1, -1, 1]`. -/
def k22Minor : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 1, 1; 1, Complex.I, -1; 1, -1, 1]

/-- Left factor of the rank-three factorization: row `x` of weight `s(x)` and
column `k ∈ {0,1,2}` give `i^{s(x)·k}`. -/
def k22FactorL : Matrix (Fin 2 → Bool) (Fin 3) ℂ :=
  fun x k => Complex.I ^ (bitCount2 x * (k : ℕ))

/-- Right factor of the rank-three factorization: the `k`-th column is the
indicator of the columns of weight `k`. -/
def k22FactorR : Matrix (Fin 3) (Fin 2 → Bool) ℂ :=
  fun k y => if bitCount2 y = (k : ℕ) then (1 : ℂ) else 0

/-- The `K_{2,2}` phase matrix restricted to the three rows/columns of weights
`0, 1, 2` is the elementary minor `!![1, 1, 1; 1, i, -1; 1, -1, 1]`. -/
lemma phaseK22_submatrix_eq_minor :
    phaseK22.submatrix k22Sel k22Sel = k22Minor := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseK22, k22Sel, k22Minor, bitCount2]

/-- The minor has determinant `-4 ≠ 0`. -/
lemma k22Minor_det : k22Minor.det = (-4 : ℂ) := by
  rw [Matrix.det_fin_three]
  simp [k22Minor]
  ring

/-- The minor has full rank three. -/
lemma k22Minor_rank : k22Minor.rank = 3 := by
  have hdet : k22Minor.det ≠ 0 := by
    rw [k22Minor_det]
    norm_num
  simpa using Matrix.rank_of_det_ne_zero hdet

/-! ## 2. The rank of the phase matrix is three -/

/-- **Upper bound.**  The entry `i^{s(x)s(y)}` factors through the weight
`s(y) ∈ {0,1,2}`, so the matrix is a product of a `4 × 3` and a `3 × 4` matrix
and has rank at most three. -/
lemma phaseK22_rank_le_three : phaseK22.rank ≤ 3 := by
  have hfac : phaseK22 = k22FactorL * k22FactorR := by
    ext x y
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases g0 : y 0 <;> cases g1 : y 1 <;>
      simp [phaseK22, k22FactorL, k22FactorR, bitCount2, h0, h1, g0, g1]
  rw [hfac]
  calc (k22FactorL * k22FactorR).rank ≤ k22FactorL.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin 3) := Matrix.rank_le_card_width _
    _ = 3 := by simp

/-- **Lower bound.**  The `3 × 3` minor on the rows and columns of weights
`0`, `1`, `2` has determinant `-4`, so the rank is at least three. -/
lemma phaseK22_rank_ge_three : 3 ≤ phaseK22.rank := by
  have hle := Matrix.rank_submatrix_le phaseK22 k22Sel k22Sel
  rw [phaseK22_submatrix_eq_minor, k22Minor_rank] at hle
  exact hle

/-- **The `K_{2,2}` phase matrix has rank three** (not `2 ^ 1 = 2`). -/
theorem rank_phaseK22 : phaseK22.rank = 3 :=
  le_antisymm phaseK22_rank_le_three phaseK22_rank_ge_three

/-! ## 3. The `𝔽₂` cut-rank of `K_{2,2}` is one -/

/-- The four crossing edges `u₀v₀`, `u₀v₁`, `u₁v₀`, `u₁v₁` of `K_{2,2}` on the
vertex set `Fin 4`, with `u₀ = 0`, `u₁ = 1`, `v₀ = 2`, `v₁ = 3`. -/
def k22Edges : Finset (Fin 4 × Fin 4) :=
  {((0 : Fin 4), 2), ((0 : Fin 4), 3), ((1 : Fin 4), 2), ((1 : Fin 4), 3)}

/-- The cut `S = {u₀, u₁} = {0, 1}`; its complement is `{v₀, v₁} = {2, 3}`. -/
def k22Cut : Finset (Fin 4) := {0, 1}

/-- Every entry of the bipartite adjacency submatrix `Γ_E[S, Sᶜ]` is one: all four
crossing edges are present. -/
lemma cutMat_k22Edges_k22Cut :
    cutMat k22Edges k22Cut = fun _ _ => (1 : ZMod 2) := by
  ext u v
  have hu : (u : Fin 4) = 0 ∨ (u : Fin 4) = 1 := by
    simpa [k22Cut] using u.2
  have hv : (v : Fin 4) = 2 ∨ (v : Fin 4) = 3 := by
    have hmem : (v : Fin 4) ∉ k22Cut := Finset.mem_compl.mp v.2
    simp only [k22Cut, Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    have h0 : (v : Fin 4).val ≠ 0 := fun hv0 => hmem.1 (Fin.ext (by simpa using hv0))
    have h1 : (v : Fin 4).val ≠ 1 := fun hv1 => hmem.2 (Fin.ext (by simpa using hv1))
    have hlt : (v : Fin 4).val < 4 := (v : Fin 4).2
    have hval : (v : Fin 4).val = 2 ∨ (v : Fin 4).val = 3 := by omega
    rcases hval with hval | hval
    · exact Or.inl (Fin.ext hval)
    · exact Or.inr (Fin.ext hval)
  simp only [cutMat, GraphAdj]
  rcases hu with hu | hu <;> rcases hv with hv | hv <;>
    simp [k22Edges, hu, hv]

/-- The `K_{2,2}` cut matrix is nonzero. -/
lemma cutMat_k22Edges_k22Cut_ne_zero : cutMat k22Edges k22Cut ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h ⟨0, by simp [k22Cut]⟩) ⟨2, by simp [k22Cut]⟩
  simp [cutMat, GraphAdj, k22Edges] at h1

/-- **The graph cut-rank `ρ(S) = rk_{𝔽₂} Γ_E[S, Sᶜ]` of `K_{2,2}` is one.** -/
theorem graphCutRank_k22Edges : graphCutRank k22Edges k22Cut = 1 := by
  apply rank_eq_one_of_ne_zero_of_rank_le_one
  · exact cutMat_k22Edges_k22Cut_ne_zero
  · rw [cutMat_k22Edges_k22Cut]
    have hone : (fun _ _ => (1 : ZMod 2)) =
        Matrix.vecMulVec (fun _ : ↥k22Cut => (1 : ZMod 2))
          (fun _ : ↥k22Cutᶜ => (1 : ZMod 2)) := by
      ext i j
      simp [Matrix.vecMulVec]
    rw [hone]
    exact Matrix.rank_vecMulVec_le _ _

/-- **The `𝔽₂` rank `f2Rank` of the `K_{2,2}` cut is one.** -/
theorem f2Rank_k22Edges : f2Rank k22Edges k22Cut = 1 := by
  rw [f2Rank_eq_graphCutRank, graphCutRank_k22Edges]

/-- The formula's prediction on `K_{2,2}` is `2 ^ 1 = 2`. -/
theorem two_pow_f2Rank_k22Edges : 2 ^ f2Rank k22Edges k22Cut = 2 := by
  rw [f2Rank_k22Edges]
  norm_num

/-! ## 4. The literal rank formula fails -/

/-- **The literal rank formula of P9.93 fails.**  On the `K_{2,2}` cut with all
four crossing angles `π/2`, the phase-matrix rank is `3`, while
`2 ^ rk_{𝔽₂} Γ_E[S, Sᶜ] = 2 ^ 1 = 2`. -/
theorem p9_93_rank_formula_fails :
    phaseK22.rank ≠ 2 ^ f2Rank k22Edges k22Cut := by
  rw [rank_phaseK22, two_pow_f2Rank_k22Edges]
  norm_num

end

end QuantumComplexityTheory.Shallow2DBoundary.CPhaseGateGraph
