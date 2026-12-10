/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ExactCompilation
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The Hamiltonian `H_ac` and its exact evolution

Source: `HARDCLASS-L7-P16.md`, eq. (10) and proposition P16-1 (inventory: P9.34).

**The Hamiltonian (`hac`).** For an interaction sublattice with edge set `E`,
`H_ac = (π/4) Σ_{e ∈ E} Z_u Z_v − (π/4) Σ_v deg(v) Z_v`, with `deg(v)` the degree of `v` in `E` (`degE`).
The edges with `δ_e = 0` of the source are simply not in `E`, and `deg_I(v)` is the degree inside `E`. This is
the reading under which the proposition holds; the source's own proof uses `Σ_e (b_u + b_v) = Σ_v deg_I(v) b_v`.

**The identity (`exp_hac`, P16-1).** As operators, `e^{-iH_ac} = e^{iπ|E|/4} ∏_{e ∈ E} CZ_e`. No Trotter error,
for every finite edge set (hence for every `I ⊂ L` and every `m`). The product of the `CZ` matrices is the
product along the list `E.toList`; `prod_CZmat` shows that it equals the diagonal matrix with the `CZ` phase,
so it does not depend on the order of the edges.

**How it is proved.**
* `H_ac` is diagonal (`hac_eq_diagonal`); on the basis state `x` its eigenvalue is
  `(π/4) Σ_e (z_u z_v − z_u − z_v)`, where `z` is the sign of the bit (`degE_sum`: the field is the sum of the
  signs at the endpoints of the edges).
* On one edge, `z_u z_v − z_u − z_v` is `3` when both bits are `1` and `-1` otherwise. So the phase of one
  edge is `e^{iπ/4}` times the sign of `CZ` on that edge (`exp_edge`).
* Multiplying over the edges gives the exponential of the diagonal matrix (`Matrix.exp_diagonal`).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.QacHamiltonian

open scoped _root_.Matrix BigOperators
open ExactCompilation (sgn prod_expI_eq)

noncomputable section

variable {n : ℕ}

/-- The phase of the global phase factor `e^{iπ|E|/4}`. -/
def acPhase (k : ℕ) : ℂ :=
  Complex.exp ((((Real.pi * (k : ℝ) / 4 : ℝ)) : ℂ) * Complex.I)

/-- The degree of the vertex `v` in the edge set `E`: the number of endpoints equal to `v`. -/
def degE (E : Finset (Fin n × Fin n)) (v : Fin n) : ℕ :=
  ∑ e ∈ E, ((if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0))

/-- The Pauli `Z` on the qubit `v`, as a matrix on the computational basis. -/
def Zmat (v : Fin n) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.diagonal fun x => (sgn (x v) : ℂ)

/-- The `CZ` gate on the edge `(u, v)`, as a matrix on the computational basis. -/
def CZmat (u v : Fin n) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.diagonal fun x => if x u = true ∧ x v = true then -1 else 1

/-- The Hamiltonian `H_ac` of eq. (10) of the source: the `ZZ` terms on the edges of `E` and the field
`−(π/4) Σ_v deg(v) Z_v`. -/
def hac (E : Finset (Fin n × Fin n)) : Matrix (BitString n) (BitString n) ℂ :=
  ∑ e ∈ E, ((Real.pi / 4 : ℝ) : ℂ) • (Zmat e.1 * Zmat e.2) -
    ∑ v, (((Real.pi / 4 : ℝ) * (degE E v : ℝ) : ℝ) : ℂ) • Zmat v

/-- The eigenvalue of `H_ac` on the basis state `x`. -/
def hacEigen (E : Finset (Fin n × Fin n)) (x : BitString n) : ℝ :=
  (Real.pi / 4) * (∑ e ∈ E, (sgn (x e.1) * sgn (x e.2) : ℝ) - ∑ v, degE E v * sgn (x v))

/-- The field is the sum over the edges of the signs at the two endpoints. -/
lemma degE_sum (E : Finset (Fin n × Fin n)) (g : Fin n → ℝ) :
    (∑ v, (degE E v : ℝ) * g v) = ∑ e ∈ E, (g e.1 + g e.2) := by
  unfold degE
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- The eigenvalue, edge by edge. -/
lemma hacEigen_eq (E : Finset (Fin n × Fin n)) (x : BitString n) :
    hacEigen E x =
      (Real.pi / 4) * ∑ e ∈ E, (sgn (x e.1) * sgn (x e.2) - (sgn (x e.1) + sgn (x e.2)) : ℝ) := by
  unfold hacEigen
  rw [degE_sum]
  congr 1
  rw [Finset.sum_sub_distrib]

/-- `H_ac` is diagonal, with the eigenvalues `hacEigen`. -/
lemma hac_eq_diagonal (E : Finset (Fin n × Fin n)) :
    hac E = Matrix.diagonal fun x => (hacEigen E x : ℂ) := by
  classical
  ext x y
  unfold hac
  rw [Matrix.sub_apply]
  have hZZ : ∀ e : Fin n × Fin n, (Zmat e.1 * Zmat e.2) x y =
      if x = y then ((sgn (x e.1) : ℝ) : ℂ) * ((sgn (x e.2) : ℝ) : ℂ) else 0 := by
    intro e
    rw [Zmat, Zmat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h
    have h1 : (∑ e ∈ E, ((Real.pi / 4 : ℝ) : ℂ) • (Zmat e.1 * Zmat e.2)) x x =
        ((∑ e ∈ E, (Real.pi / 4 * (sgn (x e.1) * sgn (x e.2)) : ℝ)) : ℂ) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hZZ, ite_true]
      push_cast
      exact Finset.sum_congr rfl (fun e _ => by ring)
    have h2 : (∑ v, (((Real.pi / 4 : ℝ) * (degE E v : ℝ) : ℝ) : ℂ) • Zmat v) x x =
        ((∑ v, (Real.pi / 4 * (degE E v * sgn (x v)) : ℝ)) : ℂ) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Zmat, Matrix.diagonal_apply,
        ite_true]
      push_cast
      exact Finset.sum_congr rfl (fun v _ => by ring)
    rw [h1, h2]
    simp only [Matrix.diagonal_apply, ite_true]
    unfold hacEigen
    have hreal : (∑ e ∈ E, (Real.pi / 4 * (sgn (x e.1) * sgn (x e.2)) : ℝ)) -
        ∑ v, (Real.pi / 4 * (degE E v * sgn (x v)) : ℝ) =
        (Real.pi / 4) * ((∑ e ∈ E, (sgn (x e.1) * sgn (x e.2) : ℝ)) - ∑ v, degE E v * sgn (x v)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
    exact_mod_cast hreal
  · simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Zmat, h]

/-! ### One edge -/

/-- The phase contributed by one edge: `e^{iπ/4}` times the sign of `CZ`. -/
lemma exp_edge (u v : Fin n) (x : BitString n) :
    Complex.exp ((((-(Real.pi / 4 : ℝ) *
      (sgn (x u) * sgn (x v) - (sgn (x u) + sgn (x v)) : ℝ) : ℝ)) : ℂ) * Complex.I) =
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * (if x u = true ∧ x v = true then -1 else 1) := by
  by_cases hu : x u = true
  · by_cases hv : x v = true
    · have hs : (sgn (x u) * sgn (x v) - (sgn (x u) + sgn (x v)) : ℝ) = 3 := by
        simp [sgn, hu, hv]
        norm_num
      have hcz : (if x u = true ∧ x v = true then (-1 : ℂ) else 1) = -1 := by simp [hu, hv]
      rw [hs, hcz]
      rw [show (((-(Real.pi / 4 : ℝ) * (3 : ℝ) : ℝ)) : ℂ) * Complex.I =
        ((Real.pi / 4 : ℝ) : ℂ) * Complex.I + -(Real.pi * Complex.I) from by
        push_cast
        ring]
      rw [Complex.exp_add, Complex.exp_neg_pi_mul_I]
    · have hs : (sgn (x u) * sgn (x v) - (sgn (x u) + sgn (x v)) : ℝ) = -1 := by
        simp [sgn, hu, hv]
      have hcz : (if x u = true ∧ x v = true then (-1 : ℂ) else 1) = 1 := by simp [hu, hv]
      rw [hs, hcz]
      have he : (-(Real.pi / 4 : ℝ) * (-1 : ℝ) : ℝ) = (Real.pi / 4 : ℝ) := by ring
      rw [he]
      ring
  · by_cases hv : x v = true
    · have hs : (sgn (x u) * sgn (x v) - (sgn (x u) + sgn (x v)) : ℝ) = -1 := by
        simp [sgn, hu, hv]
      have hcz : (if x u = true ∧ x v = true then (-1 : ℂ) else 1) = 1 := by simp [hu, hv]
      rw [hs, hcz]
      have he : (-(Real.pi / 4 : ℝ) * (-1 : ℝ) : ℝ) = (Real.pi / 4 : ℝ) := by ring
      rw [he]
      ring
    · have hs : (sgn (x u) * sgn (x v) - (sgn (x u) + sgn (x v)) : ℝ) = -1 := by
        simp [sgn, hu, hv]
      have hcz : (if x u = true ∧ x v = true then (-1 : ℂ) else 1) = 1 := by simp [hu, hv]
      rw [hs, hcz]
      have he : (-(Real.pi / 4 : ℝ) * (-1 : ℝ) : ℝ) = (Real.pi / 4 : ℝ) := by ring
      rw [he]
      ring

/-- The exponential of an eigenvalue, edge by edge. -/
lemma exp_hacEigen (E : Finset (Fin n × Fin n)) (x : BitString n) :
    Complex.exp (-(Complex.I : ℂ) * (hacEigen E x : ℂ)) = acPhase E.card * czPhase E x := by
  classical
  have hk : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) ^ (E.card : ℕ) = acPhase E.card := by
    unfold acPhase
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hprod : (∏ e ∈ E, Complex.exp ((((-(Real.pi / 4 : ℝ) *
        (sgn (x e.1) * sgn (x e.2) - (sgn (x e.1) + sgn (x e.2)) : ℝ) : ℝ)) : ℂ) * Complex.I)) =
      acPhase E.card * czPhase E x := by
    rw [Finset.prod_congr rfl (fun e _ => exp_edge e.1 e.2 x), Finset.prod_mul_distrib,
      Finset.prod_const, hk]
    unfold czPhase
    rfl
  have hexp : ∀ T : ℝ, -(Complex.I : ℂ) * (((Real.pi / 4 : ℝ) * T : ℝ) : ℂ) =
      (((-(Real.pi / 4 : ℝ) * T : ℝ)) : ℂ) * Complex.I := by
    intro T
    push_cast
    ring
  rw [hacEigen_eq, hexp, Finset.mul_sum, ← prod_expI_eq, hprod]

/-! ### The operator identity -/

/-- The product of the `CZ` matrices along a list of edges is the diagonal matrix with the product of the
`CZ` phases. -/
lemma prod_CZmat_list (l : List (Fin n × Fin n)) :
    (l.map (fun e => CZmat e.1 e.2)).prod =
      Matrix.diagonal fun x =>
        (l.map (fun e => if x e.1 = true ∧ x e.2 = true then (-1 : ℂ) else 1)).prod := by
  induction l with
  | nil => simp [CZmat]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, CZmat, Matrix.diagonal_mul_diagonal]

/-- The product of the `CZ` matrices on the edges of `E` (along the list `E.toList`) is the diagonal matrix
with the `CZ` phase; in particular it does not depend on the order of the edges. -/
lemma prod_CZmat (E : Finset (Fin n × Fin n)) :
    (E.toList.map (fun e => CZmat e.1 e.2)).prod = Matrix.diagonal (czPhase E) := by
  classical
  rw [prod_CZmat_list]
  refine congrArg Matrix.diagonal ?_
  funext x
  exact Finset.prod_map_toList E (fun e => if x e.1 = true ∧ x e.2 = true then (-1 : ℂ) else 1)

/-- **`P9.34` (P16-1): the exact operator identity.** As operators,
`e^{-iH_ac} = e^{iπ|E|/4} ∏_{e ∈ E} CZ_e`. -/
theorem exp_hac (E : Finset (Fin n × Fin n)) :
    NormedSpace.exp (-(Complex.I : ℂ) • hac E) = acPhase E.card • (E.toList.map (fun e => CZmat e.1 e.2)).prod := by
  classical
  rw [hac_eq_diagonal]
  have h1 : -(Complex.I : ℂ) • Matrix.diagonal (fun x => (hacEigen E x : ℂ)) =
      Matrix.diagonal (fun x => -(Complex.I : ℂ) * (hacEigen E x : ℂ)) := by
    ext x y
    simp [Matrix.diagonal_apply]
  rw [h1, Matrix.exp_diagonal, prod_CZmat]
  ext x y
  by_cases h : x = y
  · subst h
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, ite_true, Pi.coe_exp,
      ← Complex.exp_eq_exp_ℂ]
    exact exp_hacEigen E x
  · simp [Matrix.smul_apply, h]

/-- On states: the evolution multiplies each basis amplitude by `e^{iπ|E|/4}` times the `CZ` phase. -/
lemma mulVec_exp_hac (E : Finset (Fin n × Fin n)) (ψ : State n) (x : BitString n) :
    (NormedSpace.exp (-(Complex.I : ℂ) • hac E)).mulVec ψ x = acPhase E.card * czPhase E x * ψ x := by
  rw [exp_hac, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, prod_CZmat, Matrix.mulVec_diagonal, mul_assoc]

end

end QuantumComplexityTheory.Shallow2DBoundary.QacHamiltonian
