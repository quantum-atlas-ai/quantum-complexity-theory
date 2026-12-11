/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CutMatrixEmbedding
import QuantumComplexityTheory.Shallow2DBoundary.RankOneMeasureZero
import QuantumComplexityTheory.Shallow2DBoundary.GraphState
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# Circuits over a commutative ring; the cut matrix as a polynomial family

The one-qubit gates and the `CZ` layers of the shallow-2d circuits act on amplitudes by sums and
products only, so the same formulas define their action on states whose amplitudes lie in any
commutative ring.  This module uses that to compute *symbolically*: the entries of the one-qubit gates
are polynomials in real parameters, the circuit is applied over the polynomial ring, and the cut matrix
of the output is a matrix of polynomials.  Applying a ring homomorphism commutes with the circuit
(`map_brickworkR`), so the family is sound: its value at a parameter point is the cut matrix of the
circuit with the gates evaluated at that point (`polyMat_cutFamily`).

Definitions: `applyOne` (`apply1q` of `Basic.lean` over a ring), `applyAllOnes` (one gate on each qubit
of a list), `applyCZLayerR` (`applyCZLayer` of `SingleCrossing.lean` over a ring), `brickworkR` (four
one-qubit layers `L₀ … L₃` and three `CZ` layers `E₀, E₁, E₂`, applied as
`L₃ · CZ(E₂) · L₂ · CZ(E₁) · L₁ · CZ(E₀) · L₀`), `initStateR`, `polyOutput`, `circuitAt`, `cutFamily`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.CircuitOverRing

open scoped BigOperators
open MvPolynomial
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.RankOneMeasureZero
open QuantumComplexityTheory.Shallow2DBoundary.CutMatrixEmbedding

noncomputable section

variable {n : ℕ} {R : Type*} [CommRing R]

/-- One-qubit gate at qubit `i`, over any commutative ring (the formula of `apply1q`). -/
def applyOne (i : Fin n) (U : Matrix (Fin 2) (Fin 2) R) (ψ : BitString n → R) : BitString n → R :=
  fun x => ∑ b : Bool, U (bitIdx (x i)) (bitIdx b) * ψ (Function.update x i b)

/-- One gate on each qubit of a list. -/
def applyAllOnes (l : List (Fin n)) (u : Fin n → Matrix (Fin 2) (Fin 2) R) (ψ : BitString n → R) :
    BitString n → R :=
  l.foldr (fun i acc => applyOne i (u i) acc) ψ

/-- The `CZ` layer on the edge set `E`, over any commutative ring (the formula of `applyCZLayer`). -/
def applyCZLayerR (E : Finset (Fin n × Fin n)) (ψ : BitString n → R) : BitString n → R :=
  fun x => (∏ e ∈ E, if x e.1 = true ∧ x e.2 = true then (-1 : R) else 1) * ψ x

/-- The initial state `|0⋯0⟩`. -/
def initStateR (n : ℕ) (R : Type*) [CommRing R] : BitString n → R :=
  fun x => if ∀ i, x i = false then 1 else 0

/-- The brickwork circuit with one-qubit layers `L₀ … L₃` and `CZ` layers `E₀, E₁, E₂`, applied as
`L₃ · CZ(E₂) · L₂ · CZ(E₁) · L₁ · CZ(E₀) · L₀`. -/
def brickworkR (u : Fin 4 → Fin n → Matrix (Fin 2) (Fin 2) R) (E : Fin 3 → Finset (Fin n × Fin n))
    (ψ : BitString n → R) : BitString n → R :=
  applyAllOnes (List.finRange n) (u 3)
    (applyCZLayerR (E 2) (applyAllOnes (List.finRange n) (u 2)
      (applyCZLayerR (E 1) (applyAllOnes (List.finRange n) (u 1)
        (applyCZLayerR (E 0) (applyAllOnes (List.finRange n) (u 0) ψ))))))

/-! ### Over `ℂ` these are the definitions of `Basic.lean` and `SingleCrossing.lean` -/

lemma applyOne_eq_apply1q (i : Fin n) (U : Matrix2) (ψ : State n) : applyOne i U ψ = apply1q U i ψ := rfl

lemma applyCZLayerR_eq (E : Finset (Fin n × Fin n)) (ψ : State n) :
    applyCZLayerR E ψ = applyCZLayer E ψ := rfl

/-! ### Ring homomorphisms commute with the circuit -/

section Map

variable {R S : Type*} [CommRing R] [CommRing S]

lemma map_applyOne (f : R →+* S) (i : Fin n) (U : Matrix (Fin 2) (Fin 2) R) (ψ : BitString n → R) :
    applyOne i (U.map f) (f ∘ ψ) = f ∘ applyOne i U ψ := by
  funext x
  simp only [applyOne, Function.comp_apply, Matrix.map_apply, map_sum, map_mul]

lemma map_applyAllOnes (f : R →+* S) (l : List (Fin n)) (u : Fin n → Matrix (Fin 2) (Fin 2) R)
    (ψ : BitString n → R) :
    applyAllOnes l (fun i => (u i).map f) (f ∘ ψ) = f ∘ applyAllOnes l u ψ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    show applyOne i ((u i).map f) (applyAllOnes l (fun i => (u i).map f) (f ∘ ψ))
      = f ∘ applyOne i (u i) (applyAllOnes l u ψ)
    rw [ih]
    exact map_applyOne f i (u i) (applyAllOnes l u ψ)

lemma map_applyCZLayerR (f : R →+* S) (E : Finset (Fin n × Fin n)) (ψ : BitString n → R) :
    applyCZLayerR E (f ∘ ψ) = f ∘ applyCZLayerR E ψ := by
  funext x
  simp only [applyCZLayerR, Function.comp_apply, map_mul]
  congr 1
  rw [map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  split_ifs <;> simp

lemma map_initStateR (f : R →+* S) : f ∘ initStateR n R = initStateR n S := by
  funext x
  simp only [initStateR, Function.comp_apply]
  split_ifs <;> simp

/-- **A ring homomorphism commutes with the brickwork circuit.** -/
lemma map_brickworkR (f : R →+* S) (u : Fin 4 → Fin n → Matrix (Fin 2) (Fin 2) R)
    (E : Fin 3 → Finset (Fin n × Fin n)) (ψ : BitString n → R) :
    brickworkR (fun k i => (u k i).map f) E (f ∘ ψ) = f ∘ brickworkR u E ψ := by
  funext x
  simp only [brickworkR]
  rw [map_applyAllOnes f, map_applyCZLayerR f, map_applyAllOnes f, map_applyCZLayerR f,
    map_applyAllOnes f, map_applyCZLayerR f, map_applyAllOnes f]

end Map

/-! ### The cut matrix of the output as a polynomial family -/

section Poly

variable {m : ℕ}

/-- The output of the symbolic brickwork circuit: the gate entries are polynomials in the parameters. -/
def polyOutput (u : Fin 4 → Fin n → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin m) ℂ))
    (E : Fin 3 → Finset (Fin n × Fin n)) : BitString n → MvPolynomial (Fin m) ℂ :=
  brickworkR u E (initStateR n (MvPolynomial (Fin m) ℂ))

/-- The circuit with its gate entries evaluated at the real parameter point `p`. -/
def circuitAt (p : Fin m → ℝ) (u : Fin 4 → Fin n → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin m) ℂ))
    (_E : Fin 3 → Finset (Fin n × Fin n)) : Fin 4 → Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  fun k i => (u k i).map (evalAt p)

/-- **Soundness.**  Evaluating the symbolic output at `p` gives the output of the evaluated circuit. -/
theorem evalAt_polyOutput (p : Fin m → ℝ) (u : Fin 4 → Fin n → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin m) ℂ))
    (E : Fin 3 → Finset (Fin n × Fin n)) (x : BitString n) :
    evalAt p (polyOutput u E x) = brickworkR (circuitAt p u E) E (initStateR n ℂ) x := by
  have key := map_brickworkR (f := MvPolynomial.eval fun i => (p i : ℂ)) u E
    (initStateR n (MvPolynomial (Fin m) ℂ))
  have hinit : (MvPolynomial.eval fun i => (p i : ℂ)) ∘ initStateR n (MvPolynomial (Fin m) ℂ)
      = initStateR n ℂ := map_initStateR _
  have hfun : (fun k i => ((u k i).map ⇑(MvPolynomial.eval fun i => (p i : ℂ)))) = circuitAt p u E := by
    funext k i
    rfl
  have hthis := congrFun key x
  rw [hinit, hfun] at hthis
  exact hthis.symm

/-- The cut matrix of the output of the symbolic circuit, a `2 ^ n × 2 ^ n` matrix of polynomials. -/
def cutFamily (u : Fin 4 → Fin n → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin m) ℂ))
    (E : Fin 3 → Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (MvPolynomial (Fin m) ℂ) :=
  fullCut (polyOutput u E) S

/-- **Soundness of the polynomial family.**  Its value at `p` is the full cut matrix of the circuit with
the gates evaluated at `p`. -/
theorem polyMat_cutFamily (p : Fin m → ℝ) (u : Fin 4 → Fin n → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin m) ℂ))
    (E : Fin 3 → Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    polyMat (cutFamily u E S) p = fullCut (brickworkR (circuitAt p u E) E (initStateR n ℂ)) S := by
  funext r c
  exact evalAt_polyOutput p u E _

/-- Its rank at `p` is the cut rank of the evaluated circuit. -/
theorem rank_polyMat_cutFamily (p : Fin m → ℝ)
    (u : Fin 4 → Fin n → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin m) ℂ))
    (E : Fin 3 → Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    (polyMat (cutFamily u E S) p).rank = cutRank (brickworkR (circuitAt p u E) E (initStateR n ℂ)) S := by
  rw [polyMat_cutFamily]
  exact rank_fullCut_state _ S

end Poly

end

end QuantumComplexityTheory.Shallow2DBoundary.CircuitOverRing
