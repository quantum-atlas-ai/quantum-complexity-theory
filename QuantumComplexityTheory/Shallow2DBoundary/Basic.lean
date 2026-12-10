import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Frontier

/-!

# shallow-2d formalization: core definitions (phase 1a), circuits/MPS (phase 1b),
# and the first A-class lemmas (phase 2a)

Minimal finite-dimensional objects shared by the later phases, the gate / layer /
circuit and matrix-product-state carriers of phase 1b, and the two phase-2a
A-class lemmas (the rank-one support-rectangle lemma P34-1 and the triangle
inequality for the total-variation distance). Only these two items are claimed
here; the rest of the formalization inventory is untouched.

Modeling choices:
* `State n` is a complex amplitude function on `n`-bit strings.
* Gates act by explicit sums over `Bool`.
* The cut matrix uses `Matrix (S → Bool) ((Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) ℂ`.
* `tvd` is the total-variation distance on finite probability functions.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

abbrev BitString (n : ℕ) := Fin n → Bool
abbrev State (n : ℕ) := BitString n → ℂ
abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℂ

def bitIdx (b : Bool) : Fin 2 := if b then 1 else 0

/-- The zero bit is the first matrix index. -/
theorem bitIdx_false : bitIdx false = 0 := rfl

/-- The one bit is the second matrix index. -/
theorem bitIdx_true : bitIdx true = 1 := rfl

/-- Distinct bits have distinct matrix indices. -/
theorem bitIdx_injective : Function.Injective bitIdx := by
  intro a b h
  cases a <;> cases b <;> simp_all [bitIdx]

/-- Every matrix index represents a bit. -/
theorem bitIdx_surjective : Function.Surjective bitIdx := by
  intro i
  fin_cases i
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

noncomputable section

/-- Single-qubit gate applied at qubit `i`. -/
def apply1q {n : ℕ} (U : Matrix2) (i : Fin n) (ψ : State n) : State n :=
  fun x => ∑ b : Bool,
    U (bitIdx (x i)) (bitIdx b) * ψ (Function.update x i b)

/-- Controlled-Z phase on the edge `(i,j)`. -/
def applyCZ {n : ℕ} (i j : Fin n) (ψ : State n) : State n :=
  fun x => if x i = true ∧ x j = true then -ψ x else ψ x

lemma applyCZ_involutive {n : ℕ} (i j : Fin n) (ψ : State n) :
    applyCZ i j (applyCZ i j ψ) = ψ := by
  funext x
  unfold applyCZ
  by_cases h : x i = true ∧ x j = true <;> simp [h]

/-- Arbitrary-angle controlled phase on the edge `(i,j)`: the `|11⟩` component is
multiplied by the phase `e^{iθ}` and every other component is untouched. -/
def applyCPhase {n : ℕ} (i j : Fin n) (θ : ℝ) (ψ : State n) : State n :=
  fun x => if x i = true ∧ x j = true then Complex.exp ((θ : ℂ) * Complex.I) * ψ x else ψ x

/-- The controlling phase `e^{iθ}` has modulus one, hence squared norm one. -/
lemma normSq_exp_mul_I (θ : ℝ) : Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
  have hre : (((θ : ℂ) * Complex.I).re) = 0 := by simp
  rw [hre, Real.exp_zero, one_pow]

/-- **`CZ` is `CPhase` at angle `π`.** The arbitrary-angle gate family contains the
previous `CZ` constructor as the special case `θ = π`. -/
lemma applyCPhase_pi {n : ℕ} (i j : Fin n) (ψ : State n) :
    applyCPhase i j Real.pi ψ = applyCZ i j ψ := by
  funext x
  unfold applyCPhase applyCZ
  by_cases h : x i = true ∧ x j = true
  · rw [ite_eq_left h, ite_eq_left h, Complex.exp_pi_mul_I]
    ring
  · rw [ite_eq_right h, ite_eq_right h]

/-- Total-variation distance between two finite real functions. -/
def tvd {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2) * ∑ x, |p x - q x|

/-- A finite function has zero total-variation distance from itself. -/
theorem tvd_self {α : Type*} [Fintype α] (p : α → ℝ) : tvd p p = 0 := by
  simp [tvd]

lemma tvd_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) : 0 ≤ tvd p q := by
  unfold tvd
  positivity

lemma tvd_comm {α : Type*} [Fintype α] (p q : α → ℝ) : tvd p q = tvd q p := by
  unfold tvd
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [abs_sub_comm]

/-- Cut matrix across `S | Sᶜ`: rows are assignments on `S`, columns on `Sᶜ`. -/
def cutMatrix {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    Matrix (S → Bool) ((Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) ℂ :=
  fun a b => ψ (fun q =>
    if h : q ∈ S then a ⟨q, h⟩ else b ⟨q, by simp [Finset.mem_filter, h]⟩)

/-- Rank of the cut matrix over `ℂ`. -/
noncomputable def cutRank {n : ℕ} (ψ : State n) (S : Finset (Fin n)) : ℕ :=
  (cutMatrix ψ S).rank

/-- The state is a product state across the cut (rank-one cut matrix). -/
def IsRankOneCut {n : ℕ} (ψ : State n) (S : Finset (Fin n)) : Prop :=
  cutRank ψ S = 1

end

noncomputable section

open scoped ComplexConjugate Matrix

/-!
## Phase 1b: gates, layers, circuits, matrix product states

Syntactic carriers for the shallow-2d line together with a few elementary
invariance lemmas. This section does **not** state or claim any research result
of the shallow-2d line.
-/

/-- A single gate acting on `n` qubits: Hadamard, real `y`/`z` rotations,
controlled-`Z`, and the arbitrary-angle controlled phase `CPhase`.

`CPhase i j θ` is `diag(1,1,1,e^{iθ})` on the edge `(i,j)`, so `θ = π` is the
`CZ` gate (`applyCPhase_pi`). This is the gate family that T9.7 quantifies over
("arbitrary `CZ`/`CPhase` angle"). -/
inductive Gate (n : ℕ) where
  | H (i : Fin n) : Gate n
  | RY (i : Fin n) (θ : ℝ) : Gate n
  | RZ (i : Fin n) (φ : ℝ) : Gate n
  | CZ (i j : Fin n) : Gate n
  | CPhase (i j : Fin n) (θ : ℝ) : Gate n

/-- A layer is a finite list of gates. -/
def Layer (n : ℕ) := List (Gate n)

/-- A circuit is a finite list of layers. -/
def Circuit (n : ℕ) := List (Layer n)

/-- `2^{-1/2}` as a complex scalar. -/
def hadamardScale : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- Hadamard matrix `2^{-1/2} * [[1,1],[1,-1]]`. -/
def hadamard : Matrix2 :=
  fun a b => if a = 1 ∧ b = 1 then -hadamardScale else hadamardScale

/-- Rotation about the `y` axis by angle `θ`. -/
def ryMatrix (θ : ℝ) : Matrix2 :=
  fun a b =>
    if a = 0 ∧ b = 0 then (Real.cos (θ / 2) : ℂ)
    else if a = 0 ∧ b = 1 then (-(Real.sin (θ / 2)) : ℂ)
    else if a = 1 ∧ b = 0 then (Real.sin (θ / 2) : ℂ)
    else (Real.cos (θ / 2) : ℂ)

/-- Rotation about the `z` axis by angle `φ`. -/
def rzMatrix (φ : ℝ) : Matrix2 :=
  fun a b =>
    if a = b then
      if a = 0 then ((Real.cos (φ / 2) : ℂ) + (Real.sin (φ / 2) : ℂ) * Complex.I)
      else ((Real.cos (φ / 2) : ℂ) - (Real.sin (φ / 2) : ℂ) * Complex.I)
    else 0

/-- Apply a single gate to a state. -/
def applyGate {n : ℕ} : Gate n → State n → State n
  | Gate.H i, ψ => apply1q hadamard i ψ
  | Gate.RY i θ, ψ => apply1q (ryMatrix θ) i ψ
  | Gate.RZ i φ, ψ => apply1q (rzMatrix φ) i ψ
  | Gate.CZ i j, ψ => applyCZ i j ψ
  | Gate.CPhase i j θ, ψ => applyCPhase i j θ ψ

/-- Apply a layer right-to-left. -/
def applyLayer {n : ℕ} (L : Layer n) : State n → State n :=
  fun ψ => L.foldr (fun g acc => applyGate g acc) ψ

/-- Apply the tail of a layer before its head gate. -/
lemma applyLayer_cons {n : ℕ} (g : Gate n) (L : List (Gate n)) (ψ : State n) :
    applyLayer (g :: L) ψ = applyGate g (applyLayer L ψ) := rfl

/-- Apply a circuit layer by layer. -/
def applyCircuit {n : ℕ} (C : Circuit n) : State n → State n :=
  fun ψ => C.foldr (fun L acc => applyLayer L acc) ψ

/-- Apply the tail of a circuit before its head layer. -/
lemma applyCircuit_cons {n : ℕ} (L : Layer n) (C : List (Layer n)) (ψ : State n) :
    applyCircuit (L :: C) ψ = applyLayer L (applyCircuit C ψ) := rfl

/-- The layer with a Hadamard on every qubit. -/
def hadamardLayer (n : ℕ) : Layer n := (List.finRange n).map Gate.H

/-- The layer of controlled-`Z` gates on the given edges. -/
def czLayer {n : ℕ} (pairs : List (Fin n × Fin n)) : Layer n :=
  pairs.map (fun p => Gate.CZ p.1 p.2)

/-- The three-layer brickwork circuit `H -- CZ -- H`. -/
def brickworkHVH {n : ℕ} (pairs : List (Fin n × Fin n)) : Circuit n :=
  [hadamardLayer n, czLayer pairs, hadamardLayer n]

lemma brickworkHVH_length {n : ℕ} (pairs : List (Fin n × Fin n)) :
    (brickworkHVH pairs).length = 3 := rfl

/-- Open-boundary matrix product state with bond dimension `χ`; each site
carries one `χ × χ` matrix per computational-basis value. -/
structure MPS (n χ : ℕ) where
  left : Fin χ → ℂ
  right : Fin χ → ℂ
  tensor : Fin n → Bool → Matrix (Fin χ) (Fin χ) ℂ

/-- Scalar amplitude of an open-boundary MPS at a basis string. -/
def MPS.amplitude {n χ : ℕ} (m : MPS n χ) (x : BitString n) : ℂ :=
  ∑ b : Fin (n + 1) → Fin χ,
    m.left (b 0) * m.right (b ⟨n, Nat.lt_succ_self n⟩) *
      ∏ i : Fin n, m.tensor i (x i) (b i.castSucc) (b i.succ)

/-- The state has an MPS representation of bond dimension `χ`. -/
def HasBond {n : ℕ} (ψ : State n) (χ : ℕ) : Prop :=
  ∃ m : MPS n χ, ψ = m.amplitude

/-- Squared Euclidean norm `∑ x, |ψ x|²` of a state. -/
def normSq {n : ℕ} (ψ : State n) : ℝ := ∑ x, Complex.normSq (ψ x)

/-- Computational-basis weight, equal to the outcome probability for a normalized state. -/
def prob {n : ℕ} (ψ : State n) (x : BitString n) : ℝ := Complex.normSq (ψ x)

lemma normSq_applyCZ {n : ℕ} (i j : Fin n) (ψ : State n) :
    normSq (applyCZ i j ψ) = normSq ψ := by
  unfold normSq
  apply Finset.sum_congr rfl
  intro x _
  unfold applyCZ
  by_cases h : x i = true ∧ x j = true <;> simp [h, Complex.normSq_neg]

/-- `CPhase` preserves the squared norm: the phase `e^{iθ}` has squared norm one. -/
lemma normSq_applyCPhase {n : ℕ} (i j : Fin n) (θ : ℝ) (ψ : State n) :
    normSq (applyCPhase i j θ ψ) = normSq ψ := by
  unfold normSq
  apply Finset.sum_congr rfl
  intro x _
  unfold applyCPhase
  by_cases h : x i = true ∧ x j = true <;>
    simp [h, Complex.normSq_mul, normSq_exp_mul_I]

/-! ### Hadamard norm preservation -/

lemma sq_inv_sqrt_two : ((Real.sqrt 2)⁻¹) * ((Real.sqrt 2)⁻¹) = (1 / 2 : ℝ) := by
  rw [← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma normSq_hadamardScale : Complex.normSq hadamardScale = (1 / 2 : ℝ) := by
  unfold hadamardScale
  rw [Complex.normSq_ofReal]
  exact sq_inv_sqrt_two

lemma normSq_pair_add_sub (z w : ℂ) :
    Complex.normSq (hadamardScale * (z + w)) +
        Complex.normSq (hadamardScale * (z - w)) =
      Complex.normSq z + Complex.normSq w := by
  rw [Complex.normSq_mul, Complex.normSq_mul, normSq_hadamardScale]
  rw [Complex.normSq_add, Complex.normSq_sub]
  ring

/-- Reindexing a sum over bit strings by the involution that sets coordinate
`i` to `true`; the left side of the pair is the representative with `x i = false`. -/
lemma sum_filter_false_update {n : ℕ} (i : Fin n) (f : BitString n → ℝ) :
    (∑ x : BitString n, f x) =
      ∑ x ∈ Finset.univ.filter (fun x : BitString n => x i = false),
        (f x + f (Function.update x i true)) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun x : BitString n => x i = true) (f := f)]
  have hnot : (Finset.univ.filter (fun x : BitString n => ¬ x i = true)) =
      Finset.univ.filter (fun x : BitString n => x i = false) := by
    apply Finset.filter_congr
    intro x _
    cases h : x i <;> simp
  have hshift : (∑ x ∈ Finset.univ.filter (fun x : BitString n => x i = false),
        f (Function.update x i true)) =
      ∑ x ∈ Finset.univ.filter (fun x : BitString n => x i = true), f x := by
    refine Finset.sum_nbij' (fun x => Function.update x i true)
      (fun y => Function.update y i false) ?_ ?_ ?_ ?_ ?_
    · intro x _
      simp
    · intro y _
      simp
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Function.update_idem, Function.update_eq_self_iff]
      exact hx.symm
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [Function.update_idem, Function.update_eq_self_iff]
      exact hy.symm
    · intro x _
      rfl
  rw [hnot, Finset.sum_add_distrib, hshift, add_comm]

lemma apply1q_hadamard_of_false {n : ℕ} (i : Fin n) (ψ : State n) {x : BitString n}
    (hx : x i = false) :
    apply1q hadamard i ψ x =
      hadamardScale * (ψ x + ψ (Function.update x i true)) := by
  have hux : Function.update x i false = x := Function.update_eq_self_iff.mpr hx.symm
  unfold apply1q
  rw [Fintype.sum_bool]
  simp [hadamard, bitIdx, hx, hux]
  ring

lemma apply1q_hadamard_of_true {n : ℕ} (i : Fin n) (ψ : State n) {x : BitString n}
    (hx : x i = true) :
    apply1q hadamard i ψ x =
      hadamardScale * (ψ (Function.update x i false) - ψ x) := by
  have hux : Function.update x i true = x := Function.update_eq_self_iff.mpr hx.symm
  unfold apply1q
  rw [Fintype.sum_bool]
  simp [hadamard, bitIdx, hx, hux]
  ring

/-- The Hadamard gate preserves the squared norm. -/
lemma normSq_apply1q_hadamard {n : ℕ} (i : Fin n) (ψ : State n) :
    normSq (apply1q hadamard i ψ) = normSq ψ := by
  classical
  unfold normSq
  conv_lhs =>
    rw [sum_filter_false_update i (fun x => Complex.normSq (apply1q hadamard i ψ x))]
  conv_rhs =>
    rw [sum_filter_false_update i (fun x => Complex.normSq (ψ x))]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rw [apply1q_hadamard_of_false i ψ hx]
  have hy : (Function.update x i true) i = true := by simp
  rw [apply1q_hadamard_of_true i ψ hy]
  have hux : Function.update (Function.update x i true) i false = x := by
    rw [Function.update_idem, Function.update_eq_self_iff]
    exact hx.symm
  rw [hux]
  exact normSq_pair_add_sub (ψ x) (ψ (Function.update x i true))

/-! ### Single-qubit slices and norm preservation -/

/-- A bit string with its distinguished bit fixed to zero. -/
abbrev BitStringOff {n : ℕ} (i : Fin n) := {x : BitString n // x i = false}

/-- Extract a bit and zero that coordinate in the remaining string. -/
def splitBit {n : ℕ} (i : Fin n) (x : BitString n) : Bool × BitStringOff i :=
  (x i, ⟨Function.update x i false, by simp⟩)

/-- Restore the distinguished bit to a zeroed string. -/
def joinBit {n : ℕ} (i : Fin n) (p : Bool × BitStringOff i) : BitString n :=
  Function.update p.2.1 i p.1

/-- Restoring an extracted bit recovers the original string. -/
theorem joinBit_splitBit {n : ℕ} (i : Fin n) (x : BitString n) :
    joinBit i (splitBit i x) = x := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [joinBit, splitBit]
  · simp [joinBit, splitBit, Function.update_of_ne hj]

/-- Extracting a restored bit recovers its value and zeroed string. -/
theorem splitBit_joinBit {n : ℕ} (i : Fin n) (p : Bool × BitStringOff i) :
    splitBit i (joinBit i p) = p := by
  obtain ⟨b, ⟨r, hr⟩⟩ := p
  simp only [splitBit, joinBit, Prod.mk.injEq]
  constructor
  · simp
  · apply Subtype.ext
    funext j
    by_cases hj : j = i
    · subst hj
      simp [hr]
    · simp [Function.update_of_ne hj]

/-- A bit string is equivalent to a value of one bit and a zeroed string. -/
def bitEquiv {n : ℕ} (i : Fin n) : BitString n ≃ Bool × BitStringOff i where
  toFun := splitBit i
  invFun := joinBit i
  left_inv := joinBit_splitBit i
  right_inv := splitBit_joinBit i

/-- The dot product with a conjugate equals the sum of squared norms. -/
theorem dotProduct_star_eq_sum_normSq {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    z ⬝ᵥ star z = ∑ i, (Complex.normSq (z i) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  change z i * conj (z i) = (Complex.normSq (z i) : ℂ)
  rw [Complex.mul_conj]

/-- A complex matrix with orthonormal columns preserves the sum of squared norms. -/
theorem sum_normSq_mulVec_of_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : Uᴴ * U = 1) (v : n → ℂ) :
    ∑ i, Complex.normSq ((U *ᵥ v) i) = ∑ i, Complex.normSq (v i) := by
  have hdot : (U *ᵥ v) ⬝ᵥ star (U *ᵥ v) = v ⬝ᵥ star v := by
    calc
      (U *ᵥ v) ⬝ᵥ star (U *ᵥ v)
          = star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) := dotProduct_comm _ _
      _ = (star v ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ v) := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ v)) :=
            (Matrix.dotProduct_mulVec (star v) Uᴴ (U *ᵥ v)).symm
      _ = star v ⬝ᵥ ((Uᴴ * U) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ v := by rw [hU, Matrix.one_mulVec]
      _ = v ⬝ᵥ star v := dotProduct_comm _ _
  rw [dotProduct_star_eq_sum_normSq, dotProduct_star_eq_sum_normSq] at hdot
  have hcast : ((∑ i, Complex.normSq ((U *ᵥ v) i) : ℝ) : ℂ)
      = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
    push_cast
    exact hdot
  exact Complex.ofReal_inj.mp hcast

/-- Applying a single-qubit gate leaves the other coordinates fixed. -/
theorem apply1q_joinBit {n : ℕ} (U : Matrix2) (i : Fin n) (ψ : State n)
    (p : Bool × BitStringOff i) :
    apply1q U i ψ (joinBit i p) =
      ∑ b : Bool, U (bitIdx p.1) (bitIdx b) * ψ (joinBit i (b, p.2)) := by
  obtain ⟨b, ⟨r, _hr⟩⟩ := p
  simp only [apply1q, joinBit]
  simp [Function.update_idem]

/-- A unitary on any single qubit preserves the squared norm of the full state. -/
theorem normSq_apply1q_of_unitary {n : ℕ} (U : Matrix2) (hU : Uᴴ * U = 1)
    (i : Fin n) (ψ : State n) : normSq (apply1q U i ψ) = normSq ψ := by
  let Ub : Matrix Bool Bool ℂ := fun b b' => U (bitIdx b) (bitIdx b')
  have hUb : Ubᴴ * Ub = 1 := by
    ext b b'
    have h := congrFun (congrFun hU (bitIdx b)) (bitIdx b')
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    have hsum : (∑ k : Bool, star (Ub k b) * Ub k b')
        = ∑ k : Fin 2, star (U k (bitIdx b)) * U k (bitIdx b') := by
      simp [Ub, bitIdx_false, bitIdx_true, add_comm]
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    rw [hsum, h, Matrix.one_apply]
    by_cases hb : b = b'
    · subst hb
      simp
    · have hb' : bitIdx b ≠ bitIdx b' := fun hh => hb (bitIdx_injective hh)
      simp [hb, hb']
  unfold normSq
  calc
    ∑ x, Complex.normSq ((apply1q U i ψ) x)
        = ∑ p : Bool × BitStringOff i,
            Complex.normSq ((apply1q U i ψ) (joinBit i p)) :=
          (Equiv.sum_comp (bitEquiv i).symm
            (fun x => Complex.normSq ((apply1q U i ψ) x))).symm
    _ = ∑ p : Bool × BitStringOff i,
            Complex.normSq (∑ b : Bool, Ub p.1 b * ψ (joinBit i (b, p.2))) := by
          refine Finset.sum_congr rfl ?_
          intro p _
          rw [apply1q_joinBit]
    _ = ∑ r : BitStringOff i, ∑ b : Bool,
            Complex.normSq (∑ b' : Bool, Ub b b' * ψ (joinBit i (b', r))) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ r : BitStringOff i, ∑ b : Bool,
            Complex.normSq (ψ (joinBit i (b, r))) :=
          Finset.sum_congr rfl (fun r _ =>
            sum_normSq_mulVec_of_unitary Ub hUb (fun b' => ψ (joinBit i (b', r))))
    _ = ∑ p : Bool × BitStringOff i, Complex.normSq (ψ (joinBit i p)) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ x, Complex.normSq (ψ x) :=
          Equiv.sum_comp (bitEquiv i).symm (fun x => Complex.normSq (ψ x))

/-! ### Product states have rank-one cuts -/

/-- Product state across the cut `S | Sᶜ`. -/
def productState {n : ℕ} (S : Finset (Fin n))
    (u : (S → Bool) → ℂ)
    (v : ((Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) → ℂ) : State n :=
  fun x => u (fun q => x q) * v (fun q => x q)

lemma cutMatrix_productState {n : ℕ} (S : Finset (Fin n))
    (u : (S → Bool) → ℂ)
    (v : ((Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) → ℂ) :
    cutMatrix (productState S u v) S = Matrix.vecMulVec u v := by
  funext a b
  simp only [cutMatrix, productState, Matrix.vecMulVec_apply]
  congr 1
  · congr 1
    funext q
    simp
  · congr 1
    funext q
    have hq : (q : Fin n) ∉ S := by
      have h := q.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    simp [dite_eq_right hq]

lemma rank_vecMulVec_eq_one {m n : Type*} [Fintype n] [DecidableEq n]
    (u : m → ℂ) (v : n → ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    (Matrix.vecMulVec u v).rank = 1 := by
  refine le_antisymm (Matrix.rank_vecMulVec_le u v) ?_
  have hpos : 0 < (Matrix.vecMulVec u v).rank := by
    rw [Matrix.rank]
    have hnt : Nontrivial ↥(LinearMap.range (Matrix.vecMulVec u v).mulVecLin) := by
      rw [Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
      obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
      obtain ⟨b, hb⟩ := Function.ne_iff.mp hv
      simp only [Pi.zero_apply] at ha hb
      refine ⟨Matrix.mulVec (Matrix.vecMulVec u v) (Pi.single b 1), ⟨_, rfl⟩, ?_⟩
      rw [Matrix.mulVec_single_one]
      intro h
      have hcol := congrFun h a
      simp only [Matrix.col_apply, Matrix.vecMulVec_apply, Pi.zero_apply] at hcol
      exact (mul_ne_zero ha hb) hcol
    have := hnt
    exact Module.finrank_pos
  exact hpos

/-- A (nonzero) product state has cut rank one across the cut that defines it. -/
lemma cutRank_productState {n : ℕ} (S : Finset (Fin n))
    (u : (S → Bool) → ℂ)
    (v : ((Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) → ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    cutRank (productState S u v) S = 1 := by
  unfold cutRank
  rw [cutMatrix_productState]
  exact rank_vecMulVec_eq_one u v hu hv

/-- The same statement in the bundled `IsRankOneCut` form. -/
lemma isRankOneCut_productState {n : ℕ} (S : Finset (Fin n))
    (u : (S → Bool) → ℂ)
    (v : ((Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) → ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    IsRankOneCut (productState S u v) S :=
  cutRank_productState S u v hu hv

/-- A fully separable state factors into one amplitude function per site. -/
def IsProductState {n : ℕ} (ψ : State n) : Prop :=
  ∃ f : Fin n → Bool → ℂ, ψ = fun x => ∏ i, f i (x i)

/-- A fully separable state factors across any chosen cut. -/
private theorem eq_productState_of_isProductState {n : ℕ} {ψ : State n}
    (S : Finset (Fin n)) (hψ : IsProductState ψ) :
    ∃ u v, ψ = productState S u v := by
  obtain ⟨f, rfl⟩ := hψ
  refine ⟨fun a => ∏ q : S, f q (a q), fun b => ∏ q : ↥(Finset.univ.filter
    (fun q : Fin n => q ∉ S)), f q (b q), ?_⟩
  funext x
  have hleft : Finset.univ.filter (fun q : Fin n => q ∈ S) = S := by
    ext q
    simp
  change (∏ q, f q (x q)) =
    (∏ q : S, f q (x q)) *
      (∏ q : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)), f q (x q))
  rw [Finset.prod_coe_sort (s := S) (f := fun q => f q (x q)),
    Finset.prod_coe_sort (s := Finset.univ.filter (fun q : Fin n => q ∉ S))
      (f := fun q => f q (x q))]
  simpa only [hleft] using
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q => q ∈ S)
      (fun q => f q (x q))).symm

/-- A fully separable state has cut rank at most one. -/
theorem cutRank_le_one_of_product {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    (hψ : IsProductState ψ) : cutRank ψ S ≤ 1 := by
  obtain ⟨u, v, rfl⟩ := eq_productState_of_isProductState S hψ
  rw [cutRank, cutMatrix_productState]
  exact Matrix.rank_vecMulVec_le u v

/-- A nonzero fully separable state has cut rank one across every cut. -/
theorem cutRank_eq_one_of_product {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    (hψ : IsProductState ψ) (hne : ∃ x, ψ x ≠ 0) : cutRank ψ S = 1 := by
  obtain ⟨u, v, rfl⟩ := eq_productState_of_isProductState S hψ
  obtain ⟨x, hx⟩ := hne
  have hu : u ≠ 0 := by
    rintro rfl
    exact hx (by simp [productState])
  have hv : v ≠ 0 := by
    rintro rfl
    exact hx (by simp [productState])
  exact cutRank_productState S u v hu hv

/-!
## Phase 2a: first A-class lemmas

This section states the first two A-class items of the formalization plan. The
support-rectangle statement is the rank-one case of P34-1, with the entrywise
(Hadamard) product `K ⊙ B` of the source's `K ∘ B`. Nothing here asserts the
rank-`r` Boolean-rectangle-cover refinement or any other item of the plan.
-/

/-- A complex matrix of rank one is an outer product of two vectors.

Mathlib has no ready-made `rank = 1 → ∃ u v, M = vecMulVec u v`, so we extract
the factorization from a nonzero column and the one-dimensional column space. -/
lemma exists_vecMulVec_of_rank_eq_one {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix α β ℂ) (h : M.rank = 1) :
    ∃ u : α → ℂ, ∃ v : β → ℂ, M = Matrix.vecMulVec u v := by
  classical
  have hdim : Module.finrank ℂ (LinearMap.range M.mulVecLin) = 1 := h
  have hne : M ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at h
    exact Nat.zero_ne_one h
  obtain ⟨b0, hb0⟩ : ∃ b, M.col b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (by
      ext a b
      have h := congrFun (hc b) a
      simpa [Matrix.col_apply] using h)
  have hmem : ∀ b, M.col b ∈ LinearMap.range M.mulVecLin := by
    intro b
    exact ⟨Pi.single b 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩
  have hw : (⟨M.col b0, hmem b0⟩ : LinearMap.range M.mulVecLin) ≠ 0 := by
    intro h0
    apply hb0
    have := congrArg Subtype.val h0
    simpa using this
  choose c hc using fun b =>
    exists_smul_eq_of_finrank_eq_one hdim hw
      (⟨M.col b, hmem b⟩ : LinearMap.range M.mulVecLin)
  refine ⟨M.col b0, c, ?_⟩
  ext a b
  have h1 : (c b • M.col b0 : α → ℂ) = M.col b := by
    have := congrArg Subtype.val (hc b)
    simpa using this
  have hcb : c b * M a b0 = M a b := by
    have := congrFun h1 a
    simpa [Pi.smul_apply, Matrix.col_apply] using this
  rw [Matrix.vecMulVec_apply, ← hcb, Matrix.col_apply]
  ring

/-- P34-1, rank-one case: if `K ⊙ B` has rank one and `K` is nowhere zero, then
the support of `B` is a rectangle `A × C`. -/
theorem support_rectangle_of_rank_one
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (B K : Matrix α β ℂ)
    (hK : ∀ a b, K a b ≠ 0)
    (hrank : (K ⊙ B).rank = 1) :
    ∃ A : Finset α, ∃ C : Finset β,
      ∀ a b, B a b ≠ 0 ↔ a ∈ A ∧ b ∈ C := by
  classical
  obtain ⟨u, v, huv⟩ := exists_vecMulVec_of_rank_eq_one (K ⊙ B) hrank
  refine ⟨Finset.univ.filter (fun a => u a ≠ 0),
    Finset.univ.filter (fun b => v b ≠ 0), ?_⟩
  intro a b
  have hM : (K ⊙ B) a b = u a * v b := by
    rw [huv, Matrix.vecMulVec_apply]
  have hKB : (K ⊙ B) a b = K a b * B a b := Matrix.hadamard_apply K B a b
  have hB : B a b ≠ 0 ↔ (K ⊙ B) a b ≠ 0 := by
    rw [hKB, mul_ne_zero_iff]
    exact ⟨fun h => ⟨hK a b, h⟩, fun h => h.2⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hB, hM, mul_ne_zero_iff]

/-- The total-variation distance satisfies the triangle inequality. -/
lemma tvd_triangle {α : Type*} [Fintype α] (p q r : α → ℝ) :
    tvd p r ≤ tvd p q + tvd q r := by
  unfold tvd
  have hsum : (∑ x, |p x - r x|) ≤ ∑ x, (|p x - q x| + |q x - r x|) := by
    apply Finset.sum_le_sum
    intro x _
    exact abs_sub_le (p x) (q x) (r x)
  calc (1 / 2) * ∑ x, |p x - r x|
      ≤ (1 / 2) * ∑ x, (|p x - q x| + |q x - r x|) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (1 / 2) * ∑ x, |p x - q x| + (1 / 2) * ∑ x, |q x - r x| := by
        rw [Finset.sum_add_distrib]
        ring

end

end QuantumComplexityTheory.Shallow2DBoundary
