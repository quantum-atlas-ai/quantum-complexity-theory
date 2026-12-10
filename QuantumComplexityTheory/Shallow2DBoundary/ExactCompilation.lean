/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.KonigLayers
import QuantumComplexityTheory.Shallow2DBoundary.I4FamilyPeel

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# Exact compilation of the quench gates into `CZ` plus local `RZ` gates

Source: `HARDCLASS-P14.md`, §0.4, fact F3 (inventory: P9.17). Facts F1 and F2 are `P9.15` (`KonigLayers.lean`);
F4 is `P9.16` (`FirstCZLazy.lean`).

**The gate.** The quench puts on each target edge the `ZZ` rotation `S(α) = e^{-iα z z/2}` of the source
(`applyZZ`). The repository's `RZ` gate of angle `φ` multiplies `|0⟩` by `e^{iφ/2}` and `|1⟩` by `e^{-iφ/2}`
(the convention of `rzMatrix`); the repository's `CPhase` at angle `θ` multiplies `|11⟩` by `e^{iθ}`.

**What is proved.**

* For every angle, `S(α) = e^{iα/2} · RZ_u(-α) · RZ_v(-α) · CPhase(-2α)` (`applyZZ_eq`). No hypothesis.
* Whenever `e^{2iα} = -1` (in particular `α = π/2` or `α = -π/2`), `CPhase(-2α)` is `CZ`, so
  `S(α) = e^{iα/2} · RZ_u(-α) · RZ_v(-α) · CZ` (`applyZZ_eq_cz`): one `CZ` plus two local `RZ(∓π/2)`, up to a
  global phase. This is the identity of the source.
* The range is sharp: if the `CZ` identity holds on every state, then `e^{2iα} = -1`
  (`exp_two_mul_I_of_applyZZ_eq_cz`). For other angles a residual controlled phase remains, visible in
  `applyZZ_eq`.
* A whole set of edges compiles at once: the `ZZ` rotations equal (global phase) · `RZ` layer · `CZ` layer, where
  the `RZ` layer has one gate per qubit with the summed correction angle (`applyZZLayer_eq`). The field `RZ` gates
  commute with the `CZ` layer and merge into the same last layer (`compile`). If the edge set splits into
  pairwise disjoint sets, the `CZ` layer is the list of `CZ` layers on them
  (`applyCZLayer_eq_applyCZLayers`); by `KonigLayers.konig_layers` the target graph splits into exactly `Δ(G)`
  matchings, and its three layers are pairwise disjoint (`pairwise_disjoint_three`).
* After the fixed `H^{⊗n}` readout the two circuits give the same outcome probabilities (`prob_compile_eq`).

**How.** All these gates are diagonal: they multiply each basis string by a complex number. Products become
pointwise products of multipliers, and the identity for one edge is checked on the four values of the two bits.

**Not formalised.** The circuit class `F_CZ_SU2` of the source is not defined in the repository; the result is
stated as the equality of states (up to a global phase) and of the readout probabilities. The identification of
the grid vertices of `KonigLayers` with the qubits `Fin n` is a relabelling and is left out.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ExactCompilation

open scoped _root_.Matrix BigOperators

noncomputable section

variable {n : ℕ}

/-! ### Multipliers of diagonal gates -/

section Phases

/-- Sign of a bit: `-1` for `true`, `1` for `false`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- The multiplier of the `RZ` gate of angle `φ` (the convention of `rzMatrix`): `e^{iφ/2}` on `0`, `e^{-iφ/2}`
on `1`. -/
def rzPhase (i : Fin n) (φ : ℝ) (x : BitString n) : ℂ :=
  Complex.exp ((((sgn (x i) * (φ / 2) : ℝ) : ℂ)) * Complex.I)

/-- The multiplier of the source's `ZZ` rotation `e^{-iα z_i z_j/2}` on the edge `(i, j)`. -/
def zzPhase (i j : Fin n) (α : ℝ) (x : BitString n) : ℂ :=
  Complex.exp ((((if x i = x j then -(α / 2) else α / 2 : ℝ) : ℂ)) * Complex.I)

/-- The multiplier of `CZ` on the edge `(i, j)`. -/
def czFactor (i j : Fin n) (x : BitString n) : ℂ := if x i = true ∧ x j = true then -1 else 1

/-- The multiplier of `CPhase` at angle `θ` on the edge `(i, j)`. -/
def cpFactor (i j : Fin n) (θ : ℝ) (x : BitString n) : ℂ :=
  if x i = true ∧ x j = true then Complex.exp ((θ : ℂ) * Complex.I) else 1

/-- The `ZZ` rotation `e^{-iα z_i z_j/2}` of the source on the edge `(i, j)`. -/
def applyZZ (i j : Fin n) (α : ℝ) (ψ : State n) : State n := fun x => zzPhase i j α x * ψ x

lemma exp_I_ne_zero (r : ℝ) : Complex.exp (((r : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _

/-- A product of two unit complex numbers adds the angles. -/
lemma exp_I_mul (a b : ℝ) :
    Complex.exp (((a : ℝ) : ℂ) * Complex.I) * Complex.exp (((b : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((a + b : ℝ) : ℂ)) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma applyCZ_mul (i j : Fin n) (ψ : State n) (x : BitString n) :
    applyCZ i j ψ x = czFactor i j x * ψ x := by
  unfold applyCZ czFactor
  by_cases h : x i = true ∧ x j = true <;> simp [h]

lemma applyCPhase_mul (i j : Fin n) (θ : ℝ) (ψ : State n) (x : BitString n) :
    applyCPhase i j θ ψ x = cpFactor i j θ x * ψ x := by
  unfold applyCPhase cpFactor
  by_cases h : x i = true ∧ x j = true <;> simp [h]

/-- The `RZ` gate of the repository is the diagonal gate with multiplier `rzPhase`. -/
lemma applyGate_RZ_mul (i : Fin n) (φ : ℝ) (ψ : State n) (x : BitString n) :
    applyGate (Gate.RZ i φ) ψ x = rzPhase i φ x * ψ x := by
  unfold rzPhase sgn
  rw [applyGate]
  unfold apply1q
  cases hx : x i
  · have hupd : Function.update x i false = x := by
      funext y
      by_cases hy : y = i
      · subst hy
        simp [hx]
      · simp [Function.update_of_ne hy]
    rw [Fintype.sum_bool]
    simp [rzMatrix, bitIdx, hupd, Complex.exp_mul_I]
  · have hupd : Function.update x i true = x := by
      funext y
      by_cases hy : y = i
      · subst hy
        simp [hx]
      · simp [Function.update_of_ne hy]
    rw [Fintype.sum_bool]
    have h : Complex.exp (-(↑φ / 2 * Complex.I)) =
        Complex.cos (↑φ / 2) - Complex.sin (↑φ / 2) * Complex.I := by
      rw [show -(↑φ / 2 * Complex.I) = ((-φ / 2 : ℝ) : ℂ) * Complex.I from by
        push_cast
        ring]
      rw [Complex.exp_mul_I]
      push_cast
      rw [neg_div, Complex.cos_neg, Complex.sin_neg]
      ring
    conv_rhs => simp
    conv_rhs => rw [h]
    conv_lhs => simp [rzMatrix, bitIdx, hupd]
lemma cpFactor_eq_exp (i j : Fin n) (θ : ℝ) (x : BitString n) :
    cpFactor i j θ x =
      Complex.exp ((((if x i = true ∧ x j = true then θ else 0 : ℝ) : ℂ)) * Complex.I) := by
  unfold cpFactor
  by_cases h : x i = true ∧ x j = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    simp

/-- `CPhase` at an angle whose exponential is `-1` is `CZ`. -/
lemma cpFactor_eq_czFactor_of_exp (i j : Fin n) (θ : ℝ) (x : BitString n)
    (h : Complex.exp ((θ : ℂ) * Complex.I) = -1) : cpFactor i j θ x = czFactor i j x := by
  unfold cpFactor czFactor
  by_cases hif : x i = true ∧ x j = true
  · rw [ite_eq_left hif, ite_eq_left hif, h]
  · rw [ite_eq_right hif, ite_eq_right hif]

/-- The identity of the multipliers for one edge, for any angle. -/
lemma zzPhase_eq (i j : Fin n) (α : ℝ) (x : BitString n) :
    zzPhase i j α x = Complex.exp ((((α / 2 : ℝ) : ℂ)) * Complex.I) * rzPhase i (-α) x *
      rzPhase j (-α) x * cpFactor i j (-2 * α) x := by
  unfold zzPhase rzPhase sgn
  rw [cpFactor_eq_exp, exp_I_mul, exp_I_mul, exp_I_mul]
  congr 1
  cases hi : x i <;> cases hj : x j <;> simp <;> ring

/-- A product over a finite set of unit complex numbers adds the angles. -/
lemma prod_expI_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℝ) :
    (∏ e ∈ s, Complex.exp (((g e : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((((∑ e ∈ s, g e : ℝ) : ℂ)) * Complex.I) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons ha, Finset.sum_cons ha, ih, exp_I_mul]

end Phases

/-! ### One edge -/

section OneEdge

/-- **One edge, any angle.** `e^{-iα zz/2} = e^{iα/2} · RZ(-α)_u · RZ(-α)_v · CPhase(-2α)`. -/
theorem applyZZ_eq (i j : Fin n) (α : ℝ) (ψ : State n) :
    applyZZ i j α ψ = Complex.exp ((((α / 2 : ℝ) : ℂ)) * Complex.I) •
      applyGate (Gate.RZ i (-α)) (applyGate (Gate.RZ j (-α)) (applyCPhase i j (-2 * α) ψ)) := by
  funext x
  unfold applyZZ
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [applyGate_RZ_mul, applyGate_RZ_mul, applyCPhase_mul, zzPhase_eq]
  ring

/-- `CPhase` at an angle whose exponential is `-1` is `CZ`, as gates. -/
lemma applyCPhase_eq_applyCZ_of_exp (i j : Fin n) (θ : ℝ)
    (h : Complex.exp ((θ : ℂ) * Complex.I) = -1) (ψ : State n) :
    applyCPhase i j θ ψ = applyCZ i j ψ := by
  funext x
  rw [applyCPhase_mul, applyCZ_mul]
  exact congrArg (fun c : ℂ => c * ψ x) (cpFactor_eq_czFactor_of_exp i j θ x h)

/-- From `e^{2iα} = -1` also `e^{-2iα} = -1`. -/
lemma exp_I_neg_two_mul_of_exp (α : ℝ) (hα : Complex.exp ((((2 * α : ℝ) : ℂ)) * Complex.I) = -1) :
    Complex.exp ((((-2 * α : ℝ) : ℂ)) * Complex.I) = -1 := by
  have h1 : (((-2 * α : ℝ) : ℂ)) * Complex.I = -((((2 * α : ℝ) : ℂ)) * Complex.I) := by
    push_cast
    ring
  rw [h1, Complex.exp_neg, hα]
  simp

/-- `e^{iπ} = -1`. -/
lemma exp_I_two_mul_pi_half : Complex.exp ((((2 * (Real.pi / 2) : ℝ) : ℂ)) * Complex.I) = -1 := by
  have h : (2 * (Real.pi / 2) : ℝ) = Real.pi := by ring
  rw [h]
  exact Complex.exp_pi_mul_I

/-- `e^{-iπ} = -1`. -/
lemma exp_I_two_mul_neg_pi_half : Complex.exp ((((2 * (-(Real.pi / 2)) : ℝ) : ℂ)) * Complex.I) = -1 := by
  have h : (2 * (-(Real.pi / 2)) : ℝ) = -Real.pi := by ring
  have h3 : (((-Real.pi : ℝ) : ℂ)) * Complex.I = -((Real.pi : ℝ) * Complex.I) := by
    push_cast
    ring
  rw [h, h3]
  exact Complex.exp_neg_pi_mul_I

/-- **One edge, the angles of the source.** Whenever `e^{2iα} = -1` (in particular `α = π/2` or `α = -π/2`),
`e^{-iα zz/2} = e^{iα/2} · RZ(-α)_u · RZ(-α)_v · CZ`: one `CZ` plus two local `RZ`, up to a global phase. -/
theorem applyZZ_eq_cz (i j : Fin n) (α : ℝ) (hα : Complex.exp ((((2 * α : ℝ) : ℂ)) * Complex.I) = -1)
    (ψ : State n) :
    applyZZ i j α ψ = Complex.exp ((((α / 2 : ℝ) : ℂ)) * Complex.I) •
      applyGate (Gate.RZ i (-α)) (applyGate (Gate.RZ j (-α)) (applyCZ i j ψ)) := by
  rw [applyZZ_eq]
  refine congrArg _ ?_
  rw [applyCPhase_eq_applyCZ_of_exp _ _ _ (exp_I_neg_two_mul_of_exp α hα)]

/-- **The range is sharp.** If the `CZ` identity holds on every state, then `e^{2iα} = -1`. -/
theorem exp_two_mul_I_of_applyZZ_eq_cz (i j : Fin n) (α : ℝ)
    (h : ∀ ψ : State n, applyZZ i j α ψ = Complex.exp ((((α / 2 : ℝ) : ℂ)) * Complex.I) •
      applyGate (Gate.RZ i (-α)) (applyGate (Gate.RZ j (-α)) (applyCZ i j ψ))) :
    Complex.exp ((((2 * α : ℝ) : ℂ)) * Complex.I) = -1 := by
  have hit : (fun _ => true) i = true := rfl
  have hjt : (fun _ => true) j = true := rfl
  have e1 := zzPhase_eq i j α (fun _ => true)
  have hz := congrFun (h (fun _ => 1)) (fun _ => true)
  unfold applyZZ at hz
  simp only [Pi.smul_apply, smul_eq_mul, mul_one] at hz
  rw [applyGate_RZ_mul, applyGate_RZ_mul, applyCZ_mul] at hz
  simp only [mul_one] at hz
  have hcp : cpFactor i j (-2 * α) (fun _ => true) = czFactor i j (fun _ => true) := by
    have hEq : Complex.exp ((((α / 2 : ℝ) : ℂ)) * Complex.I) * rzPhase i (-α) (fun _ => true) *
        rzPhase j (-α) (fun _ => true) * cpFactor i j (-2 * α) (fun _ => true) =
        Complex.exp ((((α / 2 : ℝ) : ℂ)) * Complex.I) * rzPhase i (-α) (fun _ => true) *
        rzPhase j (-α) (fun _ => true) * czFactor i j (fun _ => true) := by
      rw [← zzPhase_eq i j α (fun _ => true), hz]
      simp only [mul_assoc]
    simp only [mul_assoc] at hEq
    exact mul_left_cancel₀ (Complex.exp_ne_zero _)
      (mul_left_cancel₀ (Complex.exp_ne_zero _) (mul_left_cancel₀ (Complex.exp_ne_zero _) hEq))
  unfold cpFactor czFactor at hcp
  rw [ite_eq_left (And.intro hit hjt), ite_eq_left (And.intro hit hjt)] at hcp
  have h3 : (((2 * α : ℝ) : ℂ)) * Complex.I = -(((((-2 * α : ℝ) : ℂ)) * Complex.I)) := by
    push_cast
    ring
  rw [h3, Complex.exp_neg, hcp]
  simp

end OneEdge

/-! ### Linearity of the circuit model -/

section Linear

/-- A one-qubit gate is linear in the state. -/
lemma apply1q_map_smul (U : Matrix2) (i : Fin n) (c : ℂ) (ψ : State n) :
    apply1q U i (c • ψ) = c • apply1q U i ψ := by
  funext x
  unfold apply1q
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Every gate is linear in the state. -/
lemma applyGate_map_smul (g : Gate n) (c : ℂ) (ψ : State n) : applyGate g (c • ψ) = c • applyGate g ψ := by
  cases g with
  | H i =>
    simp only [applyGate]
    exact apply1q_map_smul _ _ _ _
  | RY i θ =>
    simp only [applyGate]
    exact apply1q_map_smul _ _ _ _
  | RZ i φ =>
    simp only [applyGate]
    exact apply1q_map_smul _ _ _ _
  | CZ i j =>
    funext x
    simp only [applyGate]
    unfold applyCZ
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases h : x i = true ∧ x j = true
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h]
  | CPhase i j θ =>
    funext x
    simp only [applyGate]
    unfold applyCPhase
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases h : x i = true ∧ x j = true
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h]

/-- Every layer is linear in the state. -/
lemma applyLayer_map_smul (L : Layer n) (c : ℂ) (ψ : State n) :
    applyLayer L (c • ψ) = c • applyLayer L ψ := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    rw [applyLayer_cons, applyLayer_cons, ih]
    exact applyGate_map_smul g c _

end Linear

/-! ### Layers -/

section Layers

/-- The `ZZ` rotations on the edges of `E`, each with its own angle. -/
def applyZZLayer (E : Finset (Fin n × Fin n × ℝ)) (ψ : State n) : State n :=
  fun x => (∏ e ∈ E, zzPhase e.1 e.2.1 e.2.2 x) * ψ x

/-- The total angle of the local `RZ` corrections induced on the qubit `k` by the edges of `E`. -/
def rzAngle (E : Finset (Fin n × Fin n × ℝ)) (k : Fin n) : ℝ :=
  ∑ e ∈ E, ((if e.1 = k then -e.2.2 else 0) + (if e.2.1 = k then -e.2.2 else 0))

/-- A layer with one `RZ` gate on each qubit, of angle `h k` on the qubit `k`. -/
def rzLayer (h : Fin n → ℝ) : Layer n :=
  ((Finset.univ : Finset (Fin n)).toList).map (fun k => Gate.RZ k (h k))

/-- A list of `RZ` gates acts by the product of their multipliers. -/
lemma applyLayer_map_RZ_mul (L : List (Fin n)) (h : Fin n → ℝ) (ψ : State n) (x : BitString n) :
    applyLayer (L.map (fun k => Gate.RZ k (h k))) ψ x =
      ((L.map (fun k => rzPhase k (h k) x)).prod) * ψ x := by
  induction L with
  | nil => simp [applyLayer]
  | cons k L ih =>
    simp only [List.map_cons, applyLayer_cons, List.prod_cons]
    rw [applyGate_RZ_mul, ih]
    ring

/-- The `RZ` layer acts by the product of the multipliers over all qubits. -/
lemma applyLayer_rzLayer_mul (h : Fin n → ℝ) (ψ : State n) (x : BitString n) :
    applyLayer (rzLayer h) ψ x = (∏ k, rzPhase k (h k) x) * ψ x := by
  unfold rzLayer
  rw [applyLayer_map_RZ_mul, Finset.prod_map_toList]

/-- Summing a multiple of an indicator over the qubits. -/
lemma sum_sgn_ite (x : BitString n) (q : Fin n) (c : ℝ) :
    (∑ k, sgn (x k) * (if q = k then c else 0)) = sgn (x q) * c := by
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    rw [ite_eq_right (Ne.symm hb), mul_zero]
  · intro hq
    exact absurd (Finset.mem_univ q) hq

/-- The total correction angle, seen from the qubits and from the edges. -/
lemma rzAngle_sum (E : Finset (Fin n × Fin n × ℝ)) (x : BitString n) :
    (∑ k, sgn (x k) * (rzAngle E k / 2)) = ∑ e ∈ E, (sgn (x e.1) + sgn (x e.2.1)) * (-e.2.2 / 2) := by
  unfold rzAngle
  have step : ∀ k : Fin n, sgn (x k) *
      ((∑ e ∈ E, ((if e.1 = k then -e.2.2 else 0) + (if e.2.1 = k then -e.2.2 else 0))) / 2) =
      ∑ e ∈ E, sgn (x k) *
        (((if e.1 = k then -e.2.2 else 0) + (if e.2.1 = k then -e.2.2 else 0)) / 2) := by
    intro k
    rw [Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun k _ => step k), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have div1 : ∀ k : Fin n, (if e.1 = k then -e.2.2 else 0) / 2 = if e.1 = k then -e.2.2 / 2 else 0 := by
    intro k
    split_ifs <;> simp
  have div2 : ∀ k : Fin n, (if e.2.1 = k then -e.2.2 else 0) / 2 = if e.2.1 = k then -e.2.2 / 2 else 0 := by
    intro k
    split_ifs <;> simp
  simp only [add_div, mul_add, Finset.sum_add_distrib, div1, div2, sum_sgn_ite]
  ring

/-- The product of the per-edge corrections is the `RZ` layer with the summed angles. -/
lemma prod_corrections (E : Finset (Fin n × Fin n × ℝ)) (x : BitString n) :
    (∏ e ∈ E, rzPhase e.1 (-e.2.2) x * rzPhase e.2.1 (-e.2.2) x) = ∏ k, rzPhase k (rzAngle E k) x := by
  unfold rzPhase
  rw [Finset.prod_mul_distrib, prod_expI_eq, prod_expI_eq, prod_expI_eq, exp_I_mul]
  congr 1
  congr 1
  have key : (∑ e ∈ E, sgn (x e.1) * (-e.2.2 / 2)) + (∑ e ∈ E, sgn (x e.2.1) * (-e.2.2 / 2)) =
      ∑ k, sgn (x k) * (rzAngle E k / 2) := by
    rw [rzAngle_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => by ring)
  rw [key]

/-- **A set of edges at the angles of the source.** The `ZZ` rotations equal (global phase) · `RZ` layer · `CZ`
layer: the corrections are one `RZ` gate per qubit. -/
theorem applyZZLayer_eq (E : Finset (Fin n × Fin n × ℝ))
    (hInj : Set.InjOn (fun e : Fin n × Fin n × ℝ => (e.1, e.2.1)) E)
    (hE : ∀ e ∈ E, Complex.exp ((((2 * e.2.2 : ℝ) : ℂ)) * Complex.I) = -1) (ψ : State n) :
    applyZZLayer E ψ = (∏ e ∈ E, Complex.exp ((((e.2.2 / 2 : ℝ) : ℂ)) * Complex.I)) •
      applyLayer (rzLayer (rzAngle E)) (applyCZLayer (E.image (fun e => (e.1, e.2.1))) ψ) := by
  funext x
  have hphase : ∀ e ∈ E, zzPhase e.1 e.2.1 e.2.2 x =
      Complex.exp ((((e.2.2 / 2 : ℝ) : ℂ)) * Complex.I) *
        (rzPhase e.1 (-e.2.2) x * rzPhase e.2.1 (-e.2.2) x * czFactor e.1 e.2.1 x) := by
    intro e he
    rw [zzPhase_eq, cpFactor_eq_czFactor_of_exp _ _ _ _ (exp_I_neg_two_mul_of_exp e.2.2 (hE e he))]
    ring
  have hcz : czPhase (E.image (fun e : Fin n × Fin n × ℝ => (e.1, e.2.1))) x =
      ∏ e ∈ E, czFactor e.1 e.2.1 x := by
    unfold czPhase czFactor
    rw [Finset.prod_image hInj]
  unfold applyZZLayer applyCZLayer
  simp only [Pi.smul_apply, smul_eq_mul, applyLayer_rzLayer_mul]
  rw [Finset.prod_congr rfl hphase, Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_corrections, hcz]
  unfold czFactor
  ring

/-- Two `RZ` layers merge into one: the angles add. -/
lemma applyLayer_rzLayer_rzLayer (g h : Fin n → ℝ) (ψ : State n) :
    applyLayer (rzLayer h) (applyLayer (rzLayer g) ψ) = applyLayer (rzLayer (fun k => g k + h k)) ψ := by
  funext x
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin n)), rzPhase k (h k) x * rzPhase k (g k) x =
      rzPhase k (g k + h k) x := by
    intro k _
    unfold rzPhase
    rw [exp_I_mul]
    congr 1
    congr 1
    push_cast
    ring
  simp only [applyLayer_rzLayer_mul]
  calc (∏ k, rzPhase k (h k) x) * ((∏ k, rzPhase k (g k) x) * ψ x)
      = ((∏ k, rzPhase k (h k) x) * ∏ k, rzPhase k (g k) x) * ψ x := by ring
    _ = (∏ k, (rzPhase k (h k) x * rzPhase k (g k) x)) * ψ x := by rw [Finset.prod_mul_distrib]
    _ = (∏ k, rzPhase k (g k + h k) x) * ψ x := by rw [Finset.prod_congr rfl hk]

/-- `RZ` gates commute with the `CZ` layer: both are diagonal. -/
lemma applyLayer_rzLayer_comm_applyCZLayer (h : Fin n → ℝ) (M : Finset (Fin n × Fin n)) (ψ : State n) :
    applyLayer (rzLayer h) (applyCZLayer M ψ) = applyCZLayer M (applyLayer (rzLayer h) ψ) := by
  funext x
  unfold applyCZLayer
  simp only [applyLayer_rzLayer_mul]
  ring

/-- **The compilation.** The quench evolution (the `ZZ` rotations on the edges of `E`, then the field `RZ`
gates with angles `h`) equals (global phase) · one last `RZ` layer · the `CZ` layer on the same edges. -/
theorem compile (E : Finset (Fin n × Fin n × ℝ))
    (hInj : Set.InjOn (fun e : Fin n × Fin n × ℝ => (e.1, e.2.1)) E)
    (hE : ∀ e ∈ E, Complex.exp ((((2 * e.2.2 : ℝ) : ℂ)) * Complex.I) = -1) (h : Fin n → ℝ) (ψ : State n) :
    applyLayer (rzLayer h) (applyZZLayer E ψ) = (∏ e ∈ E, Complex.exp ((((e.2.2 / 2 : ℝ) : ℂ)) * Complex.I)) •
      applyLayer (rzLayer (fun k => rzAngle E k + h k)) (applyCZLayer (E.image (fun e => (e.1, e.2.1))) ψ) := by
  rw [applyZZLayer_eq E hInj hE, applyLayer_map_smul]
  refine congrArg _ ?_
  rw [applyLayer_rzLayer_comm_applyCZLayer (rzAngle E) _ ψ,
    applyLayer_rzLayer_comm_applyCZLayer h _ (applyLayer (rzLayer (rzAngle E)) ψ),
    applyLayer_rzLayer_rzLayer (rzAngle E) h ψ,
    applyLayer_rzLayer_comm_applyCZLayer (fun k => rzAngle E k + h k) _ ψ]

end Layers

/-! ### `CZ` layers on a partition of the edges, and the readout -/

section Partition

/-- A union of sets each disjoint from `T` is disjoint from `T`. -/
lemma disjoint_foldr_union (T : Finset (Fin n × Fin n)) : ∀ (Ms : List (Finset (Fin n × Fin n))),
    (∀ R ∈ Ms, Disjoint T R) → Disjoint T (Ms.foldr (fun S acc => S ∪ acc) ∅)
  | [], _ => by simp
  | S :: Ms, hd => by
    rw [List.foldr_cons, Finset.disjoint_union_right]
    exact ⟨hd S (by simp), disjoint_foldr_union T Ms fun R hR => hd R (by simp [hR])⟩

/-- **The `CZ` layer on a set is the list of `CZ` layers on any partition of it into pairwise disjoint sets.** -/
theorem applyCZLayer_eq_applyCZLayers : ∀ (Ms : List (Finset (Fin n × Fin n))) (ψ : State n)
    (M : Finset (Fin n × Fin n)), M = Ms.foldr (fun S acc => S ∪ acc) ∅ →
    List.Pairwise (fun a b => Disjoint a b) Ms → applyCZLayer M ψ = applyCZLayers Ms ψ := by
  intro Ms
  induction Ms with
  | nil =>
    intro ψ M hU _
    subst hU
    show (fun x => czPhase (∅ : Finset (Fin n × Fin n)) x * ψ x) = ψ
    funext x
    simp [czPhase]
  | cons T Ms ih =>
    intro ψ M hU hd
    obtain ⟨hd1, hd2⟩ := List.pairwise_cons.mp hd
    have hdU := disjoint_foldr_union T Ms hd1
    subst hU
    have htail := ih (applyCZLayer T ψ) (Ms.foldr (fun S acc => S ∪ acc) ∅) rfl hd2
    show applyCZLayer (T ∪ Ms.foldr (fun S acc => S ∪ acc) ∅) ψ =
      applyCZLayers Ms (applyCZLayer T ψ)
    rw [← htail]
    funext x
    unfold applyCZLayer czPhase
    rw [Finset.prod_union hdU]
    ring

/-- The outcome probabilities after the `H^{⊗n}` readout agree: a global phase does not change them. -/
lemma normSq_prod_expI {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℝ) :
    Complex.normSq (∏ e ∈ s, Complex.exp (((g e : ℝ) : ℂ) * Complex.I)) = 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons ha, Complex.normSq_mul, normSq_exp_mul_I _, ih, one_mul]

theorem prob_compile_eq (E : Finset (Fin n × Fin n × ℝ))    (hInj : Set.InjOn (fun e : Fin n × Fin n × ℝ => (e.1, e.2.1)) E)
    (hE : ∀ e ∈ E, Complex.exp ((((2 * e.2.2 : ℝ) : ℂ)) * Complex.I) = -1) (h : Fin n → ℝ) (ψ : State n)
    (x : BitString n) :
    prob (applyLayer (hadamardLayer n) (applyLayer (rzLayer h) (applyZZLayer E ψ))) x =
      prob (applyLayer (hadamardLayer n)
        (applyLayer (rzLayer (fun k => rzAngle E k + h k)) (applyCZLayer (E.image (fun e => (e.1, e.2.1))) ψ))) x := by
  rw [compile E hInj hE h, applyLayer_map_smul]
  unfold prob
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Complex.normSq_mul]
  rw [normSq_prod_expI, one_mul]

end Partition

/-! ### The three layers of the target graph -/

section Target

open KonigLayers

/-- The two horizontal layers are disjoint: the left column is even in one, odd in the other. -/
lemma disjoint_h1_h2 (W H : ℕ) : Disjoint (h1 W H) (h2 W H) := by
  rw [Finset.disjoint_left]
  intro e hm1 hm2
  obtain ⟨-, -, c⟩ := mem_h1.mp hm1
  obtain ⟨-, -, c'⟩ := mem_h2.mp hm2
  omega

/-- The vertical layer is disjoint from the first horizontal layer: a vertical edge is not horizontal. -/
lemma disjoint_ve_h1 (W H : ℕ) : Disjoint (ve W H) (h1 W H) := by
  rw [Finset.disjoint_left]
  intro e hv hh
  obtain ⟨v1, -, -⟩ := mem_ve.mp hv
  obtain ⟨-, hr, -⟩ := mem_h1.mp hh
  have hval := congrArg (fun z : Fin H => z.val) hr
  omega

/-- The vertical layer is disjoint from the second horizontal layer. -/
lemma disjoint_ve_h2 (W H : ℕ) : Disjoint (ve W H) (h2 W H) := by
  rw [Finset.disjoint_left]
  intro e hv hh
  obtain ⟨v1, -, -⟩ := mem_ve.mp hv
  obtain ⟨-, hr, -⟩ := mem_h2.mp hh
  have hval := congrArg (fun z : Fin H => z.val) hr
  omega

/-- The three layers are pairwise disjoint. -/
lemma pairwise_disjoint_three (W H : ℕ) :
    List.Pairwise (fun a b => Disjoint a b) [h1 W H, h2 W H, ve W H] := by
  refine List.pairwise_cons.mpr ⟨?_, ?_⟩
  · intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact disjoint_h1_h2 W H
    · rcases List.mem_singleton.mp hB with rfl
      exact (disjoint_ve_h1 W H).symm
  · refine List.pairwise_cons.mpr ⟨?_, by simp⟩
    intro B hB
    rcases List.mem_singleton.mp hB with rfl
    exact (disjoint_ve_h2 W H).symm

/-- The three layers cover the target graph. -/
lemma union_three_layers (W H : ℕ) : h1 W H ∪ h2 W H ∪ ve W H = target W H :=
  le_antisymm
    (Finset.union_subset
      (Finset.union_subset (fun _ he => mem_target.mpr (Or.inl (mem_h1.mp he)))
      (fun _ he => mem_target.mpr (Or.inr (Or.inl (mem_h2.mp he)))))
      (fun _ he => mem_target.mpr (Or.inr (Or.inr (mem_ve.mp he)))))
    target_subset_three

end Target

/-! ### The summary -/

/-- **`P9.17` (P14 fact F3).** With quench angles `±π/2` on a set of edges, the quench evolution is (global
phase) · one last layer of `RZ` gates · the `CZ` layers of any partition of the edges into pairwise disjoint sets;
the readout probabilities agree; on each edge the rotation is one `CZ` plus two local `RZ`; and this fails for
any angle with `e^{2iα} ≠ -1`. -/
theorem p9_17 (E : Finset (Fin n × Fin n × ℝ))
    (hE : ∀ e ∈ E, e.2.2 = Real.pi / 2 ∨ e.2.2 = -(Real.pi / 2))
    (hInj : Set.InjOn (fun e : Fin n × Fin n × ℝ => (e.1, e.2.1)) E)
    (h : Fin n → ℝ) (ψ : State n) (Ms : List (Finset (Fin n × Fin n)))
    (hU : E.image (fun e => (e.1, e.2.1)) = Ms.foldr (fun S acc => S ∪ acc) ∅)
    (hd : List.Pairwise (fun a b => Disjoint a b) Ms) :
    applyLayer (rzLayer h) (applyZZLayer E ψ) = (∏ e ∈ E, Complex.exp ((((e.2.2 / 2 : ℝ) : ℂ)) * Complex.I)) •
        applyLayer (rzLayer (fun k => rzAngle E k + h k)) (applyCZLayers Ms ψ) ∧
    (∀ x, prob (applyLayer (hadamardLayer n) (applyLayer (rzLayer h) (applyZZLayer E ψ))) x =
      prob (applyLayer (hadamardLayer n)
        (applyLayer (rzLayer (fun k => rzAngle E k + h k)) (applyCZLayers Ms ψ))) x) ∧
    (∀ e ∈ E, ∀ χ : State n, applyZZ e.1 e.2.1 e.2.2 χ = Complex.exp ((((e.2.2 / 2 : ℝ) : ℂ)) * Complex.I) •
      applyGate (Gate.RZ e.1 (-e.2.2)) (applyGate (Gate.RZ e.2.1 (-e.2.2)) (applyCZ e.1 e.2.1 χ))) := by
  have hE' : ∀ e ∈ E, Complex.exp ((((2 * e.2.2 : ℝ) : ℂ)) * Complex.I) = -1 := by
    intro e he
    rcases hE e he with hr | hr
    · rw [hr]
      exact exp_I_two_mul_pi_half
    · rw [hr]
      exact exp_I_two_mul_neg_pi_half
  have hc := compile E hInj hE' h ψ
  have hpart := applyCZLayer_eq_applyCZLayers Ms ψ (E.image (fun e : Fin n × Fin n × ℝ => (e.1, e.2.1))) hU hd
  rw [hpart] at hc
  refine ⟨hc, ?_, fun e he _ => applyZZ_eq_cz _ _ _ (hE' e he) _⟩
  intro x
  have hp := prob_compile_eq E hInj hE' h ψ x
  rw [hpart] at hp
  exact hp

end

end QuantumComplexityTheory.Shallow2DBoundary.ExactCompilation
