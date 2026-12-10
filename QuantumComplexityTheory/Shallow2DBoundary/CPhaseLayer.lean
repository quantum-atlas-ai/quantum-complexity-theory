import QuantumComplexityTheory.Shallow2DBoundary.C1Sufficient
import QuantumComplexityTheory.Shallow2DBoundary.DiagonalSupport

/-!

# shallow-2d formalization: the `CPhase` layer of proposition P4.1 (C1(θ))

Source: the research draft §4.1,
proposition P4.1 (C1(θ)), inventory line `P4.1`.

> **Proposition P4.1 (C1(θ)).** If every crossing edge satisfies
> `θ_e ≡ 0 (mod 2π)`, or has at least one endpoint that is `Z`-pure at the input
> of the layer `T`, then the output across the cut is a product state.

`C1Sufficient.lean` proves the `CZ` layer case (`exists_tensorState_applyCZLayer`,
`isRankOneCut_applyCZLayer`), where every crossing gate is `CZ = CPhase π`. This
file formalizes the **`CPhase` layer** with

* an angle `θ` that is constant over the layer (`applyCPhaseLayer M θ` from
  `DiagonalSupport.lean`), and
* per-edge angles (`applyCPhaseLayerE M θ`), which is the literal form of P4.1.

The layer angle condition is stated with `IsTrivialCPhaseAngle θ`, i.e.
`∃ k : ℤ, θ = k * (2 * π)`: this is exactly `θ ≡ 0 (mod 2π)`
(`isTrivialCPhaseAngle_iff_exp_eq_one` shows it is equivalent to the phase
`e^{iθ}` being `1`).

Structure of the argument (the same induction as in `C1Sufficient.lean`):

* a `CPhase` layer with a trivial angle is the identity
  (`applyCPhaseLayer_zero`, `applyCPhaseLayerE_of_trivial`);
* a `CPhase` on a crossing edge with a `Z`-pure endpoint is a local phase on one
  factor (`applyCPhase_tensorState_of_zPureAt`, `..._left`, already in
  `C1Sufficient.lean`);
* `Z`-purity survives the local phase (`isZPureAt_tensorState_cphaseLeftFactor`,
  `isZPureAt_tensorState_cphaseRightFactor`), so the induction can proceed;
* the layer statements `exists_tensorState_applyCPhaseLayer` (uniform angle),
  `exists_tensorState_applyCPhaseLayerE` (per-edge angles) and their rank-one
  forms.

Nothing here asserts P4.1 in full: the input is a product state `tensorState φL φR`
on the natural cut `leftBits m n`, every layer edge is oriented left-to-right, and
the converse direction of P4.1 is not formalized here. See `README.md` for the
exact boundary.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. Trivial angle: `θ ≡ 0 (mod 2π)` -/

/-- **`θ` is a trivial `CPhase` angle**: an integral multiple of `2π`, i.e. the
congruence `θ ≡ 0 (mod 2π)` of P4.1. -/
def IsTrivialCPhaseAngle (θ : ℝ) : Prop :=
  ∃ k : ℤ, θ = k * (2 * Real.pi)

/-- A trivial angle gives phase one: `e^{iθ} = 1`. -/
lemma exp_mul_I_eq_one_of_isTrivialCPhaseAngle {θ : ℝ}
    (h : IsTrivialCPhaseAngle θ) :
    Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
  obtain ⟨k, rfl⟩ := h
  have harg : (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- Conversely, phase one forces a trivial angle. Together with
`exp_mul_I_eq_one_of_isTrivialCPhaseAngle` this identifies
`IsTrivialCPhaseAngle` with `θ ≡ 0 (mod 2π)`. -/
lemma isTrivialCPhaseAngle_of_exp_mul_I_eq_one {θ : ℝ}
    (h : Complex.exp ((θ : ℂ) * Complex.I) = 1) :
    IsTrivialCPhaseAngle θ := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨k, ?_⟩
  have hcomplex : (θ : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ)) := by
    have h1 : (θ : ℂ) * Complex.I =
        ((k : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by
      rw [hk]
      ring
    exact mul_right_cancel₀ Complex.I_ne_zero h1
  have hreal : θ = (k : ℝ) * (2 * Real.pi) := by
    exact_mod_cast hcomplex
  exact hreal

/-- The angle `θ ≡ 0 (mod 2π)` condition is exactly "the phase is one". -/
lemma isTrivialCPhaseAngle_iff_exp_eq_one {θ : ℝ} :
    IsTrivialCPhaseAngle θ ↔ Complex.exp ((θ : ℂ) * Complex.I) = 1 :=
  ⟨exp_mul_I_eq_one_of_isTrivialCPhaseAngle,
    isTrivialCPhaseAngle_of_exp_mul_I_eq_one⟩

/-- `θ = 0` is a trivial angle. -/
lemma isTrivialCPhaseAngle_zero : IsTrivialCPhaseAngle 0 :=
  ⟨0, by simp⟩

/-! ## 2. Zero angle: the gate and the layer are the identity -/

/-- **`CPhase` at angle zero is the identity gate.** -/
lemma applyCPhase_zero {n : ℕ} (i j : Fin n) (ψ : State n) :
    applyCPhase i j 0 ψ = ψ := by
  funext x
  unfold applyCPhase
  rw [show Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 by simp]
  by_cases h : x i = true ∧ x j = true <;> simp [h]

/-- The uniform-angle `CPhase` layer phase at `θ = 0` is everywhere one. -/
lemma cphaseLayerPhase_zero {n : ℕ} (M : Finset (Fin n × Fin n)) :
    cphaseLayerPhase M 0 = 1 := by
  funext x
  unfold cphaseLayerPhase
  refine Finset.prod_eq_one (fun e _ => ?_)
  by_cases h : x e.1 = true ∧ x e.2 = true
  · rw [ite_eq_left h]
    simp
  · rw [ite_eq_right h]

/-- **A uniform-angle `CPhase` layer at `θ = 0` is the identity.** -/
lemma applyCPhaseLayer_zero {n : ℕ} (M : Finset (Fin n × Fin n))
    (ψ : State n) :
    applyCPhaseLayer M 0 ψ = ψ := by
  funext x
  unfold applyCPhaseLayer applyDiagonalLayer
  rw [congrFun (cphaseLayerPhase_zero M) x, Pi.one_apply, one_mul]

/-- A `CPhase` gate with trivial angle is the identity. -/
lemma applyCPhase_eq_self_of_exp_eq_one {n : ℕ} (i j : Fin n) {θ : ℝ}
    (h : Complex.exp ((θ : ℂ) * Complex.I) = 1) (ψ : State n) :
    applyCPhase i j θ ψ = ψ := by
  funext x
  unfold applyCPhase
  by_cases hc : x i = true ∧ x j = true
  · rw [ite_eq_left hc, h, one_mul]
  · rw [ite_eq_right hc]

/-! ## 3. Per-edge angles

P4.1 quantifies over the per-edge angles `θ_e` of a crossing matching. The
uniform-angle layer `applyCPhaseLayer M θ` of `DiagonalSupport.lean` is the
special case of a constant angle function; the per-edge layer is defined here. -/

/-- The phase of a `CPhase` layer with **per-edge** angles `θ e` on the edge set
`M`. -/
def cphaseLayerPhaseE {n : ℕ} (M : Finset (Fin n × Fin n))
    (θ : Fin n × Fin n → ℝ) : DiagonalLayer n :=
  fun x => ∏ e ∈ M,
    (if x e.1 = true ∧ x e.2 = true then
      Complex.exp (((θ e : ℝ) : ℂ) * Complex.I) else 1)

/-- A `CPhase` layer with per-edge angles on the edge set `M`. -/
def applyCPhaseLayerE {n : ℕ} (M : Finset (Fin n × Fin n))
    (θ : Fin n × Fin n → ℝ) (ψ : State n) : State n :=
  applyDiagonalLayer (cphaseLayerPhaseE M θ) ψ

/-- The uniform-angle layer is the per-edge layer with a constant angle. -/
lemma applyCPhaseLayer_eq_applyCPhaseLayerE {n : ℕ}
    (M : Finset (Fin n × Fin n)) (θ : ℝ) (ψ : State n) :
    applyCPhaseLayer M θ ψ = applyCPhaseLayerE M (fun _ => θ) ψ := rfl

/-- **Inserting an edge** multiplies by that one `CPhase` gate first: the layer on
`insert e M` equals the layer on `M` applied after the gate `CPhase (θ e) e`. -/
lemma applyCPhaseLayerE_insert {n : ℕ} (M : Finset (Fin n × Fin n))
    (e : Fin n × Fin n) (he : e ∉ M) (θ : Fin n × Fin n → ℝ)
    (ψ : State n) :
    applyCPhaseLayerE (insert e M) θ ψ =
      applyCPhaseLayerE M θ (applyCPhase e.1 e.2 (θ e) ψ) := by
  funext x
  unfold applyCPhaseLayerE applyDiagonalLayer cphaseLayerPhaseE applyCPhase
  rw [Finset.prod_insert he]
  by_cases h : x e.1 = true ∧ x e.2 = true
  · rw [ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h, one_mul]

/-- **A layer all of whose edges have trivial angles is the identity.** -/
lemma applyCPhaseLayerE_of_trivial {n : ℕ} (M : Finset (Fin n × Fin n))
    (θ : Fin n × Fin n → ℝ) (hθ : ∀ e ∈ M, IsTrivialCPhaseAngle (θ e))
    (ψ : State n) :
    applyCPhaseLayerE M θ ψ = ψ := by
  funext x
  unfold applyCPhaseLayerE applyDiagonalLayer cphaseLayerPhaseE
  rw [Finset.prod_eq_one]
  · exact one_mul (ψ x)
  · intro e he
    rw [exp_mul_I_eq_one_of_isTrivialCPhaseAngle (hθ e he)]
    by_cases h : x e.1 = true ∧ x e.2 = true
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]

/-! ## 4. The mirror `Z`-purity transfer for the right factor -/

/-- The right factor after a `CPhase θ` whose left endpoint is pinned to `b`,
written as "local phase on the right factor times the original amplitude". -/
lemma tensorState_cphaseRightFactor_eq {m n : ℕ} (φL : State m) (φR : State n)
    (jR : Fin n) (θ : ℝ) (b : Bool) (x : BitString (m + n)) :
    tensorState φL (cphaseRightFactor φR jR θ b) x =
      (if x (Fin.natAdd m jR) = true ∧ b = true then
          Complex.exp ((θ : ℂ) * Complex.I) else 1) *
        tensorState φL φR x := by
  unfold tensorState cphaseRightFactor leftPart rightPart
  by_cases hc : x (Fin.natAdd m jR) = true ∧ b = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    ring
  · rw [ite_eq_right hc, ite_eq_right hc]
    simp

/-- `Z`-purity transfers to `tensorState φL (cphaseRightFactor φR jR θ b)`. -/
lemma isZPureAt_tensorState_cphaseRightFactor {m n : ℕ} {φL : State m}
    {φR : State n} {jR : Fin n} {θ : ℝ} {b : Bool} {v : Fin (m + n)}
    (h : IsZPureAt (tensorState φL φR) v) :
    IsZPureAt (tensorState φL (cphaseRightFactor φR jR θ b)) v := by
  obtain ⟨b0, hb0⟩ := h
  refine ⟨b0, fun x hx => ?_⟩
  rw [tensorState_cphaseRightFactor_eq, hb0 x hx, mul_zero]

/-! ## 5. A whole `CPhase` layer with per-edge angles -/

/-- **P4.1 for a `CPhase` layer with per-edge angles.** If every edge of the layer
crosses the cut left-to-right and either has a trivial angle `θ_e ≡ 0 (mod 2π)` or
has at least one `Z`-pure endpoint at the input, then the layer output is again a
tensor product across the cut. -/
theorem exists_tensorState_applyCPhaseLayerE {m n : ℕ}
    (M : Finset (Fin (m + n) × Fin (m + n)))
    (θ : Fin (m + n) × Fin (m + n) → ℝ)
    (φL : State m) (φR : State n)
    (hcross : ∀ e ∈ M, e.1 ∈ leftBits m n ∧ e.2 ∉ leftBits m n)
    (hZ : ∀ e ∈ M,
      IsTrivialCPhaseAngle (θ e) ∨
        IsZPureAt (tensorState φL φR) e.1 ∨
          IsZPureAt (tensorState φL φR) e.2)
    (hL : φL ≠ 0) (hR : φR ≠ 0) :
    ∃ φL' : State m, ∃ φR' : State n,
      φL' ≠ 0 ∧ φR' ≠ 0 ∧
        applyCPhaseLayerE M θ (tensorState φL φR) = tensorState φL' φR' := by
  classical
  induction M using Finset.induction_on generalizing φL φR with
  | empty =>
      exact ⟨φL, φR, hL, hR, by
        funext x
        simp [applyCPhaseLayerE, applyDiagonalLayer, cphaseLayerPhaseE]⟩
  | insert e M he ih =>
      obtain ⟨e1, e2⟩ := e
      obtain ⟨hi, hj⟩ := hcross (e1, e2) (Finset.mem_insert_self (e1, e2) M)
      obtain ⟨iL, rfl⟩ := exists_castAdd_of_mem_leftBits hi
      obtain ⟨jR, rfl⟩ := exists_natAdd_of_not_mem_leftBits hj
      have hcross' : ∀ f ∈ M, f.1 ∈ leftBits m n ∧ f.2 ∉ leftBits m n :=
        fun f hf => hcross f (Finset.mem_insert_of_mem hf)
      have hZe :
          IsTrivialCPhaseAngle (θ (Fin.castAdd n iL, Fin.natAdd m jR)) ∨
            IsZPureAt (tensorState φL φR) (Fin.castAdd n iL) ∨
              IsZPureAt (tensorState φL φR) (Fin.natAdd m jR) :=
        hZ (Fin.castAdd n iL, Fin.natAdd m jR) (Finset.mem_insert_self _ M)
      rw [applyCPhaseLayerE_insert M (Fin.castAdd n iL, Fin.natAdd m jR) he]
      rcases hZe with htriv | hpure | hpure
      · rw [applyCPhase_eq_self_of_exp_eq_one _ _
          (exp_mul_I_eq_one_of_isTrivialCPhaseAngle htriv)]
        exact ih φL φR hcross'
          (fun f hf => hZ f (Finset.mem_insert_of_mem hf)) hL hR
      · obtain ⟨b, hb⟩ := hpure
        rw [applyCPhase_tensorState_of_zPureAt_left φL φR iL jR
          (θ (Fin.castAdd n iL, Fin.natAdd m jR)) hb]
        have hZ' : ∀ f ∈ M,
            IsTrivialCPhaseAngle (θ f) ∨
              IsZPureAt
                  (tensorState φL
                    (cphaseRightFactor φR jR
                      (θ (Fin.castAdd n iL, Fin.natAdd m jR)) b)) f.1 ∨
                IsZPureAt
                  (tensorState φL
                    (cphaseRightFactor φR jR
                      (θ (Fin.castAdd n iL, Fin.natAdd m jR)) b)) f.2 := by
          intro f hf
          rcases hZ f (Finset.mem_insert_of_mem hf) with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (isZPureAt_tensorState_cphaseRightFactor h))
          · exact Or.inr (Or.inr (isZPureAt_tensorState_cphaseRightFactor h))
        exact ih φL (cphaseRightFactor φR jR
            (θ (Fin.castAdd n iL, Fin.natAdd m jR)) b) hcross' hZ' hL
          (cphaseRightFactor_ne_zero φR jR _ b hR)
      · obtain ⟨b, hb⟩ := hpure
        rw [applyCPhase_tensorState_of_zPureAt φL φR iL jR
          (θ (Fin.castAdd n iL, Fin.natAdd m jR)) hb]
        have hZ' : ∀ f ∈ M,
            IsTrivialCPhaseAngle (θ f) ∨
              IsZPureAt
                  (tensorState
                    (cphaseLeftFactor φL iL
                      (θ (Fin.castAdd n iL, Fin.natAdd m jR)) b) φR) f.1 ∨
                IsZPureAt
                  (tensorState
                    (cphaseLeftFactor φL iL
                      (θ (Fin.castAdd n iL, Fin.natAdd m jR)) b) φR) f.2 := by
          intro f hf
          rcases hZ f (Finset.mem_insert_of_mem hf) with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (isZPureAt_tensorState_cphaseLeftFactor h))
          · exact Or.inr (Or.inr (isZPureAt_tensorState_cphaseLeftFactor h))
        exact ih (cphaseLeftFactor φL iL
            (θ (Fin.castAdd n iL, Fin.natAdd m jR)) b) φR hcross' hZ'
          (cphaseLeftFactor_ne_zero φL iL _ b hL) hR

/-- **P4.1 for a `CPhase` layer with per-edge angles, rank-one form.** -/
theorem isRankOneCut_applyCPhaseLayerE {m n : ℕ}
    (M : Finset (Fin (m + n) × Fin (m + n)))
    (θ : Fin (m + n) × Fin (m + n) → ℝ)
    (φL : State m) (φR : State n)
    (hcross : ∀ e ∈ M, e.1 ∈ leftBits m n ∧ e.2 ∉ leftBits m n)
    (hZ : ∀ e ∈ M,
      IsTrivialCPhaseAngle (θ e) ∨
        IsZPureAt (tensorState φL φR) e.1 ∨
          IsZPureAt (tensorState φL φR) e.2)
    (hL : φL ≠ 0) (hR : φR ≠ 0) :
    IsRankOneCut (applyCPhaseLayerE M θ (tensorState φL φR)) (leftBits m n) := by
  obtain ⟨φL', φR', hL', hR', heq⟩ :=
    exists_tensorState_applyCPhaseLayerE M θ φL φR hcross hZ hL hR
  rw [heq]
  exact isRankOneCut_tensorState φL' φR' hL' hR'

/-! ## 6. A whole `CPhase` layer with a uniform angle -/

/-- **P4.1 for a `CPhase` layer of uniform angle `θ`.** Either `θ ≡ 0 (mod 2π)`,
or every crossing edge has a `Z`-pure endpoint at the input; in both cases the
layer output is a tensor product across the cut. -/
theorem exists_tensorState_applyCPhaseLayer {m n : ℕ}
    (M : Finset (Fin (m + n) × Fin (m + n))) (φL : State m) (φR : State n)
    (θ : ℝ)
    (hcross : ∀ e ∈ M, e.1 ∈ leftBits m n ∧ e.2 ∉ leftBits m n)
    (hZ : IsTrivialCPhaseAngle θ ∨
      ∀ e ∈ M,
        IsZPureAt (tensorState φL φR) e.1 ∨
          IsZPureAt (tensorState φL φR) e.2)
    (hL : φL ≠ 0) (hR : φR ≠ 0) :
    ∃ φL' : State m, ∃ φR' : State n,
      φL' ≠ 0 ∧ φR' ≠ 0 ∧
        applyCPhaseLayer M θ (tensorState φL φR) = tensorState φL' φR' := by
  rw [applyCPhaseLayer_eq_applyCPhaseLayerE]
  refine exists_tensorState_applyCPhaseLayerE M (fun _ => θ) φL φR hcross ?_ hL hR
  intro e he
  rcases hZ with h | h
  · exact Or.inl h
  · exact Or.inr (h e he)

/-- **P4.1 for a `CPhase` layer of uniform angle, rank-one form.** -/
theorem isRankOneCut_applyCPhaseLayer {m n : ℕ}
    (M : Finset (Fin (m + n) × Fin (m + n))) (φL : State m) (φR : State n)
    (θ : ℝ)
    (hcross : ∀ e ∈ M, e.1 ∈ leftBits m n ∧ e.2 ∉ leftBits m n)
    (hZ : IsTrivialCPhaseAngle θ ∨
      ∀ e ∈ M,
        IsZPureAt (tensorState φL φR) e.1 ∨
          IsZPureAt (tensorState φL φR) e.2)
    (hL : φL ≠ 0) (hR : φR ≠ 0) :
    IsRankOneCut (applyCPhaseLayer M θ (tensorState φL φR)) (leftBits m n) := by
  obtain ⟨φL', φR', hL', hR', heq⟩ :=
    exists_tensorState_applyCPhaseLayer M φL φR θ hcross hZ hL hR
  rw [heq]
  exact isRankOneCut_tensorState φL' φR' hL' hR'

/-! ## 7. Consistency checks -/

/-- The uniform-angle theorem at `θ = 0` recovers the identity layer. -/
example : applyCPhaseLayer ({(0, 1)} : Finset (Fin 2 × Fin 2)) 0
    (fun x : BitString 2 => if x 0 = true then (1 : ℂ) else 0) =
    (fun x : BitString 2 => if x 0 = true then (1 : ℂ) else 0) :=
  applyCPhaseLayer_zero _ _

/-- A `CPhase` layer with the trivial angle `2π` and a `Z`-pure right endpoint
keeps the cut rank one: the angle is absorbed. -/
example :
    IsRankOneCut
      (applyCPhaseLayer ({((0 : Fin 2), 1)} : Finset (Fin 2 × Fin 2)) (2 * Real.pi)
        (tensorState (fun _ : BitString 1 => (1 : ℂ)) pinnedOne))
      (leftBits 1 1) := by
  have hcross : ∀ e ∈ ({((0 : Fin 2), 1)} : Finset (Fin 2 × Fin 2)),
      e.1 ∈ leftBits 1 1 ∧ e.2 ∉ leftBits 1 1 := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    exact ⟨by rw [mem_leftBits]; decide, by rw [mem_leftBits]; decide⟩
  exact isRankOneCut_applyCPhaseLayer _ _ _ _
    hcross (Or.inl ⟨1, by push_cast; ring⟩) constOne_ne_zero pinnedOne_ne_zero

/-- The same layer with a `Z`-pure right endpoint but a non-trivial angle `π` also
keeps the cut rank one (this is the `CZ` case in disguise). -/
example :
    IsRankOneCut
      (applyCPhaseLayer ({((0 : Fin 2), 1)} : Finset (Fin 2 × Fin 2)) Real.pi
        (tensorState (fun _ : BitString 1 => (1 : ℂ)) pinnedOne))
      (leftBits 1 1) := by
  have hcross : ∀ e ∈ ({((0 : Fin 2), 1)} : Finset (Fin 2 × Fin 2)),
      e.1 ∈ leftBits 1 1 ∧ e.2 ∉ leftBits 1 1 := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    exact ⟨by rw [mem_leftBits]; decide, by rw [mem_leftBits]; decide⟩
  exact isRankOneCut_applyCPhaseLayer _ _ _ _ hcross
    (Or.inr (fun e he => by
      rw [Finset.mem_singleton] at he
      subst he
      exact Or.inr pinnedOne_zPure)) constOne_ne_zero pinnedOne_ne_zero

end

end QuantumComplexityTheory.Shallow2DBoundary
