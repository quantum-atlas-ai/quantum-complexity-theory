import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.Tensor
import QuantumComplexityTheory.Shallow2DBoundary.SingleCrossing

/-!

# shallow-2d formalization: C1 sufficiency, single crossing edge

Source: the research draft §3.2,
Theorem T3.1 (C1 sufficiency), inventory line `T3.1`.

> **Theorem T3.1 (C1 sufficiency).** If the input is a product state, a single
> cut is crossed by only one layer `T`, and every crossing edge has at least one
> endpoint that is `Z`-pure at the input of `T`, then the output is a product
> state across the cut.

This file formalizes **only the single-crossing-edge special case** promised by
the task, on a tensor product `tensorState φL φR` with the cut `leftBits m n`:

* a `Z`-pure bit is a bit that is deterministic in the computational basis
  (`IsZPureAt`: some `b` is the only value with nonzero amplitudes);
* a `CZ` on a crossing edge whose **right** endpoint is `Z`-pure multiplies the
  state by a phase that depends only on the left part, so the result is again a
  tensor product (`applyCZ_tensorState_of_zPureAt`); the `CPhase` statement is
  identical with the phase `e^{iθ}` (`applyCPhase_tensorState_of_zPureAt`);
* consequently such a gate preserves the rank-one cut
  (`isRankOneCut_applyCZ_of_isZPureAt`,
  `isRankOneCut_applyCPhase_of_isZPureAt`);
* the same holds for a whole `CZ` layer all of whose crossing edges have a
  `Z`-pure endpoint (`exists_tensorState_applyCZLayer`), which is the
  many-edge form of the same one-sided assumption.

The gate-level statement is symmetric in the two endpoints; the file states the
right-pure version and derives the mirror statements by swapping the two
factors (`applyCZ_tensorState_of_zPureAt_left`). The general layer with mixed
purified sides and the `CPhase` layer are listed in the README's unproved
section.

Nothing here asserts T3.1 in full: the source quantifies over an arbitrary
single-crossing layer of `CZ`/`CPhase` gates with per-edge angles, over an
arbitrary product input and an arbitrary cut, and the many-edge case of the
source is not the same statement as the layer lemma below (see `README.md`).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. `Z`-pure bits -/

/-- **A state is `Z`-pure at qubit `v`** when, in the computational basis, the bit
`v` is deterministic: there is a value `b` such that every basis string with
`x v ≠ b` has zero amplitude. This is the "该比特在 `Z` 基下确定" condition of
T3.1. -/
def IsZPureAt {n : ℕ} (ψ : State n) (v : Fin n) : Prop :=
  ∃ b : Bool, ∀ x : BitString n, x v ≠ b → ψ x = 0

/-- A single-qubit amplitude vector is `Z`-pure when it is supported on one basis
value. This is the local form of `IsZPureAt` used by the product input. -/
def IsZPureVec (φ : Bool → ℂ) : Prop :=
  ∃ b : Bool, ∀ b' : Bool, b' ≠ b → φ b' = 0

/-- Multiplying a state by an arbitrary diagonal factor preserves `Z`-purity:
the amplitudes at forbidden values of the pure bit stay zero. -/
lemma isZPureAt_mul {n : ℕ} {ψ : State n} {v : Fin n} (d : State n)
    (h : IsZPureAt ψ v) :
    IsZPureAt (fun x => d x * ψ x) v := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun x hx => ?_⟩
  change d x * ψ x = 0
  rw [hb x hx, mul_zero]

/-! ## 2. A `CZ` on one crossing edge

We write the state as a tensor product `tensorState φL φR`, with the crossing
edge `(Fin.castAdd n iL, Fin.natAdd m jR)`. The right endpoint `jR` is pinned to
the value `b`; the gate then multiplies the left factor by the local phase
`a ↦ if a iL = true ∧ b = true then -1 else 1`. -/

/-- The left local factor after a `CZ` whose right endpoint is pinned to `b`. -/
def czLeftFactor {m : ℕ} (φL : State m) (iL : Fin m) (b : Bool) : State m :=
  fun a => if a iL = true ∧ b = true then -φL a else φL a

/-- The left local factor after a `CPhase θ` whose right endpoint is pinned
to `b`. -/
def cphaseLeftFactor {m : ℕ} (φL : State m) (iL : Fin m) (θ : ℝ) (b : Bool) :
    State m :=
  fun a =>
    if a iL = true ∧ b = true then Complex.exp ((θ : ℂ) * Complex.I) * φL a else φL a

lemma czLeftFactor_ne_zero {m : ℕ} (φL : State m) (iL : Fin m) (b : Bool)
    (h : φL ≠ 0) : czLeftFactor φL iL b ≠ 0 := by
  intro hz
  apply h
  funext a
  have ha := congrFun hz a
  change φL a = 0
  simp only [czLeftFactor, Pi.zero_apply] at ha
  by_cases hc : a iL = true ∧ b = true
  · rw [ite_eq_left hc, neg_eq_zero] at ha
    exact ha
  · rw [ite_eq_right hc] at ha
    exact ha

lemma cphaseLeftFactor_ne_zero {m : ℕ} (φL : State m) (iL : Fin m) (θ : ℝ)
    (b : Bool) (h : φL ≠ 0) : cphaseLeftFactor φL iL θ b ≠ 0 := by
  intro hz
  apply h
  funext a
  have ha := congrFun hz a
  change φL a = 0
  simp only [cphaseLeftFactor, Pi.zero_apply] at ha
  by_cases hc : a iL = true ∧ b = true
  · rw [ite_eq_left hc] at ha
    exact (mul_eq_zero.mp ha).resolve_left (Complex.exp_ne_zero _)
  · rw [ite_eq_right hc] at ha
    exact ha

/-- The two-block amplitude after a `CZ` whose right endpoint is pinned to `b`,
written as "local phase on the left factor times the original amplitude". -/
lemma tensorState_czLeftFactor_eq {m n : ℕ} (φL : State m) (φR : State n)
    (iL : Fin m) (b : Bool) (x : BitString (m + n)) :
    tensorState (czLeftFactor φL iL b) φR x =
      (if x (Fin.castAdd n iL) = true ∧ b = true then -1 else 1) *
        tensorState φL φR x := by
  unfold tensorState czLeftFactor leftPart rightPart
  by_cases hc : x (Fin.castAdd n iL) = true ∧ b = true <;>
    simp [hc]

/-- The same for the `CPhase` phase `e^{iθ}`. -/
lemma tensorState_cphaseLeftFactor_eq {m n : ℕ} (φL : State m) (φR : State n)
    (iL : Fin m) (θ : ℝ) (b : Bool) (x : BitString (m + n)) :
    tensorState (cphaseLeftFactor φL iL θ b) φR x =
      (if x (Fin.castAdd n iL) = true ∧ b = true then
          Complex.exp ((θ : ℂ) * Complex.I) else 1) *
        tensorState φL φR x := by
  unfold tensorState cphaseLeftFactor leftPart rightPart
  by_cases hc : x (Fin.castAdd n iL) = true ∧ b = true <;>
    simp [hc, mul_assoc]

/-- `Z`-purity transfers from `tensorState φL φR` to
`tensorState (czLeftFactor φL iL b) φR`. -/
lemma isZPureAt_tensorState_czLeftFactor {m n : ℕ} {φL : State m} {φR : State n}
    {iL : Fin m} {b : Bool} {v : Fin (m + n)}
    (h : IsZPureAt (tensorState φL φR) v) :
    IsZPureAt (tensorState (czLeftFactor φL iL b) φR) v := by
  obtain ⟨b0, hb0⟩ := h
  refine ⟨b0, fun x hx => ?_⟩
  rw [tensorState_czLeftFactor_eq, hb0 x hx, mul_zero]

/-- `Z`-purity transfers to `tensorState (cphaseLeftFactor φL iL θ b) φR`. -/
lemma isZPureAt_tensorState_cphaseLeftFactor {m n : ℕ} {φL : State m}
    {φR : State n} {iL : Fin m} {θ : ℝ} {b : Bool} {v : Fin (m + n)}
    (h : IsZPureAt (tensorState φL φR) v) :
    IsZPureAt (tensorState (cphaseLeftFactor φL iL θ b) φR) v := by
  obtain ⟨b0, hb0⟩ := h
  refine ⟨b0, fun x hx => ?_⟩
  rw [tensorState_cphaseLeftFactor_eq, hb0 x hx, mul_zero]

/-- A `CZ` on a crossing edge with a `Z`-pure right endpoint keeps the tensor
product form: the phase only touches the left factor. -/
lemma applyCZ_tensorState_of_zPureAt {m n : ℕ} (φL : State m) (φR : State n)
    (iL : Fin m) (jR : Fin n) {b : Bool}
    (hb : ∀ x : BitString (m + n), x (Fin.natAdd m jR) ≠ b →
      tensorState φL φR x = 0) :
    applyCZ (Fin.castAdd n iL) (Fin.natAdd m jR) (tensorState φL φR) =
      tensorState (czLeftFactor φL iL b) φR := by
  funext x
  unfold applyCZ tensorState czLeftFactor leftPart rightPart
  by_cases hxj : x (Fin.natAdd m jR) = b
  · rw [← hxj]
    by_cases h : x (Fin.castAdd n iL) = true ∧ x (Fin.natAdd m jR) = true
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h]
  · have hzero : φL (fun i => x (Fin.castAdd n i)) *
        φR (fun j => x (Fin.natAdd m j)) = 0 := hb x hxj
    have hR : (if x (Fin.castAdd n iL) = true ∧ b = true then
          -φL (fun i => x (Fin.castAdd n i))
        else φL (fun i => x (Fin.castAdd n i))) *
        φR (fun j => x (Fin.natAdd m j)) = 0 := by
      by_cases hc : x (Fin.castAdd n iL) = true ∧ b = true
      · rw [ite_eq_left hc, neg_mul, hzero, neg_zero]
      · rw [ite_eq_right hc]
        exact hzero
    rw [hR]
    by_cases h : x (Fin.castAdd n iL) = true ∧ x (Fin.natAdd m jR) = true
    · rw [ite_eq_left h, neg_eq_zero]
      exact hzero
    · rw [ite_eq_right h]
      exact hzero

/-- A `CPhase θ` on a crossing edge with a `Z`-pure right endpoint keeps the
tensor product form. -/
lemma applyCPhase_tensorState_of_zPureAt {m n : ℕ} (φL : State m) (φR : State n)
    (iL : Fin m) (jR : Fin n) (θ : ℝ) {b : Bool}
    (hb : ∀ x : BitString (m + n), x (Fin.natAdd m jR) ≠ b →
      tensorState φL φR x = 0) :
    applyCPhase (Fin.castAdd n iL) (Fin.natAdd m jR) θ (tensorState φL φR) =
      tensorState (cphaseLeftFactor φL iL θ b) φR := by
  funext x
  unfold applyCPhase tensorState cphaseLeftFactor leftPart rightPart
  by_cases hxj : x (Fin.natAdd m jR) = b
  · rw [← hxj]
    by_cases h : x (Fin.castAdd n iL) = true ∧ x (Fin.natAdd m jR) = true
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h]
  · have hzero : φL (fun i => x (Fin.castAdd n i)) *
        φR (fun j => x (Fin.natAdd m j)) = 0 := hb x hxj
    have hR : (if x (Fin.castAdd n iL) = true ∧ b = true then
          Complex.exp ((θ : ℂ) * Complex.I) * φL (fun i => x (Fin.castAdd n i))
        else φL (fun i => x (Fin.castAdd n i))) *
        φR (fun j => x (Fin.natAdd m j)) = 0 := by
      by_cases hc : x (Fin.castAdd n iL) = true ∧ b = true
      · rw [ite_eq_left hc, mul_assoc, hzero, mul_zero]
      · rw [ite_eq_right hc]
        exact hzero
    rw [hR]
    by_cases h : x (Fin.castAdd n iL) = true ∧ x (Fin.natAdd m jR) = true
    · rw [ite_eq_left h, hzero, mul_zero]
    · rw [ite_eq_right h]
      exact hzero

/-! ### The mirror statements (left endpoint `Z`-pure)

The two qubit positions in T3.1 are symmetric. Rather than re-deriving the
phase computation, we state the mirror in the same tensor-product shape: if the
left endpoint is `Z`-pure, the phase lands on the right factor. -/

/-- The right local factor after a `CZ` whose left endpoint is pinned to `b`. -/
def czRightFactor {n : ℕ} (φR : State n) (jR : Fin n) (b : Bool) : State n :=
  fun c => if c jR = true ∧ b = true then -φR c else φR c

/-- The right local factor after a `CPhase θ` whose left endpoint is pinned
to `b`. -/
def cphaseRightFactor {n : ℕ} (φR : State n) (jR : Fin n) (θ : ℝ) (b : Bool) :
    State n :=
  fun c =>
    if c jR = true ∧ b = true then Complex.exp ((θ : ℂ) * Complex.I) * φR c else φR c

lemma czRightFactor_ne_zero {n : ℕ} (φR : State n) (jR : Fin n) (b : Bool)
    (h : φR ≠ 0) : czRightFactor φR jR b ≠ 0 := by
  intro hz
  apply h
  funext a
  have ha := congrFun hz a
  change φR a = 0
  simp only [czRightFactor, Pi.zero_apply] at ha
  by_cases hc : a jR = true ∧ b = true
  · rw [ite_eq_left hc, neg_eq_zero] at ha
    exact ha
  · rw [ite_eq_right hc] at ha
    exact ha

lemma cphaseRightFactor_ne_zero {n : ℕ} (φR : State n) (jR : Fin n) (θ : ℝ)
    (b : Bool) (h : φR ≠ 0) : cphaseRightFactor φR jR θ b ≠ 0 := by
  intro hz
  apply h
  funext a
  have ha := congrFun hz a
  change φR a = 0
  simp only [cphaseRightFactor, Pi.zero_apply] at ha
  by_cases hc : a jR = true ∧ b = true
  · rw [ite_eq_left hc] at ha
    exact (mul_eq_zero.mp ha).resolve_left (Complex.exp_ne_zero _)
  · rw [ite_eq_right hc] at ha
    exact ha

/-- A `CZ` with a `Z`-pure **left** endpoint keeps the tensor product form. -/
lemma applyCZ_tensorState_of_zPureAt_left {m n : ℕ} (φL : State m) (φR : State n)
    (iL : Fin m) (jR : Fin n) {b : Bool}
    (hb : ∀ x : BitString (m + n), x (Fin.castAdd n iL) ≠ b →
      tensorState φL φR x = 0) :
    applyCZ (Fin.castAdd n iL) (Fin.natAdd m jR) (tensorState φL φR) =
      tensorState φL (czRightFactor φR jR b) := by
  funext x
  unfold applyCZ tensorState czRightFactor leftPart rightPart
  by_cases hxi : x (Fin.castAdd n iL) = b
  · rw [← hxi]
    by_cases h : x (Fin.castAdd n iL) = true ∧ x (Fin.natAdd m jR) = true
    · rw [ite_eq_left h,
        ite_eq_left (show x (Fin.natAdd m jR) = true ∧ x (Fin.castAdd n iL) = true
          from ⟨h.2, h.1⟩)]
      ring
    · rw [ite_eq_right h,
        ite_eq_right (show ¬(x (Fin.natAdd m jR) = true ∧ x (Fin.castAdd n iL) = true)
          from fun hc => h ⟨hc.2, hc.1⟩)]
  · have hzero : φL (fun i => x (Fin.castAdd n i)) *
        φR (fun j => x (Fin.natAdd m j)) = 0 := hb x hxi
    have hR : φL (fun i => x (Fin.castAdd n i)) *
        (if x (Fin.natAdd m jR) = true ∧ b = true then
          -φR (fun j => x (Fin.natAdd m j))
        else φR (fun j => x (Fin.natAdd m j))) = 0 := by
      by_cases hc : x (Fin.natAdd m jR) = true ∧ b = true
      · rw [ite_eq_left hc, mul_neg, hzero, neg_zero]
      · rw [ite_eq_right hc]
        exact hzero
    rw [hR]
    by_cases h : x (Fin.castAdd n iL) = true ∧ x (Fin.natAdd m jR) = true
    · rw [ite_eq_left h, neg_eq_zero]
      exact hzero
    · rw [ite_eq_right h]
      exact hzero

/-- A `CPhase θ` with a `Z`-pure **left** endpoint keeps the tensor product form. -/
lemma applyCPhase_tensorState_of_zPureAt_left {m n : ℕ} (φL : State m)
    (φR : State n) (iL : Fin m) (jR : Fin n) (θ : ℝ) {b : Bool}
    (hb : ∀ x : BitString (m + n), x (Fin.castAdd n iL) ≠ b →
      tensorState φL φR x = 0) :
    applyCPhase (Fin.castAdd n iL) (Fin.natAdd m jR) θ (tensorState φL φR) =
      tensorState φL (cphaseRightFactor φR jR θ b) := by
  funext x
  unfold applyCPhase tensorState cphaseRightFactor leftPart rightPart
  by_cases hxi : x (Fin.castAdd n iL) = b
  · rw [← hxi]
    by_cases h : x (Fin.castAdd n iL) = true ∧ x (Fin.natAdd m jR) = true
    · rw [ite_eq_left h,
        ite_eq_left (show x (Fin.natAdd m jR) = true ∧ x (Fin.castAdd n iL) = true
          from ⟨h.2, h.1⟩)]
      ring
    · rw [ite_eq_right h,
        ite_eq_right (show ¬(x (Fin.natAdd m jR) = true ∧ x (Fin.castAdd n iL) = true)
          from fun hc => h ⟨hc.2, hc.1⟩)]
  · have hzero : φL (fun i => x (Fin.castAdd n i)) *
        φR (fun j => x (Fin.natAdd m j)) = 0 := hb x hxi
    have hR : φL (fun i => x (Fin.castAdd n i)) *
        (if x (Fin.natAdd m jR) = true ∧ b = true then
          Complex.exp ((θ : ℂ) * Complex.I) * φR (fun j => x (Fin.natAdd m j))
        else φR (fun j => x (Fin.natAdd m j))) = 0 := by
      by_cases hc : x (Fin.natAdd m jR) = true ∧ b = true
      · rw [ite_eq_left hc,
          show φL (fun i => x (Fin.castAdd n i)) *
              (Complex.exp ((θ : ℂ) * Complex.I) * φR (fun j => x (Fin.natAdd m j))) =
            Complex.exp ((θ : ℂ) * Complex.I) *
              (φL (fun i => x (Fin.castAdd n i)) * φR (fun j => x (Fin.natAdd m j))) by ring,
          hzero, mul_zero]
      · rw [ite_eq_right hc]
        exact hzero
    rw [hR]
    by_cases h : x (Fin.castAdd n iL) = true ∧ x (Fin.natAdd m jR) = true
    · rw [ite_eq_left h, hzero, mul_zero]
    · rw [ite_eq_right h]
      exact hzero

/-! ## 3. Rank-one cuts after a single crossing-edge gate -/

/-- **C1 sufficiency, one `CZ` edge**: a `CZ` on a crossing edge with a `Z`-pure
right endpoint preserves the product form across the cut `leftBits m n`. -/
theorem isRankOneCut_applyCZ_of_isZPureAt {m n : ℕ} (φL : State m)
    (φR : State n) (iL : Fin m) (jR : Fin n)
    (hL : φL ≠ 0) (hR : φR ≠ 0)
    (hZ : IsZPureAt (tensorState φL φR) (Fin.natAdd m jR)) :
    IsRankOneCut
      (applyCZ (Fin.castAdd n iL) (Fin.natAdd m jR) (tensorState φL φR))
      (leftBits m n) := by
  obtain ⟨b, hb⟩ := hZ
  rw [applyCZ_tensorState_of_zPureAt φL φR iL jR hb]
  exact isRankOneCut_tensorState (czLeftFactor φL iL b) φR
    (czLeftFactor_ne_zero φL iL b hL) hR

/-- **C1 sufficiency, one `CPhase` edge** (unitary, arbitrary angle). -/
theorem isRankOneCut_applyCPhase_of_isZPureAt {m n : ℕ} (φL : State m)
    (φR : State n) (iL : Fin m) (jR : Fin n) (θ : ℝ)
    (hL : φL ≠ 0) (hR : φR ≠ 0)
    (hZ : IsZPureAt (tensorState φL φR) (Fin.natAdd m jR)) :
    IsRankOneCut
      (applyCPhase (Fin.castAdd n iL) (Fin.natAdd m jR) θ (tensorState φL φR))
      (leftBits m n) := by
  obtain ⟨b, hb⟩ := hZ
  rw [applyCPhase_tensorState_of_zPureAt φL φR iL jR θ hb]
  exact isRankOneCut_tensorState (cphaseLeftFactor φL iL θ b) φR
    (cphaseLeftFactor_ne_zero φL iL θ b hL) hR

/-- The mirror of `isRankOneCut_applyCZ_of_isZPureAt`: a `Z`-pure **left**
endpoint also suffices. -/
theorem isRankOneCut_applyCZ_of_isZPureAt_left {m n : ℕ} (φL : State m)
    (φR : State n) (iL : Fin m) (jR : Fin n)
    (hL : φL ≠ 0) (hR : φR ≠ 0)
    (hZ : IsZPureAt (tensorState φL φR) (Fin.castAdd n iL)) :
    IsRankOneCut
      (applyCZ (Fin.castAdd n iL) (Fin.natAdd m jR) (tensorState φL φR))
      (leftBits m n) := by
  obtain ⟨b, hb⟩ := hZ
  rw [applyCZ_tensorState_of_zPureAt_left φL φR iL jR hb]
  exact isRankOneCut_tensorState φL (czRightFactor φR jR b) hL
    (czRightFactor_ne_zero φR jR b hR)

/-- The mirror of `isRankOneCut_applyCPhase_of_isZPureAt`. -/
theorem isRankOneCut_applyCPhase_of_isZPureAt_left {m n : ℕ} (φL : State m)
    (φR : State n) (iL : Fin m) (jR : Fin n) (θ : ℝ)
    (hL : φL ≠ 0) (hR : φR ≠ 0)
    (hZ : IsZPureAt (tensorState φL φR) (Fin.castAdd n iL)) :
    IsRankOneCut
      (applyCPhase (Fin.castAdd n iL) (Fin.natAdd m jR) θ (tensorState φL φR))
      (leftBits m n) := by
  obtain ⟨b, hb⟩ := hZ
  rw [applyCPhase_tensorState_of_zPureAt_left φL φR iL jR θ hb]
  exact isRankOneCut_tensorState φL (cphaseRightFactor φR jR θ b) hL
    (cphaseRightFactor_ne_zero φR jR θ b hR)

/-- `Z`-purity transfers from `tensorState φL φR` to
`tensorState φL (czRightFactor φR jR b)`. -/
lemma tensorState_czRightFactor_eq {m n : ℕ} (φL : State m) (φR : State n)
    (jR : Fin n) (b : Bool) (x : BitString (m + n)) :
    tensorState φL (czRightFactor φR jR b) x =
      (if x (Fin.natAdd m jR) = true ∧ b = true then -1 else 1) *
        tensorState φL φR x := by
  unfold tensorState czRightFactor leftPart rightPart
  by_cases hc : x (Fin.natAdd m jR) = true ∧ b = true <;>
    simp [hc]

lemma isZPureAt_tensorState_czRightFactor {m n : ℕ} {φL : State m} {φR : State n}
    {jR : Fin n} {b : Bool} {v : Fin (m + n)}
    (h : IsZPureAt (tensorState φL φR) v) :
    IsZPureAt (tensorState φL (czRightFactor φR jR b)) v := by
  obtain ⟨b0, hb0⟩ := h
  refine ⟨b0, fun x hx => ?_⟩
  rw [tensorState_czRightFactor_eq, hb0 x hx, mul_zero]

/-- A position in the left block is a `Fin.castAdd`. -/
lemma exists_castAdd_of_mem_leftBits {m n : ℕ} {q : Fin (m + n)}
    (h : q ∈ leftBits m n) : ∃ i : Fin m, q = Fin.castAdd n i := by
  rw [mem_leftBits] at h
  exact ⟨⟨q.val, h⟩, Fin.ext rfl⟩

/-- A position outside the left block is a `Fin.natAdd`. -/
lemma exists_natAdd_of_not_mem_leftBits {m n : ℕ} {q : Fin (m + n)}
    (h : q ∉ leftBits m n) : ∃ j : Fin n, q = Fin.natAdd m j := by
  rw [mem_leftBits] at h
  have hq : m ≤ q.val := by omega
  refine ⟨⟨q.val - m, by omega⟩, Fin.ext ?_⟩
  simp [Fin.natAdd]
  omega

/-! ## 4. A whole `CZ` layer

The single-edge statement iterates over a finite set of crossing edges: a
diagonal phase on one side keeps the product form, and `Z`-purity is preserved
by multiplying with any diagonal factor (`isZPureAt_mul`). Every edge is
oriented left-to-right, so each gate has the shape handled above. -/

/-- **C1 sufficiency for a whole `CZ` layer** (one-sided form). If every edge of
the layer crosses the cut left-to-right and has at least one `Z`-pure endpoint
at the input, then the layer output is again a tensor product across the cut. -/
theorem exists_tensorState_applyCZLayer {m n : ℕ}
    (M : Finset (Fin (m + n) × Fin (m + n))) (φL : State m) (φR : State n)
    (hcross : ∀ e ∈ M, e.1 ∈ leftBits m n ∧ e.2 ∉ leftBits m n)
    (hZ : ∀ e ∈ M,
      IsZPureAt (tensorState φL φR) e.1 ∨ IsZPureAt (tensorState φL φR) e.2)
    (hL : φL ≠ 0) (hR : φR ≠ 0) :
    ∃ φL' : State m, ∃ φR' : State n,
      φL' ≠ 0 ∧ φR' ≠ 0 ∧
        applyCZLayer M (tensorState φL φR) = tensorState φL' φR' := by
  classical
  induction M using Finset.induction_on generalizing φL φR with
  | empty =>
      exact ⟨φL, φR, hL, hR, by rw [applyCZLayer_empty]⟩
  | insert e M he ih =>
      obtain ⟨e1, e2⟩ := e
      obtain ⟨hi, hj⟩ := hcross (e1, e2) (Finset.mem_insert_self (e1, e2) M)
      obtain ⟨iL, rfl⟩ := exists_castAdd_of_mem_leftBits hi
      obtain ⟨jR, rfl⟩ := exists_natAdd_of_not_mem_leftBits hj
      have hcross' : ∀ f ∈ M, f.1 ∈ leftBits m n ∧ f.2 ∉ leftBits m n :=
        fun f hf => hcross f (Finset.mem_insert_of_mem hf)
      have hZe : IsZPureAt (tensorState φL φR) (Fin.castAdd n iL) ∨
          IsZPureAt (tensorState φL φR) (Fin.natAdd m jR) :=
        hZ (Fin.castAdd n iL, Fin.natAdd m jR) (Finset.mem_insert_self _ M)
      rw [applyCZLayer_insert M (Fin.castAdd n iL, Fin.natAdd m jR) he]
      rcases hZe with hpure | hpure
      · obtain ⟨b, hb⟩ := hpure
        rw [applyCZ_tensorState_of_zPureAt_left φL φR iL jR hb]
        have hZ' : ∀ f ∈ M,
            IsZPureAt (tensorState φL (czRightFactor φR jR b)) f.1 ∨
              IsZPureAt (tensorState φL (czRightFactor φR jR b)) f.2 := by
          intro f hf
          rcases hZ f (Finset.mem_insert_of_mem hf) with h | h
          · exact Or.inl (isZPureAt_tensorState_czRightFactor h)
          · exact Or.inr (isZPureAt_tensorState_czRightFactor h)
        exact ih φL (czRightFactor φR jR b) hcross' hZ' hL
          (czRightFactor_ne_zero φR jR b hR)
      · obtain ⟨b, hb⟩ := hpure
        rw [applyCZ_tensorState_of_zPureAt φL φR iL jR hb]
        have hZ' : ∀ f ∈ M,
            IsZPureAt (tensorState (czLeftFactor φL iL b) φR) f.1 ∨
              IsZPureAt (tensorState (czLeftFactor φL iL b) φR) f.2 := by
          intro f hf
          rcases hZ f (Finset.mem_insert_of_mem hf) with h | h
          · exact Or.inl (isZPureAt_tensorState_czLeftFactor h)
          · exact Or.inr (isZPureAt_tensorState_czLeftFactor h)
        exact ih (czLeftFactor φL iL b) φR hcross' hZ'
          (czLeftFactor_ne_zero φL iL b hL) hR

/-- **C1 sufficiency for a whole `CZ` layer, rank-one form.** -/
theorem isRankOneCut_applyCZLayer {m n : ℕ}
    (M : Finset (Fin (m + n) × Fin (m + n))) (φL : State m) (φR : State n)
    (hcross : ∀ e ∈ M, e.1 ∈ leftBits m n ∧ e.2 ∉ leftBits m n)
    (hZ : ∀ e ∈ M,
      IsZPureAt (tensorState φL φR) e.1 ∨ IsZPureAt (tensorState φL φR) e.2)
    (hL : φL ≠ 0) (hR : φR ≠ 0) :
    IsRankOneCut (applyCZLayer M (tensorState φL φR)) (leftBits m n) := by
  obtain ⟨φL', φR', hL', hR', heq⟩ :=
    exists_tensorState_applyCZLayer M φL φR hcross hZ hL hR
  rw [heq]
  exact isRankOneCut_tensorState φL' φR' hL' hR'

/-! ## 5. Consistency checks

The two-bit instance `m = n = 1` with `leftBits 1 1 = {0}` and the right factor
pinned to `|1⟩`: `CZ` and `CPhase` on the crossing edge `(0,1)` keep the cut
rank one. -/

/-- `leftBits 1 1` is the singleton `{0}` on the two-bit register. -/
lemma leftBits_one_one : (leftBits 1 1 : Finset (Fin 2)) = {0} := by
  ext q
  rw [mem_leftBits, Finset.mem_singleton]
  constructor
  · intro h
    exact Fin.ext (by simpa using h)
  · intro h
    rw [h]
    simp

/-- The `|1⟩`-pinned one-bit factor. -/
def pinnedOne : State 1 := fun b => if b 0 = true then 1 else 0

/-- The constant-one one-bit state is nonzero. -/
lemma constOne_ne_zero {m : ℕ} : (fun _ : BitString m => (1 : ℂ)) ≠ 0 := by
  intro h
  have := congrFun h (fun _ => false)
  exact one_ne_zero this

lemma pinnedOne_ne_zero : pinnedOne ≠ 0 := by
  intro h
  have := congrFun h (fun _ => true)
  simp [pinnedOne] at this

lemma pinnedOne_zPure :
    IsZPureAt (tensorState (fun _ : BitString 1 => (1 : ℂ)) pinnedOne)
      (Fin.natAdd 1 0) := by
  refine ⟨true, fun x hx => ?_⟩
  unfold tensorState leftPart rightPart pinnedOne
  rw [ite_eq_right (by simpa using hx)]
  ring

example :
    IsRankOneCut
      (applyCZ (0 : Fin 2) (1 : Fin 2)
        (tensorState (fun _ : BitString 1 => (1 : ℂ)) pinnedOne))
      (leftBits 1 1) :=
  isRankOneCut_applyCZ_of_isZPureAt _ _ 0 0 constOne_ne_zero pinnedOne_ne_zero
    pinnedOne_zPure

example :
    IsRankOneCut
      (applyCPhase (0 : Fin 2) (1 : Fin 2) Real.pi
        (tensorState (fun _ : BitString 1 => (1 : ℂ)) pinnedOne))
      (leftBits 1 1) :=
  isRankOneCut_applyCPhase_of_isZPureAt _ _ 0 0 Real.pi constOne_ne_zero
    pinnedOne_ne_zero pinnedOne_zPure

end

end QuantumComplexityTheory.Shallow2DBoundary
