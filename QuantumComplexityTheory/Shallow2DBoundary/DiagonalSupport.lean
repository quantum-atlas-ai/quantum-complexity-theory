import QuantumComplexityTheory.Shallow2DBoundary.SingleCrossing

/-!

# L9.2: diagonal gates do not change the computational-basis support

Source: the research draft §1.4
(also `PAPER-STRUCTURED-v20.md` §9.16.1), inventory row `L9.2`.

`CZ` and `CPhase` are diagonal in the computational basis with nonzero
eigenvalues: they multiply every basis amplitude by a nonzero phase. Hence the
set of basis strings on which the amplitude is nonzero — the *support* of the
state — is unchanged. This file formalizes the support bookkeeping for

* a single `CZ` gate (`support_applyCZ`),
* a single `CPhase` gate at an arbitrary angle (`support_applyCPhase`),
* a whole `CZ` layer and a whole `CPhase` layer (`support_applyCZLayer`,
  `support_applyCPhaseLayer`),
* the generic diagonal layer (`support_applyDiagonalLayer`),
* any layer whose gates are all `CZ`/`CPhase` (`support_applyLayer_of_isDiagonal`),
* any circuit whose layers are all of that form
  (`support_applyCircuit_of_isDiagonal`).

This is only the support statement. It does **not** identify the affine spaces
`A`, `B`, the stabilizer groups `W_A`, `W_B`, or `G_u`; see `README.md` for the
exact boundary.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. The computational-basis support -/

/-- The computational-basis support of a state: the basis strings with nonzero
amplitude. -/
def support {n : ℕ} (ψ : State n) : Finset (BitString n) :=
  Finset.univ.filter (fun x => ψ x ≠ 0)

lemma mem_support {n : ℕ} {ψ : State n} {x : BitString n} :
    x ∈ support ψ ↔ ψ x ≠ 0 := by
  simp [support]

/-- Two states have the same support exactly when their amplitudes vanish at the
same basis strings. -/
lemma support_eq_iff {n : ℕ} {ψ φ : State n} :
    support ψ = support φ ↔ ∀ x, ψ x ≠ 0 ↔ φ x ≠ 0 := by
  constructor
  · intro h x
    rw [← mem_support, ← mem_support, h]
  · intro h
    ext x
    simp [mem_support, h x]

/-- The support is empty exactly when the state is identically zero. -/
lemma support_eq_empty_iff {n : ℕ} {ψ : State n} :
    support ψ = ∅ ↔ ∀ x, ψ x = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h x
    by_contra hx
    exact h x (mem_support.mpr hx)
  · intro h x hx
    exact (mem_support.mp hx) (h x)

/-! ## 2. A generic diagonal layer -/

/-- A diagonal layer: an arbitrary complex factor at every basis string. A gate
layer is diagonal in the computational basis precisely when it acts this way. -/
abbrev DiagonalLayer (n : ℕ) := BitString n → ℂ

/-- Apply a diagonal layer: multiply every basis amplitude by its factor. -/
def applyDiagonalLayer {n : ℕ} (d : DiagonalLayer n) (ψ : State n) : State n :=
  fun x => d x * ψ x

/-- **Nonzero diagonal layers preserve the support.** This is the general form of
L9.2; the `CZ`/`CPhase` statements below are instances. -/
lemma support_applyDiagonalLayer {n : ℕ} (d : DiagonalLayer n) (ψ : State n)
    (hd : ∀ x, d x ≠ 0) :
    support (applyDiagonalLayer d ψ) = support ψ := by
  unfold support applyDiagonalLayer
  refine Finset.filter_congr (fun x _ => ?_)
  rw [mul_ne_zero_iff]
  simp [hd x]

/-! ## 3. Single gates: `CZ` and `CPhase` -/

/-- `CZ` is pointwise multiplication by `-1` on the `|11⟩` component and by `1`
elsewhere. -/
lemma applyCZ_eq_diagonal {n : ℕ} (i j : Fin n) (ψ : State n) :
    applyCZ i j ψ = applyDiagonalLayer
      (fun x : BitString n => if x i = true ∧ x j = true then (-1 : ℂ) else 1) ψ := by
  funext x
  unfold applyCZ applyDiagonalLayer
  by_cases h : x i = true ∧ x j = true <;> simp [h]

/-- **`CZ` does not change the computational-basis support** (L9.2). -/
lemma support_applyCZ {n : ℕ} (i j : Fin n) (ψ : State n) :
    support (applyCZ i j ψ) = support ψ := by
  rw [applyCZ_eq_diagonal]
  apply support_applyDiagonalLayer
  intro x
  by_cases h : x i = true ∧ x j = true <;> simp [h]

/-- The `CPhase` phase `e^{iθ}` is nonzero for every real angle. -/
lemma exp_mul_I_ne_zero (θ : ℝ) : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
  Complex.exp_ne_zero _

/-- `CPhase` is pointwise multiplication by `e^{iθ}` on the `|11⟩` component and
by `1` elsewhere. -/
lemma applyCPhase_eq_diagonal {n : ℕ} (i j : Fin n) (θ : ℝ) (ψ : State n) :
    applyCPhase i j θ ψ = applyDiagonalLayer
      (fun x : BitString n =>
        if x i = true ∧ x j = true then Complex.exp ((θ : ℂ) * Complex.I) else 1) ψ := by
  funext x
  unfold applyCPhase applyDiagonalLayer
  by_cases h : x i = true ∧ x j = true <;> simp [h]

/-- **`CPhase` does not change the computational-basis support**, at any angle
(L9.2). The required nonvanishing of `e^{iθ}` is discharged by
`exp_mul_I_ne_zero`. -/
lemma support_applyCPhase {n : ℕ} (i j : Fin n) (θ : ℝ) (ψ : State n) :
    support (applyCPhase i j θ ψ) = support ψ := by
  rw [applyCPhase_eq_diagonal]
  apply support_applyDiagonalLayer
  intro x
  by_cases h : x i = true ∧ x j = true <;> simp [h]

/-! ## 4. Whole `CZ` / `CPhase` layers -/

/-- The `CZ` layer phase of `SingleCrossing.lean` is nonzero at every basis
string: it is a product of factors `-1` and `1`. -/
lemma czPhase_ne_zero {n : ℕ} (M : Finset (Fin n × Fin n)) (x : BitString n) :
    czPhase M x ≠ 0 := by
  unfold czPhase
  rw [Finset.prod_ne_zero_iff]
  intro e _
  by_cases h : x e.1 = true ∧ x e.2 = true <;> simp [h]

/-- **A `CZ` layer preserves the support.** -/
lemma support_applyCZLayer {n : ℕ} (M : Finset (Fin n × Fin n)) (ψ : State n) :
    support (applyCZLayer M ψ) = support ψ := by
  have h : applyCZLayer M ψ = applyDiagonalLayer (czPhase M) ψ := rfl
  rw [h]
  exact support_applyDiagonalLayer _ _ (czPhase_ne_zero M)

/-- The phase picked up by a `CPhase` layer of uniform angle `θ` on the edge set
`M`. -/
def cphaseLayerPhase {n : ℕ} (M : Finset (Fin n × Fin n)) (θ : ℝ) :
    DiagonalLayer n :=
  fun x => ∏ e ∈ M,
    (if x e.1 = true ∧ x e.2 = true then Complex.exp ((θ : ℂ) * Complex.I) else 1)

/-- A `CPhase` layer of uniform angle `θ` on the edge set `M`. -/
def applyCPhaseLayer {n : ℕ} (M : Finset (Fin n × Fin n)) (θ : ℝ)
    (ψ : State n) : State n :=
  applyDiagonalLayer (cphaseLayerPhase M θ) ψ

lemma cphaseLayerPhase_ne_zero {n : ℕ} (M : Finset (Fin n × Fin n)) (θ : ℝ)
    (x : BitString n) :
    cphaseLayerPhase M θ x ≠ 0 := by
  unfold cphaseLayerPhase
  rw [Finset.prod_ne_zero_iff]
  intro e _
  by_cases h : x e.1 = true ∧ x e.2 = true <;> simp [h]

/-- **A `CPhase` layer preserves the support**, at any uniform angle (L9.2). -/
lemma support_applyCPhaseLayer {n : ℕ} (M : Finset (Fin n × Fin n)) (θ : ℝ)
    (ψ : State n) :
    support (applyCPhaseLayer M θ ψ) = support ψ := by
  unfold applyCPhaseLayer
  exact support_applyDiagonalLayer _ _ (cphaseLayerPhase_ne_zero M θ)

/-! ## 5. Layers and circuits made only of `CZ`/`CPhase` -/

/-- A gate is diagonal when it is `CZ` or `CPhase`; the single-qubit gates are
not diagonal in the computational basis. -/
def Gate.IsDiagonal {n : ℕ} : Gate n → Prop
  | Gate.CZ _ _ => True
  | Gate.CPhase _ _ _ => True
  | Gate.H _ => False
  | Gate.RY _ _ => False
  | Gate.RZ _ _ => False

/-- A list of gates is diagonal when every gate in it is `CZ` or `CPhase`. This
is the predicate on the underlying list of a `Layer n`. -/
def layerIsDiagonal {n : ℕ} (L : List (Gate n)) : Prop :=
  ∀ g ∈ L, Gate.IsDiagonal g

/-- A circuit is diagonal when every layer is diagonal. -/
def circuitIsDiagonal {n : ℕ} (C : List (Layer n)) : Prop :=
  ∀ L ∈ C, layerIsDiagonal L

/-- A diagonal gate preserves the support. -/
lemma support_applyGate_of_isDiagonal {n : ℕ} {g : Gate n} {ψ : State n}
    (hg : Gate.IsDiagonal g) :
    support (applyGate g ψ) = support ψ := by
  cases g with
  | H i => exact absurd hg (by simp [Gate.IsDiagonal])
  | RY i θ => exact absurd hg (by simp [Gate.IsDiagonal])
  | RZ i φ => exact absurd hg (by simp [Gate.IsDiagonal])
  | CZ i j => exact support_applyCZ i j ψ
  | CPhase i j θ => exact support_applyCPhase i j θ ψ

/-- **A layer consisting only of `CZ`/`CPhase` gates preserves the support.** -/
lemma support_applyLayer_of_isDiagonal {n : ℕ} (L : List (Gate n)) (ψ : State n)
    (hL : layerIsDiagonal L) :
    support (applyLayer L ψ) = support ψ := by
  induction L with
  | nil => simp [applyLayer]
  | cons g t ih =>
      have hg : Gate.IsDiagonal g := hL g (by simp)
      have ht : layerIsDiagonal t := fun g' h => hL g' (by simp [h])
      change support (applyGate g (applyLayer t ψ)) = support ψ
      rw [support_applyGate_of_isDiagonal hg, ih ht]

/-- **A circuit whose layers are all `CZ`/`CPhase` preserves the support**, for
every input state. This is the layer-sequence form of L9.2. -/
theorem support_applyCircuit_of_isDiagonal {n : ℕ} (C : List (Layer n)) (ψ : State n)
    (hC : circuitIsDiagonal C) :
    support (applyCircuit C ψ) = support ψ := by
  induction C with
  | nil => simp [applyCircuit]
  | cons L t ih =>
      have hL : layerIsDiagonal L := hC L (by simp)
      have ht : circuitIsDiagonal t := fun L' hL' => hC L' (by simp [hL'])
      change support (applyLayer L (applyCircuit t ψ)) = support ψ
      rw [support_applyLayer_of_isDiagonal L _ hL, ih ht]

/-! ## 6. Consistency checks -/

/-- `CZ` and `CPhase` at angle `π` have the same action, hence the same support
bookkeeping. -/
example {n : ℕ} (i j : Fin n) (ψ : State n) :
    support (applyCPhase i j Real.pi ψ) = support (applyCZ i j ψ) := by
  rw [applyCPhase_pi]

/-- A two-qubit product state supported on `{00, 10}` keeps its two-element
support after a `CZ` layer on the edge `(0,1)`. -/
example : (support (applyCZLayer
    ({(0, 1)} : Finset (Fin 2 × Fin 2))
    (fun x : BitString 2 => if x 0 = true then (1 : ℂ) else 0))).card = 2 := by
  rw [support_applyCZLayer]
  rw [show support (fun x : BitString 2 => if x 0 = true then (1 : ℂ) else 0) =
      (Finset.univ.filter (fun x : BitString 2 => x 0 = true)) from ?_]
  · decide
  · ext x
    simp [support]

end

end QuantumComplexityTheory.Shallow2DBoundary
