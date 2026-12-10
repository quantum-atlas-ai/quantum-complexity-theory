import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.Rank
import QuantumComplexityTheory.Shallow2DBoundary.EvenBond

/-!

# Bond bound by the number of crossing `CZ` gates (source P22-1 / inventory `P9.55`)

This file formalizes the **cut-rank half** of Proposition P9.55 of
the research draft (§9.28.2,
source document P22-1): for a circuit of `CZ` gates and arbitrary single-qubit
gates, the Schmidt rank across a cut `S | Sᶜ` is at most `2 ^ w`, where `w` is
the total number of `CZ` gates of the **whole circuit** whose two qubits
straddle the cut.

Modeling choices (matching `Basic.lean`):

* `Circuit n = List (Layer n)` and `Layer n = List (Gate n)`; `applyCircuit`
  folds the layers and `applyLayer` folds the gates of one layer;
* the count `crossingCZ C S` is the number of `CZ` gate *occurrences* of the
  whole circuit — every layer contributes, and a repeated edge counts once per
  occurrence — whose two qubits lie on opposite sides of `S` (the predicate
  `crossesDecide` of `EvenBond.lean`);
* the cut rank is `cutRank ψ S`, the rank of the cut matrix `cutMatrix ψ S`.

Main results:

* `cutRank_applyGate_le_two_pow` : one gate at most doubles the cut rank, the
  exponent being `1` for a crossing `CZ`/`CPhase` and `0` otherwise;
* `cutRank_applyLayer_le_two_pow` and `cutRank_applyCircuit_le_two_pow` : the
  bound by `2 ^ (crossing count)`, by induction on the list of gates / layers;
* `cutRank_applyCircuit_le_two_pow_crossing` : the `CZ`-counted statement
  `cutRank (applyCircuit C ψ) S ≤ 2 ^ crossingCZ C S * cutRank ψ S` for circuits
  without `CPhase` gates;
* `cutRank_applyCircuit_allZero_le_two_pow_crossing` : a product input gives
  `cutRank ≤ 2 ^ crossingCZ C S`;
* `cutRank_brickworkHVH_allZero_le_two_pow_crossing` : the depth-three `H,V,H`
  case `[hadamardLayer, czLayer pairs, hadamardLayer]`, where the exponent is the
  number of pairs of the CZ matching that straddle the cut;
* `cutRank_stepCircuitApply_allZero_le_two_pow` : the same bound for the gate
  model of P9.55 — **arbitrary** single-qubit matrices (`Step.oneq U i`) and
  `CZ` gates, arbitrary depth, arbitrary cut and a product input;
* `not_cutRank_applyCircuit_le_two_pow_crossing` : the `CircuitNoCPhase`
  hypothesis is necessary — one crossing `CPhase 0 1 π` on the constant product
  state already breaks the `CZ`-counted bound (cut matrix `[[1,1],[1,-1]]`,
  rank `2`, `crossingCZ = 0`);
* **stage 2t, `Gate`/step bridging**: `GateStep`, `Gate.toGateStep` /
  `toGateStepLayer` / `toGateStepCircuit`, semantic agreement
  `applyCircuit_eq_gateStepCircuitApply`
  (`applyCircuit C ψ = gateStepCircuitApply (toGateStepCircuit C) ψ`), the
  step-level bound `cutRank_gateStepCircuitApply_le_two_pow`, its `Circuit`
  images `cutRank_applyCircuit_le_two_pow_crossing2q_viaGateSteps`,
  `cutRank_applyCircuit_le_two_pow_cz_add_cphase` (the displayed counting
  conversion) and `cutRank_applyCircuit_le_two_pow_crossing_viaGateSteps` (the
  `CZ`-counted form under `CircuitNoCPhase`), the count identity
  `gateStepCircuitCrossing_toGateStepCircuit`, the split formula
  `crossing2q_eq_crossingCZ_add_crossingCPhase`, the embedding `Step.toGateStep`
  of the earlier step language, and `crossing2q_cphasePi_bound_attained` (the
  `CPhase π` counterexample attains the two-qubit count). The translated step
  language is `GateStep` rather than `Step` because a `CPhase` is not a single
  one-qubit-or-`CZ` step, and compiling it into `CZ`s would count one crossing
  `CPhase` as two crossing `CZ` steps; the exact one-step-per-gate counting is
  what keeps the exponent `crossing2q`;
* **bond vocabulary**: `bondAt ψ S = cutRank ψ S` is the Schmidt-rank bond
  across the cut, and `bondAt_applyCircuit_le_two_pow_crossing2q` /
  `bondAt_applyCircuit_allZero_le_two_pow_crossing2q` restate the bounds above
  as the per-cut `χ ≤ 2 ^ w` statement of P9.55. These are direct renamings of
  the cut-rank bounds: no MPS construction is used, and the explicit MPS of
  the auxiliary `QCircuitBond.lean` is independent of this bound.

**Scope caveat (`CPhase`).** The `Gate` type also contains `CPhase i j θ` with
an arbitrary angle. A crossing `CPhase` can also double the cut rank, but it is
*not* counted by `crossingCZ`; with the literal `CZ`-only count the main
statement therefore needs a `CPhase`-free hypothesis
(`CircuitNoCPhase`). The unconditional statement with all crossing two-qubit
gates counted is `crossing2q` / `cutRank_applyCircuit_le_two_pow_crossing2q`.
Concretely, `not_cutRank_applyCircuit_le_two_pow_crossing` shows that a single
crossing `CPhase 0 1 π` on the constant product state violates the `CZ`-counted
bound: the cut matrix is `[[1,1],[1,-1]]` (rank `2`) while `crossingCZ = 0`.
The same gate is semantically a `CZ` gate (`applyCPhase_pi`), so the obstacle is
purely the counting convention.

What is *not* claimed: no lower bound (the bound need not be attained), no
statement about circuits with `CPhase` in terms of the `CZ`-only count. Once
the bond dimension is read as the Schmidt rank (`bondAt = cutRank`), the bound
is the per-cut `χ_k ≤ 2 ^ {w_k}` of P9.55; the explicit MPS construction in
`QCircuitBond.lean` is an auxiliary result and is not needed for this bound.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped Matrix

/-! ### Single-qubit layers: the crossing count of one gate -/

/-- `true` iff the gate is a `CPhase`, the only two-qubit gate family that the
`CZ`-only crossing count does not see. -/
def isCPhaseGate {n : ℕ} : Gate n → Bool
  | Gate.CPhase _ _ _ => true
  | _ => false

/-- The number of crossing `CZ` gates of a single gate: `1` for a `CZ` whose two
qubits straddle the cut, `0` for every other gate. -/
def gateCZCrossing {n : ℕ} (S : Finset (Fin n)) : Gate n → ℕ
  | Gate.CZ i j => if crossesDecide S (i, j) then 1 else 0
  | _ => 0

/-- The number of crossing two-qubit gates (`CZ` and `CPhase`) of a single gate. -/
def gate2qCrossing {n : ℕ} (S : Finset (Fin n)) : Gate n → ℕ
  | Gate.CZ i j => if crossesDecide S (i, j) then 1 else 0
  | Gate.CPhase i j _ => if crossesDecide S (i, j) then 1 else 0
  | _ => 0

/-- Every crossing `CZ` is a crossing two-qubit gate. -/
lemma gateCZCrossing_le_gate2qCrossing {n : ℕ} (S : Finset (Fin n)) (g : Gate n) :
    gateCZCrossing S g ≤ gate2qCrossing S g := by
  cases g with
  | H i => exact le_rfl
  | RY i θ => exact le_rfl
  | RZ i φ => exact le_rfl
  | CZ i j => exact le_rfl
  | CPhase i j θ => exact Nat.zero_le _

/-- A gate that is not a `CPhase` has the same `CZ`-only and two-qubit crossing
count. -/
lemma gate2qCrossing_eq_gateCZCrossing {n : ℕ} {S : Finset (Fin n)} {g : Gate n}
    (h : isCPhaseGate g = false) : gate2qCrossing S g = gateCZCrossing S g := by
  cases g with
  | H i => rfl
  | RY i θ => rfl
  | RZ i φ => rfl
  | CZ i j => rfl
  | CPhase i j θ => simp [isCPhaseGate] at h

/-! ### Predicates for `CPhase`-free layers and circuits -/

/-- A layer contains no `CPhase` gate. (Stated on `List (Gate n)`: `Layer` is a
plain `def`, so the `∈` notation would not find its `Membership` instance.) -/
def LayerNoCPhase {n : ℕ} (L : List (Gate n)) : Prop := ∀ g ∈ L, isCPhaseGate g = false

/-- A circuit contains no `CPhase` gate. -/
def CircuitNoCPhase {n : ℕ} (C : List (Layer n)) : Prop := ∀ L ∈ C, LayerNoCPhase L

lemma layerNoCPhase_of_map_cz {n : ℕ} (pairs : List (Fin n × Fin n)) :
    LayerNoCPhase (czLayer pairs) := by
  intro g hg
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
  rfl

lemma layerNoCPhase_of_map_hadamard {n : ℕ} (l : List (Fin n)) :
    LayerNoCPhase (l.map Gate.H) := by
  intro g hg
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
  rfl

/-! ### Counting crossing gates of a layer and of a circuit -/

/-- The total crossing count of a layer, with the per-gate count `w`. -/
def layerCrossing {n : ℕ} (w : Gate n → ℕ) : Layer n → ℕ
  | [] => 0
  | g :: t => w g + layerCrossing w t

/-- The total crossing count of a circuit: the sum of the layer counts. This is
the count of **all** gate occurrences of the circuit, not of a single layer. -/
def circuitCrossing {n : ℕ} (w : Gate n → ℕ) : Circuit n → ℕ
  | [] => 0
  | L :: t => layerCrossing w L + circuitCrossing w t

/-- The number of `CZ` gate occurrences of the whole circuit that straddle `S`. -/
def crossingCZ {n : ℕ} (C : Circuit n) (S : Finset (Fin n)) : ℕ :=
  circuitCrossing (gateCZCrossing S) C

/-- The number of two-qubit gate occurrences (`CZ` or `CPhase`) of the whole
circuit that straddle `S`. -/
def crossing2q {n : ℕ} (C : Circuit n) (S : Finset (Fin n)) : ℕ :=
  circuitCrossing (gate2qCrossing S) C

lemma layerCrossing_eq_zero_of_forall {n : ℕ} (w : Gate n → ℕ) (L : List (Gate n))
    (h : ∀ g ∈ L, w g = 0) : layerCrossing w L = 0 := by
  induction L with
  | nil => rfl
  | cons g t ih =>
      rw [layerCrossing, h g (by simp), ih (fun g' hg' => h g' (by simp [hg'])), Nat.zero_add]

/-- The crossing count of the whole circuit splits over an append. -/
lemma circuitCrossing_append {n : ℕ} (w : Gate n → ℕ) (C₁ C₂ : List (Layer n)) :
    circuitCrossing w (C₁ ++ C₂) = circuitCrossing w C₁ + circuitCrossing w C₂ := by
  induction C₁ with
  | nil => rw [List.nil_append, circuitCrossing, Nat.zero_add]
  | cons L t ih =>
      show layerCrossing w L + circuitCrossing w (t ++ C₂) =
        (layerCrossing w L + circuitCrossing w t) + circuitCrossing w C₂
      rw [ih]
      omega

lemma crossingCZ_append {n : ℕ} (C₁ C₂ : List (Layer n)) (S : Finset (Fin n)) :
    crossingCZ (C₁ ++ C₂) S = crossingCZ C₁ S + crossingCZ C₂ S :=
  circuitCrossing_append (gateCZCrossing S) C₁ C₂

lemma crossing2q_append {n : ℕ} (C₁ C₂ : List (Layer n)) (S : Finset (Fin n)) :
    crossing2q (C₁ ++ C₂) S = crossing2q C₁ S + crossing2q C₂ S :=
  circuitCrossing_append (gate2qCrossing S) C₁ C₂

lemma layerCrossing_mono {n : ℕ} (S : Finset (Fin n)) (L : Layer n) :
    layerCrossing (gateCZCrossing S) L ≤ layerCrossing (gate2qCrossing S) L := by
  induction L with
  | nil => exact le_rfl
  | cons g t ih =>
      rw [layerCrossing, layerCrossing]
      exact Nat.add_le_add (gateCZCrossing_le_gate2qCrossing S g) ih

lemma circuitCrossing_mono {n : ℕ} (S : Finset (Fin n)) (C : Circuit n) :
    circuitCrossing (gateCZCrossing S) C ≤ circuitCrossing (gate2qCrossing S) C := by
  induction C with
  | nil => exact le_rfl
  | cons L t ih =>
      rw [circuitCrossing, circuitCrossing]
      exact Nat.add_le_add (layerCrossing_mono S L) ih

/-- The `CZ`-only count is at most the two-qubit count. -/
lemma crossingCZ_le_crossing2q {n : ℕ} (C : Circuit n) (S : Finset (Fin n)) :
    crossingCZ C S ≤ crossing2q C S :=
  circuitCrossing_mono S C

lemma layerCrossing_eq_of_noCPhase {n : ℕ} (S : Finset (Fin n)) (L : Layer n)
    (h : LayerNoCPhase L) :
    layerCrossing (gate2qCrossing S) L = layerCrossing (gateCZCrossing S) L := by
  induction L with
  | nil => rfl
  | cons g t ih =>
      rw [layerCrossing, layerCrossing,
        gate2qCrossing_eq_gateCZCrossing (h g (by simp)),
        ih (fun g' hg' => h g' (by simp [hg']))]

lemma circuitCrossing_eq_of_noCPhase {n : ℕ} (S : Finset (Fin n)) (C : Circuit n)
    (h : CircuitNoCPhase C) :
    circuitCrossing (gate2qCrossing S) C = circuitCrossing (gateCZCrossing S) C := by
  induction C with
  | nil => rfl
  | cons L t ih =>
      rw [circuitCrossing, circuitCrossing,
        layerCrossing_eq_of_noCPhase S L (h L (by simp)),
        ih (fun L' hL' => h L' (by simp [hL']))]

/-- For a `CPhase`-free circuit the two crossing counts coincide. -/
lemma crossing2q_eq_crossingCZ_of_noCPhase {n : ℕ} (C : Circuit n) (S : Finset (Fin n))
    (h : CircuitNoCPhase C) : crossing2q C S = crossingCZ C S :=
  circuitCrossing_eq_of_noCPhase S C h

/-! ### The `CPhase` cut-rank lemmas -/

/-- A `CPhase` with both qubits on the `S` side rescales the rows of the cut
matrix by `e^{iθ}` on the `|11⟩` row. -/
lemma cutMatrix_applyCPhase_of_mem_mem {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) (θ : ℝ) :
    cutMatrix (applyCPhase i j θ ψ) S =
      Matrix.diagonal (fun a : ↥S → Bool =>
        if a ⟨i, hi⟩ = true ∧ a ⟨j, hj⟩ = true then Complex.exp ((θ : ℂ) * Complex.I)
          else 1) *
        cutMatrix ψ S := by
  funext a b
  rw [Matrix.diagonal_mul, cutMatrix_apply_eq, cutMatrix_apply_eq]
  unfold applyCPhase
  have hgi : glueBits S a b i = a ⟨i, hi⟩ := by simp [glueBits, hi]
  have hgj : glueBits S a b j = a ⟨j, hj⟩ := by simp [glueBits, hj]
  rw [hgi, hgj]
  by_cases hc : a ⟨i, hi⟩ = true ∧ a ⟨j, hj⟩ = true
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc, one_mul]

/-- **A `CPhase` with both qubits on one side never increases the cut rank.** -/
theorem cutRank_applyCPhase_of_mem_mem_le {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) (θ : ℝ) :
    cutRank (applyCPhase i j θ ψ) S ≤ cutRank ψ S := by
  unfold cutRank
  rw [cutMatrix_applyCPhase_of_mem_mem ψ S hi hj θ]
  exact Matrix.rank_mul_le_right _ _

/-- Scalar decomposition of a crossing `CPhase` phase into a diagonal plus a
rank-one correction. -/
lemma cphase_phase_decomp (e p : ℂ) (x y : Bool) :
    (if x = true ∧ y = true then e else 1) * p =
      p + (if x = true then (e - 1) else 0) * p * (if y = true then (1 : ℂ) else 0) := by
  cases x <;> cases y <;> simp
  all_goals ring

/-- Pointwise form of the cut matrix of a crossing `CPhase`. -/
lemma cutMatrix_applyCPhase_apply_of_mem_notMem {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    {i j : Fin n} (hi : i ∈ S) (hj : j ∉ S) (θ : ℝ)
    (a : ↥S → Bool) (b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) :
    cutMatrix (applyCPhase i j θ ψ) S a b =
      (if a ⟨i, hi⟩ = true ∧ b ⟨j, mem_complFilter.mpr hj⟩ = true
        then Complex.exp ((θ : ℂ) * Complex.I) else 1) * cutMatrix ψ S a b := by
  rw [cutMatrix_apply_eq, cutMatrix_apply_eq]
  unfold applyCPhase
  have hgi : glueBits S a b i = a ⟨i, hi⟩ := by simp [glueBits, hi]
  have hgj : glueBits S a b j = b ⟨j, mem_complFilter.mpr hj⟩ := by simp [glueBits, hj]
  rw [hgi, hgj]
  by_cases hc : a ⟨i, hi⟩ = true ∧ b ⟨j, mem_complFilter.mpr hj⟩ = true
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc, one_mul]

/-- **A `CPhase` straddling the cut at most doubles the cut rank.** -/
theorem cutRank_applyCPhase_cross_le {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    {i j : Fin n} (hi : i ∈ S) (hj : j ∉ S) (θ : ℝ) :
    cutRank (applyCPhase i j θ ψ) S ≤ 2 * cutRank ψ S := by
  classical
  have hj' : j ∈ Finset.univ.filter (fun q : Fin n => q ∉ S) := by simp [hj]
  have hM' : cutMatrix (applyCPhase i j θ ψ) S =
      cutMatrix ψ S +
        Matrix.diagonal (fun a : ↥S → Bool =>
          if a ⟨i, hi⟩ = true then (Complex.exp ((θ : ℂ) * Complex.I) - 1) else 0) *
          cutMatrix ψ S *
        Matrix.diagonal (fun b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool =>
          if b ⟨j, hj'⟩ = true then (1 : ℂ) else 0) := by
    funext a b
    rw [cutMatrix_applyCPhase_apply_of_mem_notMem hi hj θ a b, Matrix.add_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact cphase_phase_decomp _ _ _ _
  have h2 : cutRank (applyCPhase i j θ ψ) S ≤
      (cutMatrix ψ S).rank +
        (Matrix.diagonal (fun a : ↥S → Bool =>
          if a ⟨i, hi⟩ = true then (Complex.exp ((θ : ℂ) * Complex.I) - 1) else 0) *
          cutMatrix ψ S *
          Matrix.diagonal (fun b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool =>
            if b ⟨j, hj'⟩ = true then (1 : ℂ) else 0)).rank := by
    unfold cutRank
    rw [hM']
    exact matrix_rank_add_le _ _
  have h3 : (Matrix.diagonal (fun a : ↥S → Bool =>
        if a ⟨i, hi⟩ = true then (Complex.exp ((θ : ℂ) * Complex.I) - 1) else 0) *
        cutMatrix ψ S *
        Matrix.diagonal (fun b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool =>
          if b ⟨j, hj'⟩ = true then (1 : ℂ) else 0)).rank ≤ (cutMatrix ψ S).rank :=
    matrix_rank_diag_mul_mul_diag_le _ _ _
  have h4 : cutRank ψ S = (cutMatrix ψ S).rank := rfl
  rw [h4]
  omega

/-- `CPhase` is symmetric in its two qubits. -/
lemma applyCPhase_symm {n : ℕ} (i j : Fin n) (θ : ℝ) (ψ : State n) :
    applyCPhase i j θ ψ = applyCPhase j i θ ψ := by
  funext x
  unfold applyCPhase
  by_cases h : x i = true ∧ x j = true
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2, h'.1⟩)]

/-- **The per-edge `CPhase` bound.** -/
theorem cutRank_applyCPhase_le_of_crosses {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    (e : Fin n × Fin n) (θ : ℝ) (h : CrossesEdge S e) :
    cutRank (applyCPhase e.1 e.2 θ ψ) S ≤ 2 * cutRank ψ S := by
  rcases (crosses_iff S e).mp h with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact cutRank_applyCPhase_cross_le ψ S h1 h2 θ
  · rw [applyCPhase_symm]
    exact cutRank_applyCPhase_cross_le ψ S h2 h1 θ

theorem cutRank_applyCPhase_le_of_not_crosses {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    (e : Fin n × Fin n) (θ : ℝ) (h : ¬ CrossesEdge S e) :
    cutRank (applyCPhase e.1 e.2 θ ψ) S ≤ cutRank ψ S := by
  have h' : ¬ ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.2 ∈ S ∧ e.1 ∉ S)) := fun hc => h ((crosses_iff S e).mpr hc)
  clear h
  by_cases h1 : e.1 ∈ S
  · have h2 : e.2 ∈ S := by
      by_contra h2
      exact h' (Or.inl ⟨h1, h2⟩)
    exact cutRank_applyCPhase_of_mem_mem_le ψ S h1 h2 θ
  · have h2 : e.2 ∉ S := by
      by_contra h2
      exact h' (Or.inr ⟨h2, h1⟩)
    have h1' : e.1 ∈ Sᶜ := by rw [compl_eq_filter_notMem]; simp [h1]
    have h2' : e.2 ∈ Sᶜ := by rw [compl_eq_filter_notMem]; simp [h2]
    calc cutRank (applyCPhase e.1 e.2 θ ψ) S
        = cutRank (applyCPhase e.1 e.2 θ ψ) Sᶜ := cutRank_compl _ S
      _ ≤ cutRank ψ Sᶜ := cutRank_applyCPhase_of_mem_mem_le ψ Sᶜ h1' h2' θ
      _ = cutRank ψ S := (cutRank_compl ψ S).symm

/-! ### The per-gate cut-rank bound -/

/-- **A single gate at most doubles the cut rank, with exponent given by the
two-qubit crossing count.** -/
theorem cutRank_applyGate_le_two_pow {n : ℕ} (g : Gate n) (ψ : State n)
    (S : Finset (Fin n)) :
    cutRank (applyGate g ψ) S ≤ 2 ^ gate2qCrossing S g * cutRank ψ S := by
  cases g with
  | H i =>
      have h0 : gate2qCrossing S (Gate.H i) = 0 := rfl
      rw [h0, pow_zero, one_mul]
      exact cutRank_apply1q_le hadamard i ψ S
  | RY i θ =>
      have h0 : gate2qCrossing S (Gate.RY i θ) = 0 := rfl
      rw [h0, pow_zero, one_mul]
      exact cutRank_apply1q_le (ryMatrix θ) i ψ S
  | RZ i φ =>
      have h0 : gate2qCrossing S (Gate.RZ i φ) = 0 := rfl
      rw [h0, pow_zero, one_mul]
      exact cutRank_apply1q_le (rzMatrix φ) i ψ S
  | CZ i j =>
      by_cases h : crossesDecide S (i, j) = true
      · have hcnt : gate2qCrossing S (Gate.CZ i j) = 1 := by simp [gate2qCrossing, h]
        rw [hcnt, pow_one]
        exact cutRank_applyCZ_le_of_crosses ψ S (i, j) h
      · have hcnt : gate2qCrossing S (Gate.CZ i j) = 0 := by simp [gate2qCrossing, h]
        rw [hcnt, pow_zero, one_mul]
        exact cutRank_applyCZ_le_of_not_crosses ψ S (i, j) h
  | CPhase i j θ =>
      by_cases h : crossesDecide S (i, j) = true
      · have hcnt : gate2qCrossing S (Gate.CPhase i j θ) = 1 := by simp [gate2qCrossing, h]
        rw [hcnt, pow_one]
        exact cutRank_applyCPhase_le_of_crosses ψ S (i, j) θ h
      · have hcnt : gate2qCrossing S (Gate.CPhase i j θ) = 0 := by simp [gate2qCrossing, h]
        rw [hcnt, pow_zero, one_mul]
        exact cutRank_applyCPhase_le_of_not_crosses ψ S (i, j) θ h

/-! ### Layer and circuit bounds -/

/-- **A layer multiplies the cut rank by at most `2 ^ (crossing count)`.** -/
theorem cutRank_applyLayer_le_two_pow {n : ℕ} (L : Layer n) (ψ : State n)
    (S : Finset (Fin n)) :
    cutRank (applyLayer L ψ) S ≤ 2 ^ layerCrossing (gate2qCrossing S) L * cutRank ψ S := by
  induction L with
  | nil => simp [applyLayer, layerCrossing]
  | cons g t ih =>
      calc cutRank (applyLayer (g :: t) ψ) S
          = cutRank (applyGate g (applyLayer t ψ)) S := rfl
        _ ≤ 2 ^ gate2qCrossing S g * cutRank (applyLayer t ψ) S :=
              cutRank_applyGate_le_two_pow g (applyLayer t ψ) S
        _ ≤ 2 ^ gate2qCrossing S g *
              (2 ^ layerCrossing (gate2qCrossing S) t * cutRank ψ S) :=
              Nat.mul_le_mul_left _ ih
        _ = 2 ^ layerCrossing (gate2qCrossing S) (g :: t) * cutRank ψ S := by
              rw [layerCrossing, pow_add]
              ring

/-- **A whole circuit multiplies the cut rank by at most `2 ^ (crossing count)`.**
The exponent is the crossing count of *all* layers. -/
theorem cutRank_applyCircuit_le_two_pow {n : ℕ} (C : Circuit n) (ψ : State n)
    (S : Finset (Fin n)) :
    cutRank (applyCircuit C ψ) S ≤ 2 ^ crossing2q C S * cutRank ψ S := by
  induction C with
  | nil => simp [applyCircuit, crossing2q, circuitCrossing]
  | cons L t ih =>
      calc cutRank (applyCircuit (L :: t) ψ) S
          = cutRank (applyLayer L (applyCircuit t ψ)) S := rfl
        _ ≤ 2 ^ layerCrossing (gate2qCrossing S) L * cutRank (applyCircuit t ψ) S :=
              cutRank_applyLayer_le_two_pow L (applyCircuit t ψ) S
        _ ≤ 2 ^ layerCrossing (gate2qCrossing S) L *
              (2 ^ crossing2q t S * cutRank ψ S) :=
              Nat.mul_le_mul_left _ ih
        _ = 2 ^ crossing2q (L :: t) S * cutRank ψ S := by
              simp only [crossing2q, circuitCrossing, pow_add]
              ring

/-! ### The `CZ`-counted statement of P9.55 -/

/-- **Bond bound by the number of crossing `CZ` gates (source P22-1 / `P9.55`).**
For a `CPhase`-free circuit, the cut rank of the output is at most
`2 ^ w · cutRank ψ S`, where `w = crossingCZ C S` counts the `CZ` gate
occurrences of the whole circuit whose qubits straddle the cut.

*Induction shape:* one gate at most doubles the rank (`cutRank_applyGate_le_two_pow`),
single-qubit gates and same-side `CZ` gates do not increase it, crossing `CZ`
gates multiply it by at most `2`; the exponents add up over a layer and over the
layers of the circuit. -/
theorem cutRank_applyCircuit_le_two_pow_crossing {n : ℕ} (C : Circuit n) (ψ : State n)
    (S : Finset (Fin n)) (h : CircuitNoCPhase C) :
    cutRank (applyCircuit C ψ) S ≤ 2 ^ crossingCZ C S * cutRank ψ S := by
  have hcount : crossing2q C S = crossingCZ C S := crossing2q_eq_crossingCZ_of_noCPhase C S h
  rw [← hcount]
  exact cutRank_applyCircuit_le_two_pow C ψ S

/-- The unconditional version, with **all** crossing two-qubit gates (`CZ` and
`CPhase`) counted. -/
theorem cutRank_applyCircuit_le_two_pow_crossing2q {n : ℕ} (C : Circuit n) (ψ : State n)
    (S : Finset (Fin n)) :
    cutRank (applyCircuit C ψ) S ≤ 2 ^ crossing2q C S * cutRank ψ S :=
  cutRank_applyCircuit_le_two_pow C ψ S

/-- **Product input.** If the cut rank of the input is at most one — in
particular for a product state — the output cut rank is at most `2 ^ w`. -/
theorem cutRank_applyCircuit_le_two_pow_crossing_of_rank_le_one {n : ℕ} (C : Circuit n)
    (ψ : State n) (S : Finset (Fin n)) (h : CircuitNoCPhase C) (hr : cutRank ψ S ≤ 1) :
    cutRank (applyCircuit C ψ) S ≤ 2 ^ crossingCZ C S := by
  calc cutRank (applyCircuit C ψ) S ≤ 2 ^ crossingCZ C S * cutRank ψ S :=
        cutRank_applyCircuit_le_two_pow_crossing C ψ S h
    _ ≤ 2 ^ crossingCZ C S * 1 := Nat.mul_le_mul_left _ hr
    _ = 2 ^ crossingCZ C S := Nat.mul_one _

/-- The product-input statement from the all-zero state (`cutRank ≤ 1`). -/
theorem cutRank_applyCircuit_allZero_le_two_pow_crossing {n : ℕ} (C : Circuit n)
    (S : Finset (Fin n)) (h : CircuitNoCPhase C) :
    cutRank (applyCircuit C (allZeroState n)) S ≤ 2 ^ crossingCZ C S :=
  cutRank_applyCircuit_le_two_pow_crossing_of_rank_le_one C _ S h
    (cutRank_allZero_le_one S)

/-! ### The depth-three `H,V,H` corollary -/

lemma brickworkHVH_noCPhase {n : ℕ} (pairs : List (Fin n × Fin n)) :
    CircuitNoCPhase (brickworkHVH pairs) := by
  intro L hL
  simp only [brickworkHVH, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · exact layerNoCPhase_of_map_hadamard _
  · exact layerNoCPhase_of_map_cz pairs
  · exact layerNoCPhase_of_map_hadamard _

/-- The crossing count of a CZ matching layer is the number of its pairs that
straddle the cut. -/
lemma layerCrossing_czLayer {n : ℕ} (pairs : List (Fin n × Fin n))
    (S : Finset (Fin n)) :
    layerCrossing (gateCZCrossing S) (czLayer pairs) =
      (pairs.filter (fun p => crossesDecide S p)).length := by
  induction pairs with
  | nil => rfl
  | cons p t ih =>
      show gateCZCrossing S (Gate.CZ p.1 p.2) +
          layerCrossing (gateCZCrossing S) (czLayer t) =
        ((p :: t).filter (fun q => crossesDecide S q)).length
      by_cases hp : crossesDecide S p = true
      · simp [gateCZCrossing, hp, ih]
        omega
      · simp [gateCZCrossing, hp, ih]

/-- **The crossing `CZ` count of the depth-three `H,V,H` circuit** is the number
of CZ pairs of the matching that straddle the cut: the two Hadamard layers
contribute nothing, and the CZ layer contributes one per crossing pair. -/
lemma crossingCZ_brickworkHVH {n : ℕ} (pairs : List (Fin n × Fin n))
    (S : Finset (Fin n)) :
    crossingCZ (brickworkHVH pairs) S =
      (pairs.filter (fun p => crossesDecide S p)).length := by
  have hH : layerCrossing (gateCZCrossing S) (hadamardLayer n) = 0 :=
    layerCrossing_eq_zero_of_forall _ _ (by
      intro g hg
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
      rfl)
  simp only [crossingCZ, circuitCrossing, brickworkHVH, hH, layerCrossing_czLayer]
  omega

/-- **Depth-three `H,V,H` bond bound (source P22-1 / `P9.55`, `H,V,H` case).**
Starting from the all-zero product state, the final state of
`[hadamardLayer, czLayer pairs, hadamardLayer]` has cut rank at most
`2 ^ w` across any cut `S`, where `w` is the number of CZ pairs of the matching
that straddle `S`. -/
theorem cutRank_brickworkHVH_allZero_le_two_pow_crossing {n : ℕ}
    (pairs : List (Fin n × Fin n)) (S : Finset (Fin n)) :
    cutRank (applyCircuit (brickworkHVH pairs) (allZeroState n)) S ≤
      2 ^ (pairs.filter (fun p => crossesDecide S p)).length := by
  rw [← crossingCZ_brickworkHVH]
  exact cutRank_applyCircuit_allZero_le_two_pow_crossing _ S (brickworkHVH_noCPhase pairs)


/-! ### Arbitrary single-qubit gates: the gate model of P9.55

The `Gate` syntax of `Basic.lean` contains three named one-qubit gates (`H`, `RY`,
`RZ`). P9.55 quantifies over **arbitrary** one-qubit gates together with `CZ`.
The following `Step` type therefore exposes the same counting theorem for an
arbitrary `2 × 2` matrix on one qubit and `CZ` on two qubits; the proof only uses
`cutRank_apply1q_le` (which holds for any `U : Matrix2`) and the `CZ` lemmas. -/

/-- A step of an extended circuit: an arbitrary one-qubit gate `apply1q U i`, or a
`CZ` on the edge `(i, j)`. -/
inductive Step (n : ℕ) where
  | oneq (U : Matrix2) (i : Fin n) : Step n
  | cz (i j : Fin n) : Step n

/-- Apply a step to a state. -/
def Step.apply {n : ℕ} : Step n → State n → State n
  | Step.oneq U i, ψ => apply1q U i ψ
  | Step.cz i j, ψ => applyCZ i j ψ

/-- The number of crossing `CZ` gates of a step. -/
def Step.crossing {n : ℕ} (S : Finset (Fin n)) : Step n → ℕ
  | Step.oneq _ _ => 0
  | Step.cz i j => if crossesDecide S (i, j) then 1 else 0

/-- **A step at most multiplies the cut rank by `2 ^ (crossing count)`.** -/
theorem cutRank_step_apply_le_two_pow {n : ℕ} (s : Step n) (ψ : State n)
    (S : Finset (Fin n)) :
    cutRank (s.apply ψ) S ≤ 2 ^ s.crossing S * cutRank ψ S := by
  cases s with
  | oneq U i =>
      simp only [Step.apply, Step.crossing, pow_zero, one_mul]
      exact cutRank_apply1q_le U i ψ S
  | cz i j =>
      by_cases h : crossesDecide S (i, j) = true
      · have hcnt : (Step.cz i j).crossing S = 1 := by simp [Step.crossing, h]
        rw [Step.apply, hcnt, pow_one]
        exact cutRank_applyCZ_le_of_crosses ψ S (i, j) h
      · have hcnt : (Step.cz i j).crossing S = 0 := by simp [Step.crossing, h]
        rw [Step.apply, hcnt, pow_zero, one_mul]
        exact cutRank_applyCZ_le_of_not_crosses ψ S (i, j) h

/-- A layer of steps. -/
abbrev StepLayer (n : ℕ) := List (Step n)

/-- A circuit of steps: a list of layers. -/
abbrev StepCircuit (n : ℕ) := List (StepLayer n)

/-- Apply a step layer. -/
def stepLayerApply {n : ℕ} (L : StepLayer n) (ψ : State n) : State n :=
  L.foldr (fun s acc => s.apply acc) ψ

/-- Apply a step circuit layer by layer. -/
def stepCircuitApply {n : ℕ} (C : StepCircuit n) (ψ : State n) : State n :=
  C.foldr (fun L acc => stepLayerApply L acc) ψ

/-- The number of crossing `CZ` occurrences of a step layer. -/
def stepLayerCrossing {n : ℕ} (S : Finset (Fin n)) : StepLayer n → ℕ
  | [] => 0
  | s :: t => s.crossing S + stepLayerCrossing S t

/-- The number of crossing `CZ` occurrences of a whole step circuit. -/
def stepCircuitCrossing {n : ℕ} (S : Finset (Fin n)) : StepCircuit n → ℕ
  | [] => 0
  | L :: t => stepLayerCrossing S L + stepCircuitCrossing S t

/-- **A step layer multiplies the cut rank by at most `2 ^ (crossing count)`.** -/
theorem cutRank_stepLayerApply_le_two_pow {n : ℕ} (L : StepLayer n) (ψ : State n)
    (S : Finset (Fin n)) :
    cutRank (stepLayerApply L ψ) S ≤ 2 ^ stepLayerCrossing S L * cutRank ψ S := by
  induction L with
  | nil => simp [stepLayerApply, stepLayerCrossing]
  | cons s t ih =>
      calc cutRank (stepLayerApply (s :: t) ψ) S
          = cutRank (s.apply (stepLayerApply t ψ)) S := rfl
        _ ≤ 2 ^ s.crossing S * cutRank (stepLayerApply t ψ) S :=
              cutRank_step_apply_le_two_pow s (stepLayerApply t ψ) S
        _ ≤ 2 ^ s.crossing S * (2 ^ stepLayerCrossing S t * cutRank ψ S) :=
              Nat.mul_le_mul_left _ ih
        _ = 2 ^ stepLayerCrossing S (s :: t) * cutRank ψ S := by
              rw [stepLayerCrossing, pow_add]
              ring

/-- **The circuit-level bound for arbitrary one-qubit gates and `CZ` gates
(source P22-1 / `P9.55`).** -/
theorem cutRank_stepCircuitApply_le_two_pow {n : ℕ} (C : StepCircuit n) (ψ : State n)
    (S : Finset (Fin n)) :
    cutRank (stepCircuitApply C ψ) S ≤ 2 ^ stepCircuitCrossing S C * cutRank ψ S := by
  induction C with
  | nil => simp [stepCircuitApply, stepCircuitCrossing]
  | cons L t ih =>
      calc cutRank (stepCircuitApply (L :: t) ψ) S
          = cutRank (stepLayerApply L (stepCircuitApply t ψ)) S := rfl
        _ ≤ 2 ^ stepLayerCrossing S L * cutRank (stepCircuitApply t ψ) S :=
              cutRank_stepLayerApply_le_two_pow L (stepCircuitApply t ψ) S
        _ ≤ 2 ^ stepLayerCrossing S L * (2 ^ stepCircuitCrossing S t * cutRank ψ S) :=
              Nat.mul_le_mul_left _ ih
        _ = 2 ^ stepCircuitCrossing S (L :: t) * cutRank ψ S := by
              rw [stepCircuitCrossing, pow_add]
              ring

/-- **P9.55 for arbitrary one-qubit gates and `CZ`, product input.** If the input
cut rank is at most one (in particular for a product state), the output cut rank
is at most `2 ^ w`, where `w` counts the crossing `CZ` gates of the whole circuit. -/
theorem cutRank_stepCircuitApply_le_two_pow_of_rank_le_one {n : ℕ} (C : StepCircuit n)
    (ψ : State n) (S : Finset (Fin n)) (hr : cutRank ψ S ≤ 1) :
    cutRank (stepCircuitApply C ψ) S ≤ 2 ^ stepCircuitCrossing S C := by
  calc cutRank (stepCircuitApply C ψ) S ≤ 2 ^ stepCircuitCrossing S C * cutRank ψ S :=
        cutRank_stepCircuitApply_le_two_pow C ψ S
    _ ≤ 2 ^ stepCircuitCrossing S C * 1 := Nat.mul_le_mul_left _ hr
    _ = 2 ^ stepCircuitCrossing S C := Nat.mul_one _

/-- The step-circuit statement from the all-zero state. -/
theorem cutRank_stepCircuitApply_allZero_le_two_pow {n : ℕ} (C : StepCircuit n)
    (S : Finset (Fin n)) :
    cutRank (stepCircuitApply C (allZeroState n)) S ≤ 2 ^ stepCircuitCrossing S C :=
  cutRank_stepCircuitApply_le_two_pow_of_rank_le_one C _ S (cutRank_allZero_le_one S)


/-! ### Sanity checks: the count is over the whole circuit -/

/-- Two layers, each with one crossing `CZ`: the count is `2` (it is **not** the
maximum over the layers, and it does not deduplicate edges). -/
example : stepCircuitCrossing ({0, 1} : Finset (Fin 4))
    [[Step.cz 0 2], [Step.cz 1 3]] = 2 := by
  decide

/-- A single `CZ` inside one side of the cut does not contribute. -/
example : stepCircuitCrossing ({0, 1} : Finset (Fin 4)) [[Step.cz 0 1]] = 0 := by
  decide

/-- The resulting bound for the two-layer circuit of the first example:
`cutRank ≤ 2 ^ 2 = 4`. -/
example : cutRank (stepCircuitApply [[Step.cz 0 2], [Step.cz 1 3]] (allZeroState 4))
    ({0, 1} : Finset (Fin 4)) ≤ 4 := by
  have h := cutRank_stepCircuitApply_allZero_le_two_pow
    ([[Step.cz 0 2], [Step.cz 1 3]] : StepCircuit 4) ({0, 1} : Finset (Fin 4))
  rw [show stepCircuitCrossing ({0, 1} : Finset (Fin 4))
      [[Step.cz 0 2], [Step.cz 1 3]] = 2 from by decide] at h
  simpa using h

/-! ### The `CPhase`-free hypothesis is not removable

A `CPhase` gate of angle `π` is semantically a `CZ` gate (`applyCPhase_pi`), but it is
not a `CZ` **constructor**, so `crossingCZ` does not see it. The following example
shows that the `CZ`-counted bound really needs `CircuitNoCPhase`: on the constant
product state, one crossing `CPhase 0 1 π` already produces a cut matrix of rank `2`
while `crossingCZ = 0`. -/

/-- The cut `{0}` of the two qubits `Fin 2`. -/
def cutZero : Finset (Fin 2) := {0}

instance uniqueCutZero : Unique ↥cutZero where
  default := ⟨0, by simp [cutZero]⟩
  uniq x := Subtype.ext (by simpa [cutZero] using x.2)

instance uniqueComplCutZero : Unique ↥(Finset.univ.filter (fun q : Fin 2 => q ∉ cutZero)) where
  default := ⟨1, by simp [cutZero]⟩
  uniq x := by
    have h0 : (x : Fin 2) ≠ 0 := by
      have h := (Finset.mem_filter.mp x.2).2
      simpa [cutZero] using h
    refine Subtype.ext ?_
    have hlt : (x : Fin 2).val < 2 := (x : Fin 2).2
    have hv : (x : Fin 2).val ≠ 0 := fun hv => h0 (Fin.ext (by simpa using hv))
    have hval : (x : Fin 2).val = 1 := by omega
    exact Fin.ext hval

/-- The constant product state, used as the input of the counterexample. -/
def constOneState : State 2 := fun _ => 1

/-- The one-layer, one-gate counterexample circuit: a single crossing `CPhase π`. -/
def cphasePiCircuit : Circuit 2 := [([Gate.CPhase 0 1 Real.pi] : Layer 2)]

/-- The phase pattern `[[1,1],[1,-1]]` of the counterexample, as a matrix over the
two bit values. -/
def boolPhaseMatrix : Matrix Bool Bool ℂ :=
  fun a b => if a = true ∧ b = true then (-1 : ℂ) else 1

/-- **The cut matrix of a crossing `CPhase π` on the constant state** is the phase
pattern `[[1,1],[1,-1]]` under the natural reindexing of the two sides. -/
lemma reindex_cutMatrix_cphasePi_constOneState :
    Matrix.reindex (Equiv.funUnique ↥cutZero Bool)
        (Equiv.funUnique ↥(Finset.univ.filter (fun q : Fin 2 => q ∉ cutZero)) Bool)
        (cutMatrix (applyCPhase 0 1 Real.pi constOneState) cutZero) = boolPhaseMatrix := by
  funext a b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  have h1 : (Equiv.funUnique ↥cutZero Bool).symm a = fun _ => a := rfl
  have h2 : (Equiv.funUnique ↥(Finset.univ.filter (fun q : Fin 2 => q ∉ cutZero)) Bool).symm b
      = fun _ => b := rfl
  rw [h1, h2, cutMatrix_apply_eq]
  have hg0 : glueBits cutZero (fun _ => a) (fun _ => b) 0 = a := by simp [glueBits, cutZero]
  have hg1 : glueBits cutZero (fun _ => a) (fun _ => b) 1 = b := by
    have h : (1 : Fin 2) ∉ cutZero := by simp [cutZero]
    simp [glueBits, h]
  unfold applyCPhase
  rw [hg0, hg1, Complex.exp_pi_mul_I]
  unfold constOneState boolPhaseMatrix
  cases a <;> cases b <;> simp

/-- The phase pattern has rank two. -/
lemma rank_boolPhaseMatrix : boolPhaseMatrix.rank = 2 := by
  have hsurj : Function.Surjective boolPhaseMatrix.mulVec := by
    intro y
    refine ⟨fun b => if b then (y false - y true) / 2 else (y false + y true) / 2, ?_⟩
    funext b
    cases b <;> simp [boolPhaseMatrix, Matrix.mulVec, dotProduct] <;> ring
  have := (Matrix.mulVec_surjective_iff_rank_eq_card (M := boolPhaseMatrix)).mp hsurj
  simpa using this

/-- **A crossing `CPhase π` on the constant product state gives cut rank 2**, while
the input cut rank is at most 1. -/
theorem cutRank_cphasePi_constOneState :
    cutRank (applyCPhase 0 1 Real.pi constOneState) cutZero = 2 := by
  unfold cutRank
  rw [← Matrix.rank_reindex (Equiv.funUnique ↥cutZero Bool)
    (Equiv.funUnique ↥(Finset.univ.filter (fun q : Fin 2 => q ∉ cutZero)) Bool)
    (cutMatrix (applyCPhase 0 1 Real.pi constOneState) cutZero)]
  rw [reindex_cutMatrix_cphasePi_constOneState, rank_boolPhaseMatrix]

/-- The constant state has cut rank at most one at the cut `{0}`. -/
lemma cutRank_constOneState_le_one : cutRank constOneState cutZero ≤ 1 := by
  unfold cutRank
  have hmat : cutMatrix constOneState cutZero =
      Matrix.vecMulVec (fun _ : ↥cutZero → Bool => (1 : ℂ))
        (fun _ : ↥(Finset.univ.filter (fun q : Fin 2 => q ∉ cutZero)) → Bool => (1 : ℂ)) := by
    ext a b
    simp [Matrix.vecMulVec_apply, cutMatrix, constOneState]
  rw [hmat]
  exact Matrix.rank_vecMulVec_le _ _

/-- **The `CircuitNoCPhase` hypothesis cannot be dropped.** One crossing
`CPhase 0 1 π` on the constant product state violates the `CZ`-counted bound
`cutRank ≤ 2 ^ crossingCZ · cutRank ψ S`, although that gate *is* a `CZ` gate
semantically (`applyCPhase_pi`). -/
theorem not_cutRank_applyCircuit_le_two_pow_crossing :
    ¬ cutRank (applyCircuit cphasePiCircuit constOneState) cutZero
        ≤ 2 ^ crossingCZ cphasePiCircuit cutZero * cutRank constOneState cutZero := by
  have hcirc : applyCircuit cphasePiCircuit constOneState
      = applyCPhase 0 1 Real.pi constOneState := rfl
  have hcount : crossingCZ cphasePiCircuit cutZero = 0 := by
    simp [cphasePiCircuit, crossingCZ, circuitCrossing, layerCrossing, gateCZCrossing]
  rw [hcirc, cutRank_cphasePi_constOneState, hcount, pow_zero, Nat.one_mul]
  have h := cutRank_constOneState_le_one
  omega


/-! ### Bridging the `Gate` syntax to the step language: `GateStep`

The `Step` language above covers arbitrary one-qubit gates and `CZ`, which is the
gate set of the `H,V,H` layout, but it has no `CPhase` constructor. The `Gate`
syntax of `Basic.lean` does contain `CPhase i j θ`, and a crossing `CPhase` also
doubles the cut rank. `CPhase` cannot be a **single** step: a step is either one
arbitrary one-qubit matrix or one `CZ`, while `CPhase(θ)` is a genuinely
two-qubit diagonal gate (`CPhase i j π` is `CZ`, `applyCPhase_pi`). One-qubit
gates together with `CZ` are in fact universal on two qubits, so `CPhase(θ)` can
be *compiled* into a short word of them (a controlled phase is a `ZZ` rotation
sandwiched between two controlled-`Z`s, so two `CZ` steps plus one-qubit phases
suffice). But then one crossing `CPhase` would be counted as **two** crossing
`CZ` steps, and the `Step`-level bound would only give
`2 ^ (w_CZ + 2 w_CPhase)` instead of the one-gate-per-step count
`2 ^ (w_CZ + w_CPhase)`, which is the exponent matching the cut-rank fact that a
single crossing `CPhase` doubles the rank at most once. The `cphase` constructor
below keeps the translation one-gate-per-step, and its count is the existing
`crossing2q` convention. (The compilation/universality remark is not formalized
here; only the direct one-step translation below is.)

`GateStep` below is exactly that: `oneq U i` (an arbitrary `2 × 2` matrix),
`cz i j`, and `cphase i j θ`. Its counting convention is the **crossing
two-qubit count** (`crossing2q`, defined above), which is the count for which the
`Circuit` statement is unconditional; the `CZ`-only count is recovered from the
split formula `crossing2q = crossingCZ + crossingCPhase`.

Deliverables of this section:

* `Gate.toGateStep` / `toGateStepLayer` / `toGateStepCircuit` : the translation of
  `Gate`/`Layer`/`Circuit` into the step language, one step per gate;
* `applyCircuit_eq_gateStepCircuitApply` : semantic agreement
  `applyCircuit C ψ = gateStepCircuitApply (toGateStepCircuit C) ψ`;
* `cutRank_gateStepCircuitApply_le_two_pow` : the step-level bound, and
  `cutRank_applyCircuit_le_two_pow_crossing2q_viaGateSteps` /
  `cutRank_applyCircuit_le_two_pow_cz_add_cphase` /
  `cutRank_applyCircuit_le_two_pow_crossing_viaGateSteps` for `Circuit`;
* `crossing2q_eq_crossingCZ_add_crossingCPhase` : the counting conversion
  `crossing2q = crossingCZ + crossingCPhase`;
* `Step.toGateStep` and the count identity
  `gateStepCircuitCrossing_stepCircuitToGateStepCircuit` : the earlier `Step`
  language embeds into `GateStep`, so the older bound is the image of the new one;
* the `CPhase π` counterexample of the previous section attains the
  `crossing2q`-counted bound (`crossing2q_cphasePi_bound_attained`), i.e. the
  two-qubit count is not wasteful *at that instance*.

What is *not* claimed: no tightness for general circuits, no refinement excluding
`CPhase` gates whose angle makes them identity or a `CZ` (`θ ≡ 0`, `θ ≡ π` are
still counted as crossing two-qubit gates here), and therefore no changed verdict
on `P9.55`, which stays **partial**. -/

/-- A step of the `Gate` language: an arbitrary one-qubit gate `apply1q U i`, a
`CZ` on the edge `(i, j)`, or an arbitrary-angle `CPhase` on `(i, j)`. This is
`Step` extended by a `CPhase` constructor, so that each `Gate` becomes exactly
one step (a `CPhase` is not a single one-qubit-or-`CZ` step, and compiling it to
`CZ`s would count one crossing `CPhase` as two crossing `CZ` steps). -/
inductive GateStep (n : ℕ) where
  | oneq (U : Matrix2) (i : Fin n) : GateStep n
  | cz (i j : Fin n) : GateStep n
  | cphase (i j : Fin n) (θ : ℝ) : GateStep n

/-- Apply a gate step to a state. -/
def GateStep.apply {n : ℕ} : GateStep n → State n → State n
  | GateStep.oneq U i, ψ => apply1q U i ψ
  | GateStep.cz i j, ψ => applyCZ i j ψ
  | GateStep.cphase i j θ, ψ => applyCPhase i j θ ψ

/-- The number of crossing **two-qubit** gates (`CZ` and `CPhase`) of a step. -/
def GateStep.crossing2q {n : ℕ} (S : Finset (Fin n)) : GateStep n → ℕ
  | GateStep.oneq _ _ => 0
  | GateStep.cz i j => if crossesDecide S (i, j) then 1 else 0
  | GateStep.cphase i j _ => if crossesDecide S (i, j) then 1 else 0

/-- A layer of gate steps. -/
abbrev GateStepLayer (n : ℕ) := List (GateStep n)

/-- A circuit of gate steps: a list of layers. -/
abbrev GateStepCircuit (n : ℕ) := List (GateStepLayer n)

/-- Apply a step layer. -/
def gateStepLayerApply {n : ℕ} (L : GateStepLayer n) (ψ : State n) : State n :=
  L.foldr (fun s acc => s.apply acc) ψ

/-- Apply a step circuit layer by layer. -/
def gateStepCircuitApply {n : ℕ} (C : GateStepCircuit n) (ψ : State n) : State n :=
  C.foldr (fun L acc => gateStepLayerApply L acc) ψ

/-- The number of crossing two-qubit gate occurrences of a step layer. -/
def gateStepLayerCrossing {n : ℕ} (S : Finset (Fin n)) : GateStepLayer n → ℕ
  | [] => 0
  | s :: t => s.crossing2q S + gateStepLayerCrossing S t

/-- The number of crossing two-qubit gate occurrences of a whole step circuit. -/
def gateStepCircuitCrossing {n : ℕ} (S : Finset (Fin n)) : GateStepCircuit n → ℕ
  | [] => 0
  | L :: t => gateStepLayerCrossing S L + gateStepCircuitCrossing S t

/-! #### The translation `Gate → GateStep`, `Layer → GateStepLayer`,
`Circuit → GateStepCircuit` -/

/-- One `Gate` becomes one `GateStep`: `H`, `RY`, `RZ` are one-qubit steps with
the corresponding matrix, `CZ` and `CPhase` keep their constructor. -/
def Gate.toGateStep {n : ℕ} : Gate n → GateStep n
  | Gate.H i => GateStep.oneq hadamard i
  | Gate.RY i θ => GateStep.oneq (ryMatrix θ) i
  | Gate.RZ i φ => GateStep.oneq (rzMatrix φ) i
  | Gate.CZ i j => GateStep.cz i j
  | Gate.CPhase i j θ => GateStep.cphase i j θ

/-- A layer of gates becomes the corresponding list of gate steps. -/
def toGateStepLayer {n : ℕ} (L : Layer n) : GateStepLayer n :=
  L.map Gate.toGateStep

/-- A circuit of gates becomes the corresponding circuit of gate steps. -/
def toGateStepCircuit {n : ℕ} (C : Circuit n) : GateStepCircuit n :=
  C.map toGateStepLayer

/-- **A translated gate acts as the original gate.** -/
lemma gateStepApply_toGateStep {n : ℕ} (g : Gate n) (ψ : State n) :
    (Gate.toGateStep g).apply ψ = applyGate g ψ := by
  cases g <;> rfl

/-- Applying a translated layer is applying the original layer. -/
lemma gateStepLayerApply_toGateStepLayer {n : ℕ} (L : Layer n) (ψ : State n) :
    gateStepLayerApply (toGateStepLayer L) ψ = applyLayer L ψ := by
  induction L with
  | nil => rfl
  | cons g t ih =>
      show (Gate.toGateStep g).apply (gateStepLayerApply (toGateStepLayer t) ψ) =
        applyGate g (applyLayer t ψ)
      rw [ih, gateStepApply_toGateStep]

/-- Applying a translated circuit is applying the original circuit. -/
lemma gateStepCircuitApply_toGateStepCircuit {n : ℕ} (C : Circuit n) (ψ : State n) :
    gateStepCircuitApply (toGateStepCircuit C) ψ = applyCircuit C ψ := by
  induction C with
  | nil => rfl
  | cons L t ih =>
      show gateStepLayerApply (toGateStepLayer L) (gateStepCircuitApply (toGateStepCircuit t) ψ)
        = applyLayer L (applyCircuit t ψ)
      rw [ih, gateStepLayerApply_toGateStepLayer]

/-- **Semantic agreement of the `Circuit` syntax and its step-language image**:
`applyCircuit C ψ = gateStepCircuitApply (toGateStepCircuit C) ψ`. (The requested
`applyCircuit_eq_stepApply` shape; the step language has to be `GateStep`, not
`Step`, because of `CPhase`.) -/
theorem applyCircuit_eq_gateStepCircuitApply {n : ℕ} (C : Circuit n) (ψ : State n) :
    applyCircuit C ψ = gateStepCircuitApply (toGateStepCircuit C) ψ :=
  (gateStepCircuitApply_toGateStepCircuit C ψ).symm

/-! #### The cut-rank bound for gate steps -/

/-- **A gate step at most multiplies the cut rank by `2 ^ (crossing two-qubit
count)`.** -/
theorem cutRank_gateStepApply_le_two_pow {n : ℕ} (s : GateStep n) (ψ : State n)
    (S : Finset (Fin n)) :
    cutRank (s.apply ψ) S ≤ 2 ^ s.crossing2q S * cutRank ψ S := by
  cases s with
  | oneq U i =>
      simp only [GateStep.apply, GateStep.crossing2q, pow_zero, one_mul]
      exact cutRank_apply1q_le U i ψ S
  | cz i j =>
      by_cases h : crossesDecide S (i, j) = true
      · have hcnt : (GateStep.cz i j).crossing2q S = 1 := by
          simp [GateStep.crossing2q, h]
        rw [GateStep.apply, hcnt, pow_one]
        exact cutRank_applyCZ_le_of_crosses ψ S (i, j) h
      · have hcnt : (GateStep.cz i j).crossing2q S = 0 := by
          simp [GateStep.crossing2q, h]
        rw [GateStep.apply, hcnt, pow_zero, one_mul]
        exact cutRank_applyCZ_le_of_not_crosses ψ S (i, j) h
  | cphase i j θ =>
      by_cases h : crossesDecide S (i, j) = true
      · have hcnt : (GateStep.cphase i j θ).crossing2q S = 1 := by
          simp [GateStep.crossing2q, h]
        rw [GateStep.apply, hcnt, pow_one]
        exact cutRank_applyCPhase_le_of_crosses ψ S (i, j) θ h
      · have hcnt : (GateStep.cphase i j θ).crossing2q S = 0 := by
          simp [GateStep.crossing2q, h]
        rw [GateStep.apply, hcnt, pow_zero, one_mul]
        exact cutRank_applyCPhase_le_of_not_crosses ψ S (i, j) θ h

/-- **A step layer multiplies the cut rank by at most `2 ^ (crossing count)`.** -/
theorem cutRank_gateStepLayerApply_le_two_pow {n : ℕ} (L : GateStepLayer n)
    (ψ : State n) (S : Finset (Fin n)) :
    cutRank (gateStepLayerApply L ψ) S ≤ 2 ^ gateStepLayerCrossing S L * cutRank ψ S := by
  induction L with
  | nil => simp [gateStepLayerApply, gateStepLayerCrossing]
  | cons s t ih =>
      calc cutRank (gateStepLayerApply (s :: t) ψ) S
          = cutRank (s.apply (gateStepLayerApply t ψ)) S := rfl
        _ ≤ 2 ^ s.crossing2q S * cutRank (gateStepLayerApply t ψ) S :=
              cutRank_gateStepApply_le_two_pow s (gateStepLayerApply t ψ) S
        _ ≤ 2 ^ s.crossing2q S * (2 ^ gateStepLayerCrossing S t * cutRank ψ S) :=
              Nat.mul_le_mul_left _ ih
        _ = 2 ^ gateStepLayerCrossing S (s :: t) * cutRank ψ S := by
              rw [gateStepLayerCrossing, pow_add]
              ring

/-- **The circuit-level bound for the full `Gate` language**: arbitrary
one-qubit gates, `CZ` and arbitrary-angle `CPhase`, counted by crossing
two-qubit gate occurrences. -/
theorem cutRank_gateStepCircuitApply_le_two_pow {n : ℕ} (C : GateStepCircuit n)
    (ψ : State n) (S : Finset (Fin n)) :
    cutRank (gateStepCircuitApply C ψ) S ≤ 2 ^ gateStepCircuitCrossing S C * cutRank ψ S := by
  induction C with
  | nil => simp [gateStepCircuitApply, gateStepCircuitCrossing]
  | cons L t ih =>
      calc cutRank (gateStepCircuitApply (L :: t) ψ) S
          = cutRank (gateStepLayerApply L (gateStepCircuitApply t ψ)) S := rfl
        _ ≤ 2 ^ gateStepLayerCrossing S L * cutRank (gateStepCircuitApply t ψ) S :=
              cutRank_gateStepLayerApply_le_two_pow L (gateStepCircuitApply t ψ) S
        _ ≤ 2 ^ gateStepLayerCrossing S L *
              (2 ^ gateStepCircuitCrossing S t * cutRank ψ S) :=
              Nat.mul_le_mul_left _ ih
        _ = 2 ^ gateStepCircuitCrossing S (L :: t) * cutRank ψ S := by
              rw [gateStepCircuitCrossing, pow_add]
              ring

/-! #### The count of a translated circuit is `crossing2q` -/

/-- The crossing count of one translated gate is `gate2qCrossing`. -/
lemma gateStepCrossing2q_toGateStep {n : ℕ} (S : Finset (Fin n)) (g : Gate n) :
    (Gate.toGateStep g).crossing2q S = gate2qCrossing S g := by
  cases g <;> rfl

/-- The crossing count of a translated layer is `layerCrossing (gate2qCrossing S)`. -/
lemma gateStepLayerCrossing_toGateStepLayer {n : ℕ} (S : Finset (Fin n)) (L : Layer n) :
    gateStepLayerCrossing S (toGateStepLayer L) = layerCrossing (gate2qCrossing S) L := by
  induction L with
  | nil => rfl
  | cons g t ih =>
      show (Gate.toGateStep g).crossing2q S +
          gateStepLayerCrossing S (toGateStepLayer t) =
        gate2qCrossing S g + layerCrossing (gate2qCrossing S) t
      rw [gateStepCrossing2q_toGateStep S g, ih]

/-- **The crossing count of the translated circuit is `crossing2q C S`.** -/
theorem gateStepCircuitCrossing_toGateStepCircuit {n : ℕ} (S : Finset (Fin n))
    (C : Circuit n) :
    gateStepCircuitCrossing S (toGateStepCircuit C) = crossing2q C S := by
  induction C with
  | nil => rfl
  | cons L t ih =>
      show gateStepLayerCrossing S (toGateStepLayer L) +
          gateStepCircuitCrossing S (toGateStepCircuit t) =
        layerCrossing (gate2qCrossing S) L + circuitCrossing (gate2qCrossing S) t
      rw [gateStepLayerCrossing_toGateStepLayer, ih]
      rfl

/-! #### The counting conversion `crossing2q = crossingCZ + crossingCPhase` -/

/-- The number of crossing `CPhase` gates of a single gate. -/
def gateCPhaseCrossing {n : ℕ} (S : Finset (Fin n)) : Gate n → ℕ
  | Gate.CPhase i j _ => if crossesDecide S (i, j) then 1 else 0
  | _ => 0

/-- The number of crossing `CPhase` gate occurrences of the whole circuit. -/
def crossingCPhase {n : ℕ} (C : Circuit n) (S : Finset (Fin n)) : ℕ :=
  circuitCrossing (gateCPhaseCrossing S) C

/-- The two-qubit crossing count splits into its `CZ` and `CPhase` parts. -/
lemma gate2qCrossing_eq_gateCZCrossing_add_gateCPhaseCrossing {n : ℕ}
    (S : Finset (Fin n)) (g : Gate n) :
    gate2qCrossing S g = gateCZCrossing S g + gateCPhaseCrossing S g := by
  cases g <;> simp [gate2qCrossing, gateCZCrossing, gateCPhaseCrossing]

lemma layerCrossing_eq_gateCZCrossing_add_gateCPhaseCrossing {n : ℕ}
    (S : Finset (Fin n)) (L : Layer n) :
    layerCrossing (gate2qCrossing S) L =
      layerCrossing (gateCZCrossing S) L + layerCrossing (gateCPhaseCrossing S) L := by
  induction L with
  | nil => rfl
  | cons g t ih =>
      simp only [layerCrossing, gate2qCrossing_eq_gateCZCrossing_add_gateCPhaseCrossing,
        ih] at *
      omega

lemma circuitCrossing_eq_gateCZCrossing_add_gateCPhaseCrossing {n : ℕ}
    (S : Finset (Fin n)) (C : Circuit n) :
    circuitCrossing (gate2qCrossing S) C =
      circuitCrossing (gateCZCrossing S) C + circuitCrossing (gateCPhaseCrossing S) C := by
  induction C with
  | nil => rfl
  | cons L t ih =>
      simp only [circuitCrossing, layerCrossing_eq_gateCZCrossing_add_gateCPhaseCrossing, ih]
      omega

/-- **Counting conversion formula**: the crossing two-qubit count is the crossing
`CZ` count plus the crossing `CPhase` count. -/
theorem crossing2q_eq_crossingCZ_add_crossingCPhase {n : ℕ} (C : Circuit n)
    (S : Finset (Fin n)) :
    crossing2q C S = crossingCZ C S + crossingCPhase C S :=
  circuitCrossing_eq_gateCZCrossing_add_gateCPhaseCrossing S C

/-! #### The `Circuit` bound through the translation -/

/-- **`P9.55` cut-rank half for the `Circuit` syntax, unconditional counting.**
Every `Circuit` (arbitrary one-qubit gates, `CZ` and arbitrary-angle `CPhase`,
arbitrary depth) at most multiplies the cut rank by `2` per crossing two-qubit
gate occurrence: exponent `crossing2q C S`. -/
theorem cutRank_applyCircuit_le_two_pow_crossing2q_viaGateSteps {n : ℕ} (C : Circuit n)
    (ψ : State n) (S : Finset (Fin n)) :
    cutRank (applyCircuit C ψ) S ≤ 2 ^ crossing2q C S * cutRank ψ S := by
  rw [applyCircuit_eq_gateStepCircuitApply, ← gateStepCircuitCrossing_toGateStepCircuit]
  exact cutRank_gateStepCircuitApply_le_two_pow _ ψ S

/-- **The displayed conversion form of the `Circuit` bound**: the exponent is the
crossing `CZ` count plus the crossing `CPhase` count. -/
theorem cutRank_applyCircuit_le_two_pow_cz_add_cphase {n : ℕ} (C : Circuit n)
    (ψ : State n) (S : Finset (Fin n)) :
    cutRank (applyCircuit C ψ) S ≤
      2 ^ (crossingCZ C S + crossingCPhase C S) * cutRank ψ S := by
  rw [← crossing2q_eq_crossingCZ_add_crossingCPhase]
  exact cutRank_applyCircuit_le_two_pow_crossing2q_viaGateSteps C ψ S

/-- **The `CZ`-counted bound of `P9.55`, again through the translation.** For a
`CPhase`-free circuit the two-qubit count coincides with the `CZ` count, so the
bound is `2 ^ crossingCZ C S · cutRank ψ S`. -/
theorem cutRank_applyCircuit_le_two_pow_crossing_viaGateSteps {n : ℕ} (C : Circuit n)
    (ψ : State n) (S : Finset (Fin n)) (h : CircuitNoCPhase C) :
    cutRank (applyCircuit C ψ) S ≤ 2 ^ crossingCZ C S * cutRank ψ S := by
  have hcount : crossing2q C S = crossingCZ C S := crossing2q_eq_crossingCZ_of_noCPhase C S h
  rw [← hcount]
  exact cutRank_applyCircuit_le_two_pow_crossing2q_viaGateSteps C ψ S

/-- The product-input form of the unconditional `Circuit` bound. -/
theorem cutRank_applyCircuit_allZero_le_two_pow_crossing2q {n : ℕ} (C : Circuit n)
    (S : Finset (Fin n)) :
    cutRank (applyCircuit C (allZeroState n)) S ≤ 2 ^ crossing2q C S := by
  calc cutRank (applyCircuit C (allZeroState n)) S
      ≤ 2 ^ crossing2q C S * cutRank (allZeroState n) S :=
        cutRank_applyCircuit_le_two_pow_crossing2q_viaGateSteps C _ S
    _ ≤ 2 ^ crossing2q C S * 1 := Nat.mul_le_mul_left _ (cutRank_allZero_le_one S)
    _ = 2 ^ crossing2q C S := Nat.mul_one _

/-! #### The earlier `Step` language embeds into `GateStep` -/

/-- The `Step` language embeds into `GateStep` (same one-qubit matrices, same
`CZ`). -/
def Step.toGateStep {n : ℕ} : Step n → GateStep n
  | Step.oneq U i => GateStep.oneq U i
  | Step.cz i j => GateStep.cz i j

lemma gateStepApply_stepToGateStep {n : ℕ} (s : Step n) (ψ : State n) :
    (Step.toGateStep s).apply ψ = s.apply ψ := by
  cases s <;> rfl

lemma gateStepCrossing2q_stepToGateStep {n : ℕ} (S : Finset (Fin n)) (s : Step n) :
    (Step.toGateStep s).crossing2q S = s.crossing S := by
  cases s <;> rfl

/-- A `Step` layer becomes a `GateStep` layer. -/
def stepLayerToGateStepLayer {n : ℕ} (L : StepLayer n) : GateStepLayer n :=
  L.map Step.toGateStep

/-- A `Step` circuit becomes a `GateStep` circuit. -/
def stepCircuitToGateStepCircuit {n : ℕ} (C : StepCircuit n) : GateStepCircuit n :=
  C.map stepLayerToGateStepLayer

lemma gateStepLayerApply_stepLayerToGateStepLayer {n : ℕ} (L : StepLayer n)
    (ψ : State n) :
    gateStepLayerApply (stepLayerToGateStepLayer L) ψ = stepLayerApply L ψ := by
  induction L with
  | nil => rfl
  | cons s t ih =>
      show (Step.toGateStep s).apply (gateStepLayerApply (stepLayerToGateStepLayer t) ψ) =
        s.apply (stepLayerApply t ψ)
      rw [ih, gateStepApply_stepToGateStep]

lemma gateStepCircuitApply_stepCircuitToGateStepCircuit {n : ℕ} (C : StepCircuit n)
    (ψ : State n) :
    gateStepCircuitApply (stepCircuitToGateStepCircuit C) ψ = stepCircuitApply C ψ := by
  induction C with
  | nil => rfl
  | cons L t ih =>
      show gateStepLayerApply (stepLayerToGateStepLayer L)
        (gateStepCircuitApply (stepCircuitToGateStepCircuit t) ψ) =
        stepLayerApply L (stepCircuitApply t ψ)
      rw [ih, gateStepLayerApply_stepLayerToGateStepLayer]

lemma gateStepLayerCrossing_stepLayerToGateStepLayer {n : ℕ} (S : Finset (Fin n))
    (L : StepLayer n) :
    gateStepLayerCrossing S (stepLayerToGateStepLayer L) = stepLayerCrossing S L := by
  induction L with
  | nil => rfl
  | cons s t ih =>
      show (Step.toGateStep s).crossing2q S +
          gateStepLayerCrossing S (stepLayerToGateStepLayer t) =
        s.crossing S + stepLayerCrossing S t
      rw [gateStepCrossing2q_stepToGateStep S s, ih]

/-- **The crossing count is preserved by the embedding of `Step` into
`GateStep`.** -/
lemma gateStepCircuitCrossing_stepCircuitToGateStepCircuit {n : ℕ} (S : Finset (Fin n))
    (C : StepCircuit n) :
    gateStepCircuitCrossing S (stepCircuitToGateStepCircuit C) = stepCircuitCrossing S C := by
  induction C with
  | nil => rfl
  | cons L t ih =>
      show gateStepLayerCrossing S (stepLayerToGateStepLayer L) +
          gateStepCircuitCrossing S (stepCircuitToGateStepCircuit t) =
        stepLayerCrossing S L + stepCircuitCrossing S t
      rw [gateStepLayerCrossing_stepLayerToGateStepLayer, ih]

/-- The earlier `Step`-level bound is the image of the `GateStep` bound under the
embedding. -/
theorem cutRank_stepCircuitApply_le_two_pow_viaGateStep {n : ℕ} (C : StepCircuit n)
    (ψ : State n) (S : Finset (Fin n)) :
    cutRank (stepCircuitApply C ψ) S ≤ 2 ^ stepCircuitCrossing S C * cutRank ψ S := by
  rw [← gateStepCircuitApply_stepCircuitToGateStepCircuit,
    ← gateStepCircuitCrossing_stepCircuitToGateStepCircuit]
  exact cutRank_gateStepCircuitApply_le_two_pow _ ψ S

/-! #### Bond as Schmidt rank: `bondAt`

Proposition P9.55 is stated in terms of the bond dimension `χ_k` across the
`k`-th cut of a fixed site order. In this development the bond dimension is the
Schmidt rank, i.e. the rank of the cut matrix, so we fix

`bondAt ψ S := cutRank ψ S`.

The theorems below are the `P9.55` statement in this vocabulary: one for a
general input state, one with the `CZ`-only count under `CircuitNoCPhase`, and
one for the all-zero product input. They are direct re-statements of the
cut-rank bounds above; no MPS construction is used, and the explicit MPS of
`QCircuitBond.lean` is an independent auxiliary result. -/

/-- The **bond dimension across the cut `S`**, defined as the Schmidt rank of the
state, i.e. the rank of its cut matrix (`cutRank`). -/
def bondAt {n : ℕ} (ψ : State n) (S : Finset (Fin n)) : ℕ := cutRank ψ S

/-- **P9.55, bond form.** A circuit of arbitrary one-qubit gates and two-qubit
`CZ`/`CPhase` gates multiplies the bond dimension across any cut by at most
`2 ^ crossing2q`. For a `CPhase`-free (in particular `CZ`-only) circuit,
`crossing2q` is the number of crossing `CZ` gates, which is the count `w_k` of
P9.55. -/
theorem bondAt_applyCircuit_le_two_pow_crossing2q {n : ℕ} (C : Circuit n) (ψ : State n)
    (S : Finset (Fin n)) :
    bondAt (applyCircuit C ψ) S ≤ 2 ^ crossing2q C S * bondAt ψ S :=
  cutRank_applyCircuit_le_two_pow_crossing2q_viaGateSteps C ψ S

/-- **P9.55, bond form with the `CZ`-only count.** For a `CPhase`-free circuit the
exponent is `crossingCZ C S`, the number of `CZ` gate occurrences crossing the
cut, i.e. the `w_k` of the source statement. -/
theorem bondAt_applyCircuit_le_two_pow_crossing {n : ℕ} (C : Circuit n) (ψ : State n)
    (S : Finset (Fin n)) (h : CircuitNoCPhase C) :
    bondAt (applyCircuit C ψ) S ≤ 2 ^ crossingCZ C S * bondAt ψ S :=
  cutRank_applyCircuit_le_two_pow_crossing_viaGateSteps C ψ S h

/-- **P9.55, bond form from the all-zero product input.** Since
`cutRank |0^n⟩ S ≤ 1`, the input factor drops out and the bond of the output is
at most `2 ^ crossing2q`. -/
theorem bondAt_applyCircuit_allZero_le_two_pow_crossing2q {n : ℕ} (C : Circuit n)
    (S : Finset (Fin n)) :
    bondAt (applyCircuit C (allZeroState n)) S ≤ 2 ^ crossing2q C S :=
  cutRank_applyCircuit_allZero_le_two_pow_crossing2q C S

/-! #### Sanity checks -/

/-- A crossing `CPhase` contributes `1` to the two-qubit count. -/
example : crossing2q [([Gate.CPhase 0 2 1] : Layer 4)] ({0, 1} : Finset (Fin 4)) = 1 := by
  decide

/-- The same crossing `CPhase` contributes `0` to the `CZ`-only count. -/
example : crossingCZ [([Gate.CPhase 0 2 1] : Layer 4)] ({0, 1} : Finset (Fin 4)) = 0 := by
  decide

/-- ... and `1` to the `CPhase` count, so that the split formula holds here. -/
example : crossingCPhase [([Gate.CPhase 0 2 1] : Layer 4)] ({0, 1} : Finset (Fin 4)) = 1 := by
  decide

/-- One layer with `H`, a crossing `CZ` and a crossing `CPhase`: the translated
step circuit counts `2`. -/
example : gateStepCircuitCrossing ({0, 1} : Finset (Fin 4))
    (toGateStepCircuit [([Gate.H 0, Gate.CZ 1 3, Gate.CPhase 0 2 Real.pi] : Layer 4)]) = 2 := by
  decide

/-- The all-zero input makes the unconditional `Circuit` bound unconditional in
`cutRank ψ S`; here the `CPhase π` counterexample circuit gives `≤ 2`. -/
example : cutRank (applyCircuit cphasePiCircuit constOneState) cutZero ≤ 2 := by
  have h := cutRank_applyCircuit_le_two_pow_crossing2q_viaGateSteps cphasePiCircuit
    constOneState cutZero
  have hcount : crossing2q cphasePiCircuit cutZero = 1 := by decide
  rw [hcount, pow_one] at h
  calc cutRank (applyCircuit cphasePiCircuit constOneState) cutZero
      ≤ 2 * cutRank constOneState cutZero := h
    _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 (cutRank_constOneState_le_one)
    _ = 2 := by norm_num

/-- **The two-qubit count is attained by the `CPhase π` counterexample**: the
output cut rank is `2 = 2 ^ (crossing2q count) · 1`. So counting `CPhase` in the
exponent is exactly what this instance needs. -/
theorem crossing2q_cphasePi_bound_attained :
    cutRank (applyCircuit cphasePiCircuit constOneState) cutZero
      = 2 ^ crossing2q cphasePiCircuit cutZero * 1 := by
  have hcirc : applyCircuit cphasePiCircuit constOneState
      = applyCPhase 0 1 Real.pi constOneState := rfl
  have hcount : crossing2q cphasePiCircuit cutZero = 1 := by decide
  rw [hcirc, cutRank_cphasePi_constOneState, hcount, pow_one, Nat.mul_one]

end

end QuantumComplexityTheory.Shallow2DBoundary
