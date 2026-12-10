import QuantumComplexityTheory.Shallow2DBoundary.StripFactor

/-!

# shallow-2d formalization: the first `CZ` layer is lazy on `|0…0⟩` (inventory `P9.16`)

Source: the research draft §9.20.1,
proposition P9.16 (P14 fact F4). Since `CZ |0⟩^{⊗n} = |0⟩^{⊗n}` with global phase `1`,
the **first applied** two-qubit layer of an `ℱ_HVH(L)` circuit can be deleted: the output
state is pointwise identical (same parameters) to the circuit with only `L - 1`
effective two-qubit layers. This file formalizes the gate-, layer- and circuit-level
statements together with the `H,V,H` specialization with a leading `CZ` layer.

## Layer order (interface note)

`applyCircuit` is a right fold (`Basic.lean`): `applyCircuit [L₁, L₂, L₃] ψ` applies
`L₃` first, then `L₂`, then `L₁`. Hence the **first applied** layer is the *last*
element of the list, and the faithful formal statement of "delete the first `CZ` layer"
concerns a circuit of the shape `C ++ [czLayer pairs]`. The literal statement
`applyCircuit (czLayer pairs :: C) |0…0⟩ = applyCircuit C |0…0⟩` would say that a `CZ`
layer applied *last* is lazy, which is false:
`not_applyCircuit_cons_czLayer_allZero` is a one-qubit counterexample. The valid
head-position form `applyCircuit_cons_czLayer_allZero_of` carries the extra hypothesis
that the rest of the circuit still outputs `|0…0⟩`.

## Main results

* `applyCZ_eq_self_of_eq_zero` — `CZ` fixes any state that vanishes on every basis
  string with both edge bits set;
* `applyCZ_allZero` — `applyCZ i j (allZeroState n) = allZeroState n`;
* `applyLayer_czLayer_eq_self_of_eq_zero` / `applyLayer_czLayer_allZero` — the same for
  a whole `CZ` layer given by an edge list;
* `applyCircuit_append_czLayer_allZero` — **P9.16 at the circuit level**: deleting the
  first applied `CZ` layer does not change the state prepared from `|0…0⟩`;
* `exists_circuit_one_layer_shorter_of_firstAppliedCZ` — the same statement as "there is
  a circuit with exactly one fewer layer preparing the same state";
* `brickworkHVHLeadingCZ_allZero` — the `H,V,H` specialization with a leading `CZ`
  layer: the state equals the one of the `H,V,H` circuit `brickworkHVH`.

## What this file does not claim

It does not claim proposition P9.13, P9.17 or any part of `ℱ_HVH` completion: only the
laziness of the first `CZ` layer is proved.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-- A one-layer circuit is a single layer application. -/
lemma applyCircuit_singleton {n : ℕ} (L : Layer n) (ψ : State n) :
    applyCircuit [L] ψ = applyLayer L ψ := rfl

/-! ### The gate-level laziness -/

/-- `CZ` fixes every state that vanishes on all basis strings with both edge bits set.
This is the general reason why the all-zero state is lazy under a `CZ` layer. -/
theorem applyCZ_eq_self_of_eq_zero {n : ℕ} (i j : Fin n) (ψ : State n)
    (h : ∀ x : BitString n, x i = true → x j = true → ψ x = 0) :
    applyCZ i j ψ = ψ := by
  funext x
  unfold applyCZ
  by_cases hx : x i = true ∧ x j = true
  · rw [ite_eq_left hx, h x hx.1 hx.2, neg_zero]
  · rw [ite_eq_right hx]

/-- **`CZ` is the identity on the all-zero state.** -/
theorem applyCZ_allZero {n : ℕ} (i j : Fin n) :
    applyCZ i j (allZeroState n) = allZeroState n := by
  refine applyCZ_eq_self_of_eq_zero i j _ (fun x hi _ => ?_)
  unfold allZeroState
  rw [ite_eq_right]
  intro hall
  have hxi := hall i
  rw [hi] at hxi
  exact Bool.noConfusion hxi

/-! ### The layer-level laziness -/

/-- A `CZ` layer given by an edge list fixes every state vanishing on the corresponding
"both bits set" basis strings. -/
theorem applyLayer_czLayer_eq_self_of_eq_zero {n : ℕ}
    (pairs : List (Fin n × Fin n)) (ψ : State n)
    (h : ∀ p ∈ pairs, ∀ x : BitString n, x p.1 = true → x p.2 = true → ψ x = 0) :
    applyLayer (czLayer pairs) ψ = ψ := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
      have hih : ∀ q ∈ ps, ∀ x : BitString n, x q.1 = true → x q.2 = true → ψ x = 0 :=
        fun q hq => h q (List.mem_cons_of_mem p hq)
      show applyGate (Gate.CZ p.1 p.2) (applyLayer (czLayer ps) ψ) = ψ
      rw [ih hih]
      exact applyCZ_eq_self_of_eq_zero p.1 p.2 ψ (h p List.mem_cons_self)

/-- **A whole `CZ` layer is the identity on the all-zero state.** -/
theorem applyLayer_czLayer_allZero {n : ℕ} (pairs : List (Fin n × Fin n)) :
    applyLayer (czLayer pairs) (allZeroState n) = allZeroState n := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
      show applyGate (Gate.CZ p.1 p.2) (applyLayer (czLayer ps) (allZeroState n)) =
        allZeroState n
      rw [ih]
      exact applyCZ_allZero p.1 p.2

/-! ### The circuit-level laziness -/

/-- Circuits compose by a right fold: applying `C₁` after `C₂` equals applying the
concatenation. -/
theorem applyCircuit_append {n : ℕ} (C₁ C₂ : List (Layer n)) (ψ : State n) :
    applyCircuit (C₁ ++ C₂) ψ = applyCircuit C₁ (applyCircuit C₂ ψ) := by
  induction C₁ with
  | nil => rfl
  | cons L t ih =>
      show applyLayer L (applyCircuit (t ++ C₂) ψ) =
        applyLayer L (applyCircuit t (applyCircuit C₂ ψ))
      rw [ih]

/-- **P9.16 at the circuit level.** A `CZ` layer applied *first* (i.e. the last element
of the list, by the right-fold convention of `applyCircuit`) does not change the state
prepared from the all-zero state, so it can be deleted. -/
theorem applyCircuit_append_czLayer_allZero {n : ℕ} (C : List (Layer n))
    (pairs : List (Fin n × Fin n)) :
    applyCircuit (C ++ [czLayer pairs]) (allZeroState n) =
      applyCircuit C (allZeroState n) := by
  rw [applyCircuit_append, applyCircuit_singleton, applyLayer_czLayer_allZero]

/-- A circuit whose first applied layer is a `CZ` layer: the circuit ends with a `CZ`
layer in list order. -/
def FirstAppliedIsCZ {n : ℕ} (C : List (Layer n)) : Prop :=
  ∃ C' : List (Layer n), ∃ pairs : List (Fin n × Fin n), C = C' ++ [czLayer pairs]

/-- **Effective layer count `L - 1`.** A circuit whose first applied layer is a `CZ`
layer produces the same state from `|0…0⟩` as a circuit with exactly one fewer layer. -/
theorem exists_circuit_one_layer_shorter_of_firstAppliedCZ {n : ℕ} {C : List (Layer n)}
    (h : FirstAppliedIsCZ C) :
    ∃ C' : List (Layer n), C'.length + 1 = C.length ∧
      applyCircuit C (allZeroState n) = applyCircuit C' (allZeroState n) := by
  obtain ⟨C', pairs, rfl⟩ := h
  exact ⟨C', by simp, applyCircuit_append_czLayer_allZero C' pairs⟩

/-- The `H,V,H` layout with an extra leading `CZ` layer: in application order the
circuit runs `czLayer first`, then `H`, then `czLayer second`, then `H`. -/
def brickworkHVHLeadingCZ {n : ℕ} (first second : List (Fin n × Fin n)) : List (Layer n) :=
  List.append (brickworkHVH second) [czLayer first]

/-- **Depth-three `H,V,H` with a leading `CZ` layer.** Deleting the first applied `CZ`
layer leaves the prepared state unchanged, so the leading layer is inert on `|0…0⟩`. -/
theorem brickworkHVHLeadingCZ_allZero {n : ℕ} (first second : List (Fin n × Fin n)) :
    applyCircuit (brickworkHVHLeadingCZ first second) (allZeroState n) =
      applyCircuit (brickworkHVH second) (allZeroState n) := by
  rw [brickworkHVHLeadingCZ]
  exact applyCircuit_append_czLayer_allZero _ _

/-- A `CZ` layer applied *last* is lazy when the rest of the circuit still outputs
`|0…0⟩`; this conditional form is the only valid reading of the head position. -/
theorem applyCircuit_cons_czLayer_allZero_of {n : ℕ} (C : List (Layer n))
    (pairs : List (Fin n × Fin n))
    (h : applyCircuit C (allZeroState n) = allZeroState n) :
    applyCircuit (czLayer pairs :: C) (allZeroState n) = allZeroState n := by
  show applyLayer (czLayer pairs) (applyCircuit C (allZeroState n)) = allZeroState n
  rw [h, applyLayer_czLayer_allZero]

/-! ### A two-qubit computation: the head position is not lazy -/

/-- Two `RY π` gates on `|00⟩` prepare `|11⟩` up to nothing: the amplitude at `11` is `1`. -/
lemma ryPiPair_allZero_true :
    apply1q (ryMatrix Real.pi) (0 : Fin 2)
        (apply1q (ryMatrix Real.pi) 1 (allZeroState 2)) (fun _ => true) = 1 := by
  simp [apply1q, ryMatrix, bitIdx, allZeroState]

lemma ryPiPair_circuit_true :
    applyCircuit [([Gate.RY 0 Real.pi, Gate.RY 1 Real.pi] : Layer 2)]
        (allZeroState 2) (fun _ => true) = 1 := by
  show apply1q (ryMatrix Real.pi) (0 : Fin 2)
    (apply1q (ryMatrix Real.pi) 1 (allZeroState 2)) (fun _ => true) = 1
  exact ryPiPair_allZero_true

/-- The same preparation followed by a `CZ` layer on the genuine edge `(0,1)`: the
amplitude at `11` becomes `-1`. -/
lemma czRyPair_circuit_true :
    applyCircuit (czLayer [((0 : Fin 2), (1 : Fin 2))] ::
        [([Gate.RY 0 Real.pi, Gate.RY 1 Real.pi] : Layer 2)])
      (allZeroState 2) (fun _ => true) = -1 := by
  show applyCZ (0 : Fin 2) 1
    (apply1q (ryMatrix Real.pi) 0 (apply1q (ryMatrix Real.pi) 1 (allZeroState 2)))
    (fun _ => true) = -1
  simp [applyCZ, ryPiPair_allZero_true]

/-- The uncontaminated head-position statement is false. On two qubits, `RY π` on both
qubits prepares `|11⟩`, on which `CZ (0,1)` acts by `-1`; deleting the `CZ` layer is not
state-preserving. (This is a genuine two-qubit edge, not the degenerate `i = j` case.) -/
theorem not_applyCircuit_cons_czLayer_allZero :
    applyCircuit (czLayer [((0 : Fin 2), (1 : Fin 2))] ::
        [([Gate.RY 0 Real.pi, Gate.RY 1 Real.pi] : Layer 2)])
      (allZeroState 2) ≠
    applyCircuit [([Gate.RY 0 Real.pi, Gate.RY 1 Real.pi] : Layer 2)]
      (allZeroState 2) := by
  intro h
  have h1 := congrFun h (fun _ : Fin 2 => true)
  rw [czRyPair_circuit_true, ryPiPair_circuit_true] at h1
  norm_num at h1

/-! ### Sanity checks on small registers -/

example :
    applyCZ (0 : Fin 2) 1 (allZeroState 2) = allZeroState 2 :=
  applyCZ_allZero 0 1

example :
    applyLayer (czLayer [((0 : Fin 2), (1 : Fin 2)), (1, 0)]) (allZeroState 2) =
      allZeroState 2 :=
  applyLayer_czLayer_allZero _

example :
    applyCircuit (([czLayer [((0 : Fin 2), (1 : Fin 2))]] ++
        [czLayer [(1, 0)]]) : List (Layer 2)) (allZeroState 2) =
      applyCircuit [czLayer [((0 : Fin 2), (1 : Fin 2))]] (allZeroState 2) :=
  applyCircuit_append_czLayer_allZero _ _

example :
    applyCircuit (brickworkHVHLeadingCZ [((0 : Fin 3), (1 : Fin 3))] [(1, 2)])
        (allZeroState 3) =
      applyCircuit (brickworkHVH [((1 : Fin 3), (2 : Fin 3))]) (allZeroState 3) :=
  brickworkHVHLeadingCZ_allZero _ _

end QuantumComplexityTheory.Shallow2DBoundary
