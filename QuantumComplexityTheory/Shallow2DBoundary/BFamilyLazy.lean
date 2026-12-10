import QuantumComplexityTheory.Shallow2DBoundary.FirstCZLazy

/-!

# shallow-2d formalization: B-family first-layer `CZ` laziness (inventory `P11.7`)

Source: the research draft §11.20.5,
proposition P11.7 (P17 proposition B1), together with the R383 layer order
documented in `DELTA-DECAY-P13.md` §1.2 and its R390 correction in §4.5. R383's
`make_ops` builds the B family from three stages `H₀`, `V`, `H₁`; inside each
stage the two-qubit `CZ` layer is applied **first** and the single-qubit layer
**afterwards**, starting from `|0…0⟩`. Consequently the first applied two-qubit
layer is `CZ_{H₀}`, which fixes `|0…0⟩`, so deleting it does not change the
prepared state nor the output distribution. The B family is therefore a circuit
with **two** effective `CZ` layers, not three.

## Layer order (interface note)

`applyCircuit` is a right fold (`Basic.lean`): `applyCircuit [L₁, L₂, L₃] ψ`
applies `L₃` first, then `L₂`, then `L₁`. Hence the **first applied** layer is the
*last* element of the list, exactly as in `FirstCZLazy.lean`. With that
convention the R383 application order
`CZ_{H₀}, U₁, CZ_V, U₂, CZ_{H₁}, U₃` is the list

```
[U₃, czLayer H₁, U₂, czLayer V, U₁, czLayer H₀]
```

and deleting the first applied `CZ` layer removes the **last** list element. The
theorem `bFamily_firstCZ_lazy` below states this faithful reading. The literal
head-position reading `czLayer pairs :: rest`, which deletes the *last applied*
`CZ` layer, is recorded as `bFamily_cons_firstCZ_lazy` under the necessary
hypothesis that `rest` still outputs `|0…0⟩`; the unconditional head-position
statement is false (`not_applyCircuit_cons_czLayer_allZero` in
`FirstCZLazy.lean`).

The model's `Gate` carriers are `H`, `RY`, `RZ`, `CZ` and `CPhase`, so an
arbitrary Haar `U(2)` single-qubit layer cannot be written gate by gate. The
single-qubit layers `U₁`, `U₂`, `U₃` are therefore kept as arbitrary `Layer n`;
the laziness argument only inspects the first applied `CZ` layer, so this
abstraction loses nothing for the statement proved here.

## Main results

* `bFamilyCircuit` — the R383 B family in `applyCircuit` list order, six layers;
* `bFamilyReduced` / `bFamilyCircuit_eq_append` — the same circuit with the first
  applied `CZ` layer deleted (five layers, two effective `CZ` layers);
* **`bFamily_firstCZ_lazy`** — **P11.7**: the B-family state equals the state of
  the two-effective-`CZ` circuit;
* `bFamily_cons_firstCZ_lazy` — the literal list-head reading, with its necessary
  hypothesis, obtained directly from `applyCircuit_cons_czLayer_allZero_of`;
* `BFamilyOrder` / `BFamilyOrder.firstAppliedIsCZ` — the layer-order predicate and
  its `FirstAppliedIsCZ` instance;
* `bFamily_one_layer_shorter` — "there is a circuit with exactly one fewer layer
  preparing the same state" for every B-family circuit;
* `bFamily_outputDistribution_eq` — equality of output distributions as a direct
  consequence of state equality.

## What this file does not claim

It does not claim P11.8 (exact factorization along `G_eff` components), any
`δ_*` or cut-rank statement, the B-family numerical data, or the
`F_CZ_SU2(3)` gate order of `CZSU2-P14.md`. It also does not synchronize the
inventory row `P11.7`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-! ### The R383 B-family layer order -/

/-- The B family with its first applied `CZ` layer deleted. In application order
this is `U₃ CZ_{H₁} U₂ CZ_V U₁`: two effective `CZ` layers and three 1q layers,
the form displayed in proposition P11.7 of the source document. -/
def bFamilyReduced {n : ℕ} (v h1 : List (Fin n × Fin n))
    (U1 U2 U3 : Layer n) : Circuit n :=
  [U3, czLayer h1, U2, czLayer v, U1]

/-- R383 B family in `applyCircuit` list order. Because `applyCircuit` is a right
fold, applying this list to a state runs
`CZ_{H₀}, U₁, CZ_V, U₂, CZ_{H₁}, U₃`, i.e. three stages in which the 2q `CZ`
layer comes before the 1q layer, with the first applied 2q layer being `CZ_{H₀}`. -/
def bFamilyCircuit {n : ℕ} (h0 v h1 : List (Fin n × Fin n))
    (U1 U2 U3 : Layer n) : Circuit n :=
  List.append (bFamilyReduced v h1 U1 U2 U3) [czLayer h0]

/-- The full B-family list is the reduced list followed, in list order, by the
first applied `CZ` layer (which is therefore the last element). -/
lemma bFamilyCircuit_eq_append {n : ℕ} (h0 v h1 : List (Fin n × Fin n))
    (U1 U2 U3 : Layer n) :
    bFamilyCircuit h0 v h1 U1 U2 U3 =
      List.append (bFamilyReduced v h1 U1 U2 U3) [czLayer h0] := rfl

/-- The R383 B-family layer order as a predicate on circuits: six alternating
layers `CZ, U, CZ, U, CZ, U` in application order. -/
def BFamilyOrder {n : ℕ} (C : Circuit n) : Prop :=
  ∃ (h0 v h1 : List (Fin n × Fin n)) (U1 U2 U3 : Layer n),
    C = bFamilyCircuit h0 v h1 U1 U2 U3

/-! ### P11.7: deleting the first applied `CZ` layer -/

/-- **P11.7 (B1): the first applied `CZ` layer of the B family is inert.** The
B-family state prepared from `|0…0⟩` equals the state of the same circuit with
the first applied `CZ` layer deleted, i.e. the two-effective-`CZ` circuit
`U₃ CZ_{H₁} U₂ CZ_V U₁ |0…0⟩`. -/
theorem bFamily_firstCZ_lazy {n : ℕ} (h0 v h1 : List (Fin n × Fin n))
    (U1 U2 U3 : Layer n) :
    applyCircuit (bFamilyCircuit h0 v h1 U1 U2 U3) (allZeroState n) =
      applyCircuit (bFamilyReduced v h1 U1 U2 U3) (allZeroState n) := by
  rw [bFamilyCircuit_eq_append]
  exact applyCircuit_append_czLayer_allZero _ _

/-- **Three-stage corollary.** If the full circuit has the six-layer B-family
shape `CZ, U, CZ, U, CZ, U` in application order, its state equals that of the
five-layer circuit obtained by deleting the first `CZ` layer, which still has two
`CZ` layers. This is `bFamily_firstCZ_lazy` with the shape written out. -/
theorem bFamily_threeStage_allZero {n : ℕ} (h0 v h1 : List (Fin n × Fin n))
    (U1 U2 U3 : Layer n) :
    applyCircuit [U3, czLayer h1, U2, czLayer v, U1, czLayer h0] (allZeroState n) =
      applyCircuit [U3, czLayer h1, U2, czLayer v, U1] (allZeroState n) :=
  bFamily_firstCZ_lazy h0 v h1 U1 U2 U3

/-- The literal list-head reading requested for the inventory row: a `CZ` layer
placed at the head of the list (i.e. applied *last* by the right-fold convention)
is inert on `|0…0⟩` provided the rest of the circuit still outputs `|0…0⟩`. This
is exactly `applyCircuit_cons_czLayer_allZero_of`, restated as an equality between
the two circuit states. -/
theorem bFamily_cons_firstCZ_lazy {n : ℕ} (rest : Circuit n)
    (pairs : List (Fin n × Fin n))
    (h : applyCircuit rest (allZeroState n) = allZeroState n) :
    applyCircuit (czLayer pairs :: rest) (allZeroState n) =
      applyCircuit rest (allZeroState n) := by
  rw [applyCircuit_cons_czLayer_allZero_of rest pairs h, h]

/-! ### Shape consequences -/

/-- Every circuit in the R383 B-family layer order has its first applied layer
equal to a `CZ` layer. -/
theorem BFamilyOrder.firstAppliedIsCZ {n : ℕ} {C : Circuit n}
    (h : BFamilyOrder C) : FirstAppliedIsCZ C := by
  obtain ⟨h0, v, h1, U1, U2, U3, rfl⟩ := h
  exact ⟨bFamilyReduced v h1 U1 U2 U3, h0, bFamilyCircuit_eq_append h0 v h1 U1 U2 U3⟩

/-- **Effective layer count `L - 1`** for the B family: every B-family circuit
preparing some state from `|0…0⟩` can be replaced by a circuit with exactly one
fewer layer preparing the same state. -/
theorem bFamily_one_layer_shorter {n : ℕ} (h0 v h1 : List (Fin n × Fin n))
    (U1 U2 U3 : Layer n) :
    ∃ C' : Circuit n, C'.length + 1 = (bFamilyCircuit h0 v h1 U1 U2 U3).length ∧
      applyCircuit (bFamilyCircuit h0 v h1 U1 U2 U3) (allZeroState n) =
        applyCircuit C' (allZeroState n) :=
  exists_circuit_one_layer_shorter_of_firstAppliedCZ
    ⟨bFamilyReduced v h1 U1 U2 U3, h0, bFamilyCircuit_eq_append h0 v h1 U1 U2 U3⟩

/-! ### Output distributions -/

/-- Computational-basis output distribution of a state: the squared modulus of
each amplitude. -/
def outputDistribution {n : ℕ} (ψ : State n) : BitString n → ℝ :=
  fun x => Complex.normSq (ψ x)

/-- **P11.7, distribution form.** Equal states give equal output distributions,
so deleting the B family's first applied `CZ` layer leaves the output distribution
unchanged. -/
theorem bFamily_outputDistribution_eq {n : ℕ} (h0 v h1 : List (Fin n × Fin n))
    (U1 U2 U3 : Layer n) :
    outputDistribution (applyCircuit (bFamilyCircuit h0 v h1 U1 U2 U3)
        (allZeroState n)) =
      outputDistribution (applyCircuit (bFamilyReduced v h1 U1 U2 U3)
        (allZeroState n)) := by
  rw [bFamily_firstCZ_lazy]

/-! ### Sanity checks on a two-qubit register -/

example :
    applyCircuit (bFamilyCircuit [] [] []
        [Gate.RY 0 Real.pi] [Gate.RY 1 Real.pi] [Gate.H 0]) (allZeroState 2) =
      applyCircuit (bFamilyReduced [] []
        [Gate.RY 0 Real.pi] [Gate.RY 1 Real.pi] [Gate.H 0]) (allZeroState 2) :=
  bFamily_firstCZ_lazy [] [] [] _ _ _

example :
    applyCircuit ([([Gate.H 0] : Layer 2), czLayer [((0 : Fin 2), (1 : Fin 2))],
        ([Gate.RY 1 Real.pi] : Layer 2), czLayer [],
        ([Gate.RY 0 Real.pi] : Layer 2), czLayer [((0 : Fin 2), (1 : Fin 2))]]
        : Circuit 2) (allZeroState 2) =
      applyCircuit ([([Gate.H 0] : Layer 2), czLayer [((0 : Fin 2), (1 : Fin 2))],
        ([Gate.RY 1 Real.pi] : Layer 2), czLayer [],
        ([Gate.RY 0 Real.pi] : Layer 2)] : Circuit 2) (allZeroState 2) :=
  bFamily_threeStage_allZero [((0 : Fin 2), (1 : Fin 2))] [] [((0 : Fin 2), (1 : Fin 2))]
    [Gate.RY 0 Real.pi] [Gate.RY 1 Real.pi] [Gate.H 0]

example :
    outputDistribution (applyCircuit (bFamilyCircuit [] [] []
        [Gate.H 0] [Gate.H 1] [Gate.RY 0 Real.pi]) (allZeroState 2)) =
      outputDistribution (applyCircuit (bFamilyReduced [] []
        [Gate.H 0] [Gate.H 1] [Gate.RY 0 Real.pi]) (allZeroState 2)) :=
  bFamily_outputDistribution_eq [] [] [] _ _ _

end QuantumComplexityTheory.Shallow2DBoundary
