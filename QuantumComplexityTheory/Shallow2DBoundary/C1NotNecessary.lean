import QuantumComplexityTheory.Shallow2DBoundary.C1Sufficient

/-!

# shallow-2d formalization: the `Z`-purity criterion C1 is not necessary (P3.2)

Source: the research draft §3.2,
proposition P3.2 ("C1 非必要"), inventory line `P3.2`.  The underlying certificate is
R273, see the research draft §3.

T3.1 (`C1Sufficient.lean`) proves that a product input stays a product across the cut
after a single crossing `CZ` layer whenever every crossing edge has at least one
`Z`-pure endpoint at the input of that layer.  Proposition P3.2 says that this
criterion C1 is sufficient but **not necessary**.  This file formalizes one explicit
counterexample; it does not prove any other item of §3.2.

## The counterexample

Register: four qubits, cut `S = {0, 1} | {2, 3}` (that is `leftBits 2 2`).

* product input `ψ = β ⊗ β` with `β = |00⟩ + |11⟩` (an unnormalised Bell pair, see
  the note on normalisation below);
* crossing layer `M = {(0, 2), (1, 3)}`, a matching whose two edges both cross `S`;
* at the input of the layer **no** boundary endpoint is `Z`-pure: every one-qubit
  marginal of `β` is maximally mixed, hence `zq = 0` at all four vertices
  (`not_isZPureAt_counterState`), so the C1 predicate fails (`not_c1HoldsAt`);
* on the support of `ψ` both edges satisfy `x e.1 = x e.2`, so the two `CZ` phases
  are equal and cancel: the layer acts as the identity
  (`applyCZLayer_counterLayer_counterState`);
* the output is therefore `ψ` itself, whose cut rank is one
  (`counterState_applyCZLayer_isRankOne`).

Hence C1 fails while the output is a product state: C1 is not a necessary condition
for a product output.

The state is used **unnormalised**.  `IsRankOneCut` and `IsZPureAt` only test ranks
and zeros, and both are invariant under multiplying the state by a nonzero scalar, so
the normalised Bell pair `2⁻¹ • β` behaves in exactly the same way.

## Why the two-qubit single-edge shape is *not* a counterexample

The C1 predicate is a disjunction over the two endpoints of each crossing edge.  For
`|+⟩ ⊗ |0⟩` across the cut `{0}`, crossed by the single edge `(0, 1)`, qubit `1`
carries `|0⟩`, which *is* `Z`-pure, so this input satisfies C1 and cannot refute
necessity (`plus_zero_c1_holds` and `not_isZPureAt_plus_zero` below record both
halves).  In fact, with one crossing edge and a product input `φL ⊗ φR` the cut
matrix has entries `φL(a) φR(b)` up to the single sign of the edge, so its `2 × 2`
determinant is `-2 φL(0) φL(1) φR(0) φR(1)`; it vanishes exactly when one factor is
`Z`-pure.  A counterexample therefore needs at least two crossing edges, which is the
shape of the R273 certificate formalized here.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. The C1 predicate -/

/-- **The C1 predicate of §3.2** at the input `ψ` of a crossing `CZ` layer `M`: every
edge of `M` has at least one endpoint that is `Z`-pure in `ψ`.  This is the hypothesis
of T3.1 whose necessity P3.2 refutes. -/
def C1HoldsAt {n : ℕ} (ψ : State n) (M : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ M, IsZPureAt ψ e.1 ∨ IsZPureAt ψ e.2

/-! ## 2. The unnormalised Bell pair `|00⟩ + |11⟩` -/

/-- The unnormalised Bell pair `|00⟩ + |11⟩` on two qubits. -/
def bellPair : State 2 := fun x => if x 0 = x 1 then 1 else 0

lemma bellPair_apply (x : BitString 2) :
    bellPair x = if x 0 = x 1 then 1 else 0 := rfl

/-- The support of `bellPair` is exactly the set of constant bit strings. -/
lemma bellPair_ne_zero_iff (x : BitString 2) : bellPair x ≠ 0 ↔ x 0 = x 1 := by
  rw [bellPair_apply]
  by_cases h : x 0 = x 1 <;> simp [h]

lemma bellPair_ne_zero : bellPair ≠ 0 := by
  intro h
  have h0 := congrFun h (fun _ : Fin 2 => false)
  simp [bellPair_apply] at h0

/-- Both basis values are available at either qubit of the support of `bellPair`:
this is the "maximally mixed marginal" statement behind the failure of `Z`-purity. -/
lemma bellPair_exists_bit (i : Fin 2) (b : Bool) :
    ∃ x : BitString 2, x i = b ∧ bellPair x ≠ 0 := by
  cases b
  · exact ⟨fun _ => false, by simp, by simp [bellPair_apply]⟩
  · exact ⟨fun _ => true, by simp, by simp [bellPair_apply]⟩

/-- No qubit of the Bell pair `|00⟩ + |11⟩` is `Z`-pure. -/
theorem not_isZPureAt_bellPair (i : Fin 2) : ¬ IsZPureAt bellPair i := by
  rintro ⟨b, hb⟩
  obtain ⟨x, hx, hne⟩ := bellPair_exists_bit i (!b)
  refine hne (hb x ?_)
  rw [hx]
  cases b <;> simp

/-! ## 3. `Z`-purity of a tensor product, block by block -/

/-- A vertex in the left block of a tensor product is `Z`-pure only if the left factor
is: a factor that takes both values at the vertex refutes `Z`-purity of the product. -/
lemma not_isZPureAt_tensorState_left {m n : ℕ} {L : State m} {R : State n} {i : Fin m}
    (hL : ∀ b : Bool, ∃ a : BitString m, a i = b ∧ L a ≠ 0) (hR : R ≠ 0) :
    ¬ IsZPureAt (tensorState L R) (Fin.castAdd n i) := by
  rintro ⟨b, hb⟩
  obtain ⟨a, hai, ha⟩ := hL (!b)
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hR
  have hbit : appendBit a c (Fin.castAdd n i) = !b := by
    simp [appendBit, hai]
  have hne : appendBit a c (Fin.castAdd n i) ≠ b := by
    rw [hbit]
    cases b <;> simp
  have hzero : tensorState L R (appendBit a c) = 0 := hb _ hne
  rw [tensorState_apply] at hzero
  exact (mul_ne_zero ha hc) hzero

/-- The mirror statement for a vertex in the right block. -/
lemma not_isZPureAt_tensorState_right {m n : ℕ} {L : State m} {R : State n} {j : Fin n}
    (hR : ∀ b : Bool, ∃ c : BitString n, c j = b ∧ R c ≠ 0) (hL : L ≠ 0) :
    ¬ IsZPureAt (tensorState L R) (Fin.natAdd m j) := by
  rintro ⟨b, hb⟩
  obtain ⟨c, hcj, hc⟩ := hR (!b)
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hL
  have hbit : appendBit a c (Fin.natAdd m j) = !b := by
    simp [appendBit, hcj]
  have hne : appendBit a c (Fin.natAdd m j) ≠ b := by
    rw [hbit]
    cases b <;> simp
  have hzero : tensorState L R (appendBit a c) = 0 := hb _ hne
  rw [tensorState_apply] at hzero
  exact (mul_ne_zero ha hc) hzero

/-! ## 4. The counterexample state -/

/-- The product input `ψ = β ⊗ β` on four qubits, with the cut `leftBits 2 2`. -/
def counterState : State 4 := tensorState bellPair bellPair

lemma counterState_apply (x : BitString 4) :
    counterState x = (if x 0 = x 1 then 1 else 0) * (if x 2 = x 3 then 1 else 0) := by
  rw [counterState, tensorState]
  simp only [bellPair, leftPart, rightPart]
  by_cases h1 : x 0 = x 1 <;> by_cases h2 : x 2 = x 3 <;> simp [h1, h2]

lemma counterState_ne_zero_iff (x : BitString 4) :
    counterState x ≠ 0 ↔ x 0 = x 1 ∧ x 2 = x 3 := by
  rw [counterState_apply, mul_ne_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa using h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by simp [h1], by simp [h2]⟩

lemma counterState_ne_zero : counterState ≠ 0 := by
  intro h
  have h0 := congrFun h (fun _ : Fin 4 => false)
  simp [counterState_apply] at h0

/-- **No boundary endpoint is `Z`-pure**: all four one-qubit marginals of the input are
maximally mixed. -/
theorem not_isZPureAt_counterState (v : Fin 4) : ¬ IsZPureAt counterState v := by
  by_cases hmem : v ∈ leftBits 2 2
  · obtain ⟨i, rfl⟩ := exists_castAdd_of_mem_leftBits hmem
    exact not_isZPureAt_tensorState_left
      (fun b => bellPair_exists_bit i b) bellPair_ne_zero
  · obtain ⟨j, rfl⟩ := exists_natAdd_of_not_mem_leftBits hmem
    exact not_isZPureAt_tensorState_right
      (fun b => bellPair_exists_bit j b) bellPair_ne_zero

/-- The input is a product state across the cut `{0, 1} | {2, 3}`. -/
theorem counterState_isRankOneCut :
    IsRankOneCut counterState (leftBits 2 2) :=
  isRankOneCut_tensorState bellPair bellPair bellPair_ne_zero bellPair_ne_zero

/-! ## 5. The crossing layer -/

/-- The crossing layer `M = {(0, 2), (1, 3)}`: a matching with two crossing edges. -/
def counterLayer : Finset (Fin 4 × Fin 4) := insert (0, 2) (insert (1, 3) ∅)

/-- The crossing layer as an iterated pair of `CZ` gates. -/
lemma applyCZLayer_counterLayer_eq (ψ : State 4) :
    applyCZLayer counterLayer ψ = applyCZ 1 3 (applyCZ 0 2 ψ) := by
  rw [counterLayer, applyCZLayer_insert _ _ (by decide),
    applyCZLayer_insert _ _ (by decide), applyCZLayer_empty]

/-- On the support of the counterexample both edges of the layer see equal bits, so
the two `CZ` phases are equal and cancel: the layer is the identity on `ψ`.  (This is
exactly why the output is a product state although C1 fails.) -/
theorem applyCZLayer_counterLayer_counterState :
    applyCZLayer counterLayer counterState = counterState := by
  rw [applyCZLayer_counterLayer_eq]
  funext x
  by_cases hx : counterState x = 0
  · simp only [applyCZ]
    rw [hx]
    simp
  · obtain ⟨h1, h2⟩ := (counterState_ne_zero_iff x).mp hx
    simp only [applyCZ]
    rw [← h1, ← h2]
    by_cases hc : x 0 = true ∧ x 2 = true <;> simp [hc]

/-! ## 6. The counterexample -/

/-- **C1 fails on the counterexample**: the edge `(0, 2)` has no `Z`-pure endpoint. -/
theorem not_c1HoldsAt : ¬ C1HoldsAt counterState counterLayer := by
  intro h
  have h02 : IsZPureAt counterState (0 : Fin 4) ∨ IsZPureAt counterState (2 : Fin 4) :=
    h (0, 2) (by simp [counterLayer])
  rcases h02 with h0 | h2
  · exact not_isZPureAt_counterState 0 h0
  · exact not_isZPureAt_counterState 2 h2

/-- The output of the crossing layer is still a product state across the cut. -/
theorem counterState_applyCZLayer_isRankOne :
    IsRankOneCut (applyCZLayer counterLayer counterState) (leftBits 2 2) := by
  rw [applyCZLayer_counterLayer_counterState]
  exact counterState_isRankOneCut

/-- **P3.2, formalized counterexample.**  There is a product input, a single crossing
`CZ` layer, and a product output, while the C1 predicate fails at the input of the
layer.  Hence C1 is sufficient but not necessary. -/
theorem c1_not_necessary :
    IsRankOneCut counterState (leftBits 2 2) ∧
      ¬ C1HoldsAt counterState counterLayer ∧
      IsRankOneCut (applyCZLayer counterLayer counterState) (leftBits 2 2) :=
  ⟨counterState_isRankOneCut, not_c1HoldsAt, counterState_applyCZLayer_isRankOne⟩

/-! ## 7. Consistency check: `|+⟩ ⊗ |0⟩` does satisfy C1

This records why the two-qubit, single-crossing-edge shape cannot serve as a
counterexample: `|0⟩` is `Z`-pure, so C1 holds for the single edge `(0, 1)`. -/

/-- The state `|+⟩` on one qubit. -/
def unnormalizedPlusState : State 1 := fun _ => 1

/-- The state `|0⟩` on one qubit. -/
def zeroState : State 1 := fun x => if x 0 = true then 0 else 1

lemma unnormalizedPlusState_ne_zero : unnormalizedPlusState ≠ 0 := by
  intro h
  have h0 := congrFun h (fun _ : Fin 1 => false)
  simp [unnormalizedPlusState] at h0

lemma zeroState_ne_zero : zeroState ≠ 0 := by
  intro h
  have h0 := congrFun h (fun _ : Fin 1 => false)
  simp [zeroState] at h0

/-- `|+⟩` is not `Z`-pure: both basis values occur. -/
theorem not_isZPureAt_plus_zero :
    ¬ IsZPureAt (tensorState unnormalizedPlusState zeroState) (0 : Fin 2) := by
  have h := not_isZPureAt_tensorState_left (L := unnormalizedPlusState) (R := zeroState)
    (i := (0 : Fin 1)) (n := 1) (fun b => by
      cases b
      · exact ⟨fun _ => false, by simp, by simp [unnormalizedPlusState]⟩
      · exact ⟨fun _ => true, by simp, by simp [unnormalizedPlusState]⟩) zeroState_ne_zero
  simpa using h

/-- `|0⟩` *is* `Z`-pure at the second qubit, so the C1 predicate holds for the single
crossing edge `(0, 1)` of the two-qubit example. -/
theorem plus_zero_zPure :
    IsZPureAt (tensorState unnormalizedPlusState zeroState) (1 : Fin 2) := by
  refine ⟨false, fun x hx => ?_⟩
  have hx1 : x 1 = true := by
    cases hb : x 1 <;> simp_all
  have hz : zeroState (rightPart x) = 0 := by
    simp [zeroState, rightPart, hx1]
  simp [tensorState, hz]

/-- The two-qubit example `|+⟩ ⊗ |0⟩` with the single crossing edge `(0, 1)` satisfies
C1: it is **not** a counterexample to necessity. -/
theorem plus_zero_c1_holds :
    C1HoldsAt (tensorState unnormalizedPlusState zeroState) {(0, 1)} := by
  intro e he
  simp only [Finset.mem_singleton] at he
  rw [he]
  exact Or.inr plus_zero_zPure
