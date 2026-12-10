/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.BlockEntropy
import QuantumComplexityTheory.Shallow2DBoundary.RowPairDecomposition
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactor
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactorNormalized

set_option autoImplicit false

/-!

# Light-cone independence (`P9.50`, a special case)

Source: PAPER-STRUCTURED §9.26.6 (P20-3). For `|ψ⟩ = U_d ⋯ U_1 |0ⁿ⟩` with layers of
one- and two-qubit gates, if the **backward light cones** of `A` and `C` do not meet,
then `ρ_{AC} = ρ_A ⊗ ρ_C`, hence `p(x_A, x_C) = p(x_A) p(x_C)` and `I_p(A : C) = 0`.

This file proves the three conclusions under a **stronger hypothesis**: no chain of
two-qubit gates joins `A` to `C` at all. Here the light cone of a qubit is its connected
component in the graph of two-qubit gates (`circuitEdges`, `Reachable`, `lightconeAt`),
with no time order. The backward light cone of the source is the time-ordered set
computed by `CausalCone.coneAt`; it is contained in the connected component, so the
hypothesis of this file implies the hypothesis of the source, not conversely. In a
connected circuit (a chain, a grid with a full brickwork) every qubit lies in one
component, the results below say nothing, while the statement of the source does apply,
for instance to two sites of a depth-3 chain at distance five or more.

The statement with the time-ordered hypothesis is not formalised. It needs the
Heisenberg-picture argument: conjugating an operator on `A` through the circuit
backwards grows its support exactly along the backward cone, and operators with
disjoint supports have factorising expectations on a product input.

An earlier version of this header claimed the opposite (that the time-ordered cone is
not enough) and gave a six-qubit "counterexample". That claim was never checked and is
wrong: in that circuit the two regions are independent. See STATUS §9.62.

Contents.

* Separated form: no two-qubit gate crosses the cut `X`, `A ⊆ X`, `R ⊆ Xᶜ`.
* Light-cone form: the same statements with `X` the union of the light cones of
  `A` (`circuitEdges`, `Reachable`, `lightconeAt`).
* Classical: `I_p(A : R | B) = 0` for every `B`, hence `I_p(A : R) = 0`
  (`classicalCMI_eq_zero_of_*`, `classicalCMI_zero_of_lightcone_disjoint`).
* Quantum: `ρ_{A ∪ R} = ρ_A ⊗ ρ_R` after reindexing, the unnormalised form with
  the product of the factor masses as scalar, and the normalisation that makes
  the scalar one (`rho_union_eq_kron_of_*`, `normSq_applyCircuit`,
  `ryMatrix_unitary`, `rzMatrix_unitary`).
* Distribution: `p(x_A, x_R) = p(x_A) p(x_R)` (`marginal_mul_of_*`).

The proofs go through the block product state of the circuit output and the
entropy additivity of `BlockEntropy.lean`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators ComplexConjugate Matrix

noncomputable section

/-! ### 1. Separated regions -/

/-- Membership in the two-block family `{X, Xᶜ}`. -/
lemma mem_twoBlockFamily {n : ℕ} (X : Finset (Fin n)) {A : Finset (Fin n)} :
    A ∈ ({X, complFinset X} : Finset (Finset (Fin n))) ↔ A = X ∨ A = complFinset X := by
  simp

lemma twoBlockFamily_disjoint {n : ℕ} (X : Finset (Fin n)) {A B : Finset (Fin n)}
    (hA : A ∈ ({X, complFinset X} : Finset (Finset (Fin n))))
    (hB : B ∈ ({X, complFinset X} : Finset (Finset (Fin n)))) (hne : A ≠ B) :
    Disjoint A B := by
  rcases (mem_twoBlockFamily X).mp hA with hA' | hA'
  · rcases (mem_twoBlockFamily X).mp hB with hB' | hB'
    · exact absurd (hA'.trans hB'.symm) hne
    · rw [hA', hB']
      exact disjoint_complFinset X
  · rcases (mem_twoBlockFamily X).mp hB with hB' | hB'
    · rw [hA', hB']
      exact (disjoint_complFinset X).symm
    · exact absurd (hA'.trans hB'.symm) hne

/-- Every gate of the circuit lies inside one side of a cut that no two-qubit gate
crosses. -/
lemma exists_block_gateWithin_of_not_crossing {n : ℕ} (X : Finset (Fin n)) (g : Gate n)
    (h : ∀ i ∈ gateSupport g, ∀ j ∈ gateSupport g, (i ∈ X ↔ j ∈ X)) :
    ∃ A ∈ ({X, complFinset X} : Finset (Finset (Fin n))), GateWithin A g := by
  cases g with
  | H i =>
      by_cases hx : i ∈ X
      · exact ⟨X, by simp, gateWithin_H.mpr hx⟩
      · exact ⟨complFinset X, by simp, gateWithin_H.mpr (mem_complFinset.mpr hx)⟩
  | RY i θ =>
      by_cases hx : i ∈ X
      · exact ⟨X, by simp, gateWithin_RY.mpr hx⟩
      · exact ⟨complFinset X, by simp, gateWithin_RY.mpr (mem_complFinset.mpr hx)⟩
  | RZ i φ =>
      by_cases hx : i ∈ X
      · exact ⟨X, by simp, gateWithin_RZ.mpr hx⟩
      · exact ⟨complFinset X, by simp, gateWithin_RZ.mpr (mem_complFinset.mpr hx)⟩
  | CZ i j =>
      by_cases hx : i ∈ X
      · have hj : j ∈ X :=
          (h i (by simp [gateSupport]) j (by simp [gateSupport])).mp hx
        exact ⟨X, by simp, gateWithin_CZ.mpr ⟨hx, hj⟩⟩
      · have hj : j ∉ X := by
          intro hj
          exact hx ((h j (by simp [gateSupport]) i (by simp [gateSupport])).mp hj)
        exact ⟨complFinset X, by simp,
          gateWithin_CZ.mpr ⟨mem_complFinset.mpr hx, mem_complFinset.mpr hj⟩⟩
  | CPhase i j θ =>
      by_cases hx : i ∈ X
      · have hj : j ∈ X :=
          (h i (by simp [gateSupport]) j (by simp [gateSupport])).mp hx
        exact ⟨X, by simp, gateWithin_CPhase.mpr ⟨hx, hj⟩⟩
      · have hj : j ∉ X := by
          intro hj
          exact hx ((h j (by simp [gateSupport]) i (by simp [gateSupport])).mp hj)
        exact ⟨complFinset X, by simp,
          gateWithin_CPhase.mpr ⟨mem_complFinset.mpr hx, mem_complFinset.mpr hj⟩⟩

/-- **The output of a circuit is a block product across a cut that no two-qubit
gate crosses.** -/
lemma applyCircuit_allZero_blockProduct_twoBlock {n : ℕ} (C : List (List (Gate n))) (X : Finset (Fin n))
    (hX : ∀ L ∈ C, ∀ g ∈ L, ∀ i ∈ gateSupport g, ∀ j ∈ gateSupport g, (i ∈ X ↔ j ∈ X)) :
    applyCircuit C (allZeroState n) =
      blockProduct ({X, complFinset X} : Finset (Finset (Fin n)))
        (fun A : ↥({X, complFinset X} : Finset (Finset (Fin n))) =>
          applyCircuitOn (A : Finset (Fin n)) C (allZeroFactor (A : Finset (Fin n)))) := by
  have hcover : ({X, complFinset X} : Finset (Finset (Fin n))).biUnion id = Finset.univ := by
    simp [Finset.biUnion_insert, union_complFinset_eq_univ]
  rw [blockState_allZero hcover]
  refine applyCircuit_blockProduct (fun A hA B hB hne => twoBlockFamily_disjoint X hA hB hne) _ C
    (fun L hL g hg => ?_)
  obtain ⟨A, hA, hw⟩ := exists_block_gateWithin_of_not_crossing X g
    (fun i hi j hj => hX L hL g hg i (by simpa [gateSupport] using hi)
      j (by simpa [gateSupport] using hj))
  exact ⟨⟨A, hA⟩, hw⟩

/-! ### 2. Independence of separated regions -/

/-- **`P9.50` (separated form): if no two-qubit gate of the circuit crosses the cut
`X`, then the regions `A ⊆ X` and `C ⊆ Xᶜ` are independent in the output
distribution: `I_p(A : C | B) = 0` for every `B`.** -/
theorem classicalCMI_eq_zero_of_circuit_separated {n : ℕ} (C : List (List (Gate n))) (X A B R : Finset (Fin n))
    (hA : A ⊆ X) (hR : R ⊆ complFinset X)
    (hX : ∀ L ∈ C, ∀ g ∈ L, ∀ i ∈ gateSupport g, ∀ j ∈ gateSupport g, (i ∈ X ↔ j ∈ X)) :
    classicalCMI (genProb (applyCircuit C (allZeroState n))) A B R = 0 := by
  have hcover : ({X, complFinset X} : Finset (Finset (Fin n))).biUnion id = Finset.univ := by
    simp [Finset.biUnion_insert, union_complFinset_eq_univ]
  rw [applyCircuit_allZero_blockProduct_twoBlock C X hX]
  refine classicalCMI_eq_zero_of_blockProduct
    (fun A hA B hB hne => twoBlockFamily_disjoint X hA hB hne) hcover _ ?_
  intro b hb hne
  rcases (mem_twoBlockFamily X).mp hb with rfl | rfl
  · exact Finset.eq_empty_iff_forall_notMem.mpr
      (fun r hr => mem_complFinset.mp (hR (Finset.mem_inter.mp hr).1) (Finset.mem_inter.mp hr).2)
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha
    exact absurd (hA ha1) (mem_complFinset.mp ha2)

/-! ### 3. The light cone as a connected component -/

/-- The unordered pairs joined by a gate: nothing for a one-qubit gate, both
orientations for `CZ` and `CPhase`. -/
def gateEdges {n : ℕ} : Gate n → Finset (Fin n × Fin n)
  | Gate.CZ i j => {(i, j), (j, i)}
  | Gate.CPhase i j _ => {(i, j), (j, i)}
  | _ => ∅

/-- The interaction set of a circuit: all pairs joined by a two-qubit gate. -/
def circuitEdges {n : ℕ} (C : List (List (Gate n))) : Finset (Fin n × Fin n) :=
  C.foldr (fun L acc => L.foldr (fun g acc' => gateEdges g ∪ acc') acc) ∅

lemma mem_layerEdges {n : ℕ} {L : List (Gate n)} {acc : Finset (Fin n × Fin n)}
    {e : Fin n × Fin n} :
    e ∈ List.foldr (fun (g : Gate n) acc' => gateEdges g ∪ acc') acc L ↔
      (∃ g ∈ L, e ∈ gateEdges g) ∨ e ∈ acc := by
  induction L generalizing acc with
  | nil => simp
  | cons g L ih =>
      rw [List.foldr_cons, Finset.mem_union, ih]
      simp only [List.mem_cons]
      constructor
      · rintro (he | ⟨g', hg', he'⟩ | he)
        · exact Or.inl ⟨g, Or.inl rfl, he⟩
        · exact Or.inl ⟨g', Or.inr hg', he'⟩
        · exact Or.inr he
      · rintro (⟨g', (rfl | hg'), he'⟩ | he)
        · exact Or.inl he'
        · exact Or.inr (Or.inl ⟨g', hg', he'⟩)
        · exact Or.inr (Or.inr he)

lemma mem_circuitEdges {n : ℕ} {C : List (List (Gate n))} {e : Fin n × Fin n} :
    e ∈ circuitEdges C ↔ ∃ L ∈ C, ∃ g ∈ L, e ∈ gateEdges g := by
  induction C with
  | nil => simp [circuitEdges]
  | cons L C ih =>
      rw [circuitEdges, List.foldr_cons, mem_layerEdges, ← circuitEdges, ih]
      constructor
      · intro he
        rcases he with ⟨g, hg, he'⟩ | ⟨L', hL', g, hg, he'⟩
        · exact ⟨L, List.mem_cons_self .., g, hg, he'⟩
        · exact ⟨L', List.mem_cons_of_mem _ hL', g, hg, he'⟩
      · intro he
        obtain ⟨L', hL', g, hg, he'⟩ := he
        rcases List.mem_cons.mp hL' with rfl | hL'
        · exact Or.inl ⟨g, hg, he'⟩
        · exact Or.inr ⟨L', hL', g, hg, he'⟩

/-- The interaction set is symmetric. -/
lemma circuitEdges_symm {n : ℕ} {C : List (List (Gate n))} {u w : Fin n}
    (h : (u, w) ∈ circuitEdges C) : (w, u) ∈ circuitEdges C := by
  rw [mem_circuitEdges] at h ⊢
  obtain ⟨L, hL, g, hg, he⟩ := h
  refine ⟨L, hL, g, hg, ?_⟩
  cases g with
  | H i => simp [gateEdges] at he
  | RY i θ => simp [gateEdges] at he
  | RZ i φ => simp [gateEdges] at he
  | CZ i j => simp [gateEdges] at he ⊢; tauto
  | CPhase i j θ => simp [gateEdges] at he ⊢; tauto

/-- Both qubits of a two-qubit gate are joined in the interaction set (or coincide). -/
lemma circuitEdges_of_gateSupport {n : ℕ} {C : List (List (Gate n))} {L : List (Gate n)}
    (hL : L ∈ C) {g : Gate n} (hg : g ∈ L) {i j : Fin n}
    (hi : i ∈ gateSupport g) (hj : j ∈ gateSupport g) :
    i = j ∨ (i, j) ∈ circuitEdges C := by
  cases g with
  | H k =>
      simp only [gateSupport, Finset.mem_singleton] at hi hj
      exact Or.inl (hi.trans hj.symm)
  | RY k θ =>
      simp only [gateSupport, Finset.mem_singleton] at hi hj
      exact Or.inl (hi.trans hj.symm)
  | RZ k φ =>
      simp only [gateSupport, Finset.mem_singleton] at hi hj
      exact Or.inl (hi.trans hj.symm)
  | CZ k l =>
      simp only [gateSupport, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact Or.inl (hi.trans hj.symm)
      · refine Or.inr (mem_circuitEdges.mpr ⟨L, hL, Gate.CZ k l, hg, ?_⟩)
        simp [gateEdges, hi, hj]
      · refine Or.inr (mem_circuitEdges.mpr ⟨L, hL, Gate.CZ k l, hg, ?_⟩)
        simp [gateEdges, hi, hj]
      · exact Or.inl (hi.trans hj.symm)
  | CPhase k l θ =>
      simp only [gateSupport, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact Or.inl (hi.trans hj.symm)
      · refine Or.inr (mem_circuitEdges.mpr ⟨L, hL, Gate.CPhase k l θ, hg, ?_⟩)
        simp [gateEdges, hi, hj]
      · refine Or.inr (mem_circuitEdges.mpr ⟨L, hL, Gate.CPhase k l θ, hg, ?_⟩)
        simp [gateEdges, hi, hj]
      · exact Or.inl (hi.trans hj.symm)

/-- `Reachable E v u`: `u` is joined to `v` by a chain of pairs of `E`. -/
inductive Reachable {N : Type*} (E : Finset (N × N)) : N → N → Prop
  | refl (v : N) : Reachable E v v
  | step {u w : N} (v : N) : (u, w) ∈ E → Reachable E v u → Reachable E v w

open scoped Classical in
/-- The light cone of a qubit: its connected component in the interaction set. -/
def lightconeAt {N : Type*} [Fintype N] (E : Finset (N × N)) (v : N) : Finset N :=
  Finset.univ.filter (fun u => Reachable E v u)

lemma mem_lightconeAt {N : Type*} [Fintype N] {E : Finset (N × N)} {v u : N} :
    u ∈ lightconeAt E v ↔ Reachable E v u := by
  simp [lightconeAt]

lemma mem_lightconeAt_self {N : Type*} [Fintype N] {E : Finset (N × N)} (v : N) : v ∈ lightconeAt E v :=
  mem_lightconeAt.mpr (Reachable.refl v)

lemma mem_lightconeAt_of_edge {N : Type*} [Fintype N] {E : Finset (N × N)} {v u w : N}
    (h : u ∈ lightconeAt E v) (he : (u, w) ∈ E) : w ∈ lightconeAt E v :=
  mem_lightconeAt.mpr (Reachable.step v he (mem_lightconeAt.mp h))

/-- Chains of pairs concatenate. -/
lemma Reachable.trans' {N : Type*} {E : Finset (N × N)} {a b c : N} (h2 : Reachable E b c) :
    Reachable E a b → Reachable E a c := by
  induction h2 with
  | refl v => exact fun h1 => h1
  | @step u w v he _ ih => exact fun h1 => Reachable.step a he (ih h1)

lemma Reachable.trans {N : Type*} {E : Finset (N × N)} {a b c : N}
    (h1 : Reachable E a b) (h2 : Reachable E b c) : Reachable E a c := h2.trans' h1

/-- For a symmetric interaction set, reachability is symmetric. -/
lemma Reachable.symm {N : Type*} {E : Finset (N × N)} (hsym : ∀ u w : N, (u, w) ∈ E → (w, u) ∈ E)
    {v u : N} (h : Reachable E v u) : Reachable E u v := by
  induction h with
  | refl v => exact Reachable.refl v
  | @step u w v he _ ih =>
      exact (Reachable.step w (hsym u w he) (Reachable.refl w)).trans ih

lemma lightconeAt_symm {N : Type*} [Fintype N] {E : Finset (N × N)} (hsym : ∀ u w : N, (u, w) ∈ E → (w, u) ∈ E)
    {v u : N} (h : u ∈ lightconeAt E v) : v ∈ lightconeAt E u :=
  mem_lightconeAt.mpr ((mem_lightconeAt.mp h).symm hsym)

/-- **Two light cones are equal or disjoint**: a qubit of the cone of `v` has the
same cone as `v`. -/
lemma lightconeAt_eq_of_mem {N : Type*} [Fintype N] {E : Finset (N × N)}
    (hsym : ∀ u w : N, (u, w) ∈ E → (w, u) ∈ E)
    {v u : N} (h : u ∈ lightconeAt E v) : lightconeAt E u = lightconeAt E v := by
  apply Finset.ext
  intro w
  constructor
  · intro hw
    exact mem_lightconeAt.mpr ((mem_lightconeAt.mp h).trans (mem_lightconeAt.mp hw))
  · intro hw
    exact mem_lightconeAt.mpr (((mem_lightconeAt.mp h).symm hsym).trans (mem_lightconeAt.mp hw))

/-- **A region lies inside the union of the light cones of its qubits.** -/
lemma subset_biUnion_lightconeAt {N : Type*} [DecidableEq N] [Fintype N]
    (E : Finset (N × N)) (R : Finset N) :
    R ⊆ R.biUnion (lightconeAt E) :=
  fun r hr => Finset.mem_biUnion.mpr ⟨r, hr, mem_lightconeAt_self r⟩

/-- **If the light cones of `A` and of `R` are disjoint, no qubit of `R` lies in a
light cone of a qubit of `A`.** -/
lemma not_mem_lightcone_of_disjoint {N : Type*} [DecidableEq N] [Fintype N] {E : Finset (N × N)}
    (hsym : ∀ u w : N, (u, w) ∈ E → (w, u) ∈ E) {A R : Finset N}
    (h : Disjoint (A.biUnion (lightconeAt E)) (R.biUnion (lightconeAt E))) {r : N} (hr : r ∈ R)
    {a : N} (ha : a ∈ A) : r ∉ lightconeAt E a := by
  intro hx
  exact Finset.disjoint_left.mp h (Finset.mem_biUnion.mpr ⟨a, ha, mem_lightconeAt_self a⟩)
    (Finset.mem_biUnion.mpr ⟨r, hr, mem_lightconeAt.mpr ((mem_lightconeAt.mp hx).symm hsym)⟩)

/-- Under disjoint light cones, `R` lies outside the union of the light cones of `A`. -/
lemma compl_subset_of_disjoint_lightcone {n : ℕ} (C : List (List (Gate n))) (A R : Finset (Fin n))
    (h : Disjoint (A.biUnion (lightconeAt (circuitEdges C)))
      (R.biUnion (lightconeAt (circuitEdges C)))) :
    R ⊆ complFinset (A.biUnion (lightconeAt (circuitEdges C))) := by
  have hsym : ∀ u w : Fin n, (u, w) ∈ circuitEdges C → (w, u) ∈ circuitEdges C :=
    fun u w he => circuitEdges_symm he
  intro r hr
  refine mem_complFinset.mpr (fun hx => ?_)
  obtain ⟨a, ha, hra⟩ := Finset.mem_biUnion.mp hx
  exact not_mem_lightcone_of_disjoint hsym h hr ha hra

/-- Under disjoint light cones the regions themselves are disjoint. -/
lemma disjoint_of_disjoint_lightcone {n : ℕ} (C : List (List (Gate n))) (A R : Finset (Fin n))
    (h : Disjoint (A.biUnion (lightconeAt (circuitEdges C)))
      (R.biUnion (lightconeAt (circuitEdges C)))) : Disjoint A R :=
  Finset.disjoint_left.mpr (fun a ha hr =>
    Finset.disjoint_left.mp h (Finset.mem_biUnion.mpr ⟨a, ha, mem_lightconeAt_self a⟩)
      (Finset.mem_biUnion.mpr ⟨a, hr, mem_lightconeAt_self a⟩))

/-- **No two-qubit gate crosses the union of the light cones of a region.** -/
lemma circuit_separated_of_lightcone {n : ℕ} (C : List (List (Gate n))) (A : Finset (Fin n)) :
    ∀ L ∈ C, ∀ g ∈ L, ∀ i ∈ gateSupport g, ∀ j ∈ gateSupport g,
      (i ∈ A.biUnion (lightconeAt (circuitEdges C)) ↔
        j ∈ A.biUnion (lightconeAt (circuitEdges C))) := by
  have hsym : ∀ u w : Fin n, (u, w) ∈ circuitEdges C → (w, u) ∈ circuitEdges C :=
    fun u w he => circuitEdges_symm he
  intro L hL g hg i hi j hj
  by_cases hij : i = j
  · simp [hij]
  · obtain he : (i, j) ∈ circuitEdges C :=
      (circuitEdges_of_gateSupport hL hg (by simpa [gateSupport] using hi)
        (by simpa [gateSupport] using hj)).resolve_left hij
    constructor
    · intro hX
      obtain ⟨v, hv, hiv⟩ := Finset.mem_biUnion.mp hX
      exact Finset.mem_biUnion.mpr ⟨v, hv, mem_lightconeAt_of_edge hiv he⟩
    · intro hX
      obtain ⟨v, hv, hjv⟩ := Finset.mem_biUnion.mp hX
      exact Finset.mem_biUnion.mpr ⟨v, hv, mem_lightconeAt_of_edge hjv (hsym i j he)⟩

/-- **`P9.50`, light-cone form: regions with disjoint light cones are independent in
the output distribution.** `I_p(A : R | B) = 0` for every `B`. -/
theorem classicalCMI_eq_zero_of_lightcone_disjoint {n : ℕ} (C : List (List (Gate n)))
    (A B R : Finset (Fin n))
    (h : Disjoint (A.biUnion (lightconeAt (circuitEdges C)))
      (R.biUnion (lightconeAt (circuitEdges C)))) :
    classicalCMI (genProb (applyCircuit C (allZeroState n))) A B R = 0 :=
  classicalCMI_eq_zero_of_circuit_separated C (A.biUnion (lightconeAt (circuitEdges C))) A B R
    (subset_biUnion_lightconeAt _ A) (compl_subset_of_disjoint_lightcone C A R h)
    (circuit_separated_of_lightcone C A)

/-- **`P9.50`: `I_p(A : R) = 0`.** The mutual information of two regions is the
conditional mutual information with an empty conditioning region. -/
theorem classicalCMI_zero_of_lightcone_disjoint {n : ℕ} (C : List (List (Gate n)))
    (A R : Finset (Fin n))
    (h : Disjoint (A.biUnion (lightconeAt (circuitEdges C)))
      (R.biUnion (lightconeAt (circuitEdges C)))) :
    classicalCMI (genProb (applyCircuit C (allZeroState n))) A ∅ R = 0 :=
  classicalCMI_eq_zero_of_lightcone_disjoint C A ∅ R h

/-! ### 4. The reduced density matrices (unnormalised form) -/

/-- A block product over the two sides of a cut is a product state. -/
lemma blockProduct_twoBlock_eq_productState {n : ℕ} {X : Finset (Fin n)} (hne : X ≠ complFinset X)
    (φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ) :
    blockProduct ({X, complFinset X} : Finset (Finset (Fin n)))
        (fun A : ↥({X, complFinset X} : Finset (Finset (Fin n))) => φ (A : Finset (Fin n))) =
      productState X (φ X) (φ (complFinset X)) := by
  classical
  have h1 : productState X (φ X) (φ (complFinset X)) =
      familyProductState ({X, complFinset X} : Finset (Finset (Fin n))) φ := by
    rw [familyProductState_pair hne φ]
    exact productState_eq_twoStripState X _ _
  have h3 : familyProductState ({X, complFinset X} : Finset (Finset (Fin n))) φ =
      blockProduct ({X, complFinset X} : Finset (Finset (Fin n)))
        (fun A : ↥({X, complFinset X} : Finset (Finset (Fin n))) => φ (A : Finset (Fin n))) := by
    rw [← familyProductState_dite_eq_blockProduct]
    funext x
    rw [familyProductState_apply, familyProductState_apply]
    exact Finset.prod_congr rfl (fun A hA => by rw [dite_eq_left hA])
  exact h3.symm.trans h1.symm

/-- On a nonempty register the two sides of a cut are different. -/
lemma ne_complFinset_of_nonempty {n : ℕ} [NeZero n] (X : Finset (Fin n)) : X ≠ complFinset X := by
  intro h
  have hd := disjoint_complFinset X
  rw [← h] at hd
  have hemp : X = ∅ := by
    have h' := Finset.disjoint_iff_inter_eq_empty.mp hd
    rwa [Finset.inter_self] at h'
  have hcompl : complFinset X = ∅ := by rw [← h, hemp]
  have hu : (Finset.univ : Finset (Fin n)) = ∅ := by
    rw [← union_complFinset_eq_univ X, hcompl, hemp, Finset.union_empty]
  have hn : n ≠ 0 := (inferInstance : NeZero n).out
  obtain ⟨q⟩ := (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn))
  exact absurd (Finset.mem_univ q) (by rw [hu]; simp)

/-- The output of a circuit across a cut as a product state. -/
lemma applyCircuit_allZero_productState {n : ℕ} [NeZero n] (C : List (List (Gate n)))
    (X : Finset (Fin n))
    (hX : ∀ L ∈ C, ∀ g ∈ L, ∀ i ∈ gateSupport g, ∀ j ∈ gateSupport g, (i ∈ X ↔ j ∈ X)) :
    applyCircuit C (allZeroState n) =
      productState X (applyCircuitOn X C (allZeroFactor X))
        (applyCircuitOn (complFinset X) C (allZeroFactor (complFinset X))) :=
  (applyCircuit_allZero_blockProduct_twoBlock C X hX).trans
    (blockProduct_twoBlock_eq_productState (ne_complFinset_of_nonempty X)
      (fun A : Finset (Fin n) => applyCircuitOn A C (allZeroFactor A)))

/-- **`P9.50`, quantum half, unnormalised form.** Across a cut that no two-qubit
gate crosses, the reduced states of `A ⊆ X` and of `R ⊆ Xᶜ` factor: their Kronecker
product is the reduced state on `A ∪ R` (reindexed), up to the product of the total
masses of the two factors. -/
theorem kron_rho_eq_smul_rho_union_of_circuit_separated {n : ℕ} [NeZero n]
    (C : List (List (Gate n))) (X A R : Finset (Fin n)) (hA : A ⊆ X) (hR : R ⊆ complFinset X)
    (hdisj : Disjoint A R)
    (hX : ∀ L ∈ C, ∀ g ∈ L, ∀ i ∈ gateSupport g, ∀ j ∈ gateSupport g, (i ∈ X ↔ j ∈ X)) :
    kron (rho (applyCircuit C (allZeroState n)) A) (rho (applyCircuit C (allZeroState n)) R) =
      ((∑ a, Complex.normSq (applyCircuitOn X C (allZeroFactor X) a)) *
        (∑ b, Complex.normSq (applyCircuitOn (complFinset X) C
          (allZeroFactor (complFinset X)) b))) •
        (rho (applyCircuit C (allZeroState n)) (A ∪ R)).submatrix
          (unionRhoRowEquiv hA hR hdisj).symm (unionRhoRowEquiv hA hR hdisj).symm := by
  rw [applyCircuit_allZero_productState C X hX]
  exact kron_rho_eq_smul_rho_union_of_productState _ _ hA hR hdisj

/-! ### 5. Normalisation: circuits preserve the squared norm -/

/-- **The `y`-rotation is unitary.** The entries are real, so the column norms are
`cos² + sin²`. -/
lemma ryMatrix_unitary (θ : ℝ) : Matrix.conjTranspose (ryMatrix θ) * (ryMatrix θ) = 1 := by
  classical
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, ryMatrix, Fin.sum_univ_two,
      Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.cos_conj, ← Complex.sin_conj,
      Complex.conj_ofReal, Complex.conj_ofNat, ← pow_two] <;>
    ring

/-- **The `z`-rotation is unitary.** It is diagonal with entries `e^{∓ iφ/2}` of
modulus one. -/
lemma rzMatrix_unitary (φ : ℝ) : Matrix.conjTranspose (rzMatrix φ) * (rzMatrix φ) = 1 := by
  classical
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, rzMatrix, Complex.ofReal_cos,
      Complex.ofReal_sin, ← Complex.cos_conj, ← Complex.sin_conj, Complex.conj_ofReal,
      Complex.conj_ofNat, map_add, map_sub, map_mul, Complex.conj_I] <;>
    ring_nf
  all_goals rw [Complex.I_sq, mul_neg, sub_neg_eq_add, mul_one]
  all_goals exact Complex.cos_sq_add_sin_sq _

/-- **Every gate preserves the squared norm.** -/
theorem normSq_applyGate {n : ℕ} (g : Gate n) (ψ : State n) :
    normSq (applyGate g ψ) = normSq ψ := by
  cases g with
  | H i => exact normSq_apply1q_hadamard i ψ
  | RY i θ => exact normSq_apply1q_of_unitary _ (ryMatrix_unitary θ) i ψ
  | RZ i φ => exact normSq_apply1q_of_unitary _ (rzMatrix_unitary φ) i ψ
  | CZ i j => exact normSq_applyCZ i j ψ
  | CPhase i j θ => exact normSq_applyCPhase i j θ ψ

/-- **Every layer preserves the squared norm.** -/
theorem normSq_applyLayer {n : ℕ} (L : List (Gate n)) (ψ : State n) :
    normSq (applyLayer L ψ) = normSq ψ := by
  induction L with
  | nil => rfl
  | cons g L ih => exact (normSq_applyGate g _).trans ih

/-- **Every circuit preserves the squared norm.** -/
theorem normSq_applyCircuit {n : ℕ} (C : List (List (Gate n))) (ψ : State n) :
    normSq (applyCircuit C ψ) = normSq ψ := by
  induction C with
  | nil => rfl
  | cons L C ih => exact (normSq_applyLayer L _).trans ih

/-- The all-zero state is normalised. -/
theorem normSq_allZeroState (n : ℕ) : normSq (allZeroState n) = 1 := by
  classical
  unfold normSq allZeroState
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp
  · intro x _ hx
    by_cases hall : ∀ q : Fin n, x q = false
    · exact absurd (funext hall) hx
    · simp [hall]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The product of the total masses of the two factors is one** for the output of
a circuit across a cut that no two-qubit gate crosses. -/
lemma mass_prod_twoBlock_of_circuit_separated {n : ℕ} [NeZero n] (C : List (List (Gate n)))
    (X : Finset (Fin n))
    (hX : ∀ L ∈ C, ∀ g ∈ L, ∀ i ∈ gateSupport g, ∀ j ∈ gateSupport g, (i ∈ X ↔ j ∈ X)) :
    (∑ a, Complex.normSq (applyCircuitOn X C (allZeroFactor X) a)) *
      (∑ b, Complex.normSq (applyCircuitOn (complFinset X) C
        (allZeroFactor (complFinset X)) b)) = 1 := by
  refine Eq.trans (b := (∑ x : BitString n,
    Complex.normSq (productState X (applyCircuitOn X C (allZeroFactor X))
      (applyCircuitOn (complFinset X) C (allZeroFactor (complFinset X))) x))) ?_ ?_
  · exact (sum_normSq_productState X _ _).symm
  · rw [← applyCircuit_allZero_productState C X hX]
    exact (normSq_applyCircuit C _).trans (normSq_allZeroState n)

/-- **`P9.50`, quantum half.** Across a cut that no two-qubit gate crosses, the reduced
state on `A ∪ R` (reindexed) is the Kronecker product of the reduced states on `A` and
on `R`. -/
theorem rho_union_eq_kron_of_circuit_separated {n : ℕ} [NeZero n]
    (C : List (List (Gate n))) (X A R : Finset (Fin n)) (hA : A ⊆ X) (hR : R ⊆ complFinset X)
    (hdisj : Disjoint A R)
    (hX : ∀ L ∈ C, ∀ g ∈ L, ∀ i ∈ gateSupport g, ∀ j ∈ gateSupport g, (i ∈ X ↔ j ∈ X)) :
    kron (rho (applyCircuit C (allZeroState n)) A) (rho (applyCircuit C (allZeroState n)) R) =
      (rho (applyCircuit C (allZeroState n)) (A ∪ R)).submatrix
        (unionRhoRowEquiv hA hR hdisj).symm (unionRhoRowEquiv hA hR hdisj).symm := by
  rw [kron_rho_eq_smul_rho_union_of_circuit_separated C X A R hA hR hdisj hX,
    mass_prod_twoBlock_of_circuit_separated C X hX, one_smul]

/-- **`P9.50`, quantum half, light-cone form.** Regions with disjoint light cones have
`ρ_{A ∪ R} = ρ_A ⊗ ρ_R` after reindexing. `Disjoint A R` follows from the hypothesis
and is spelled out as an argument so that the statement can name it. -/
theorem rho_union_eq_kron_of_lightcone_disjoint {n : ℕ} [NeZero n]
    (C : List (List (Gate n))) (A R : Finset (Fin n))
    (h : Disjoint (A.biUnion (lightconeAt (circuitEdges C)))
      (R.biUnion (lightconeAt (circuitEdges C)))) :
    kron (rho (applyCircuit C (allZeroState n)) A) (rho (applyCircuit C (allZeroState n)) R) =
      (rho (applyCircuit C (allZeroState n)) (A ∪ R)).submatrix
        (unionRhoRowEquiv (subset_biUnion_lightconeAt (circuitEdges C) A)
          (compl_subset_of_disjoint_lightcone C A R h) (disjoint_of_disjoint_lightcone C A R h)).symm
        (unionRhoRowEquiv (subset_biUnion_lightconeAt (circuitEdges C) A)
          (compl_subset_of_disjoint_lightcone C A R h) (disjoint_of_disjoint_lightcone C A R h)).symm :=
  rho_union_eq_kron_of_circuit_separated C (A.biUnion (lightconeAt (circuitEdges C))) A R
    (subset_biUnion_lightconeAt (circuitEdges C) A) (compl_subset_of_disjoint_lightcone C A R h)
    (disjoint_of_disjoint_lightcone C A R h) (circuit_separated_of_lightcone C A)

/-! ### 6. Pointwise independence of the output distribution -/

/-- The diagonal entry of a reduced state is the marginal probability. -/
lemma rho_apply_self_eq_marginal {n : ℕ} (ψ : State n) (S : Finset (Fin n)) (a : ↥S → Bool) :
    rho ψ S a a = ((marginal (genProb ψ) S a : ℝ) : ℂ) := by
  classical
  rw [rho_apply]
  refine Eq.trans (Finset.sum_congr rfl (fun c _ => ?_))
    ((Complex.ofReal_sum Finset.univ
      (fun c : ComplAssign S => Complex.normSq (ψ (glueBits S a c)))).symm.trans rfl)
  rw [mul_comm]
  exact Complex.normSq_eq_conj_mul_self.symm

/-- The row reindexing of the factorisation labels a joint assignment by its two
marginal assignments. -/
lemma unionRhoRowEquiv_symm_eq_combine {n : ℕ} {X A R : Finset (Fin n)} (hA : A ⊆ X)
    (hR : R ⊆ complFinset X) (hdisj : Disjoint A R) (a : ↥A → Bool) (r : ↥R → Bool) :
    (unionRhoRowEquiv hA hR hdisj).symm (a, r) = combine A R a r := by
  classical
  funext q
  by_cases hq : (q : Fin n) ∈ A
  · have hiS : (q : Fin n) ∈ X := hA hq
    simp only [unionRhoRowEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, assignSplit_symm_apply, dite_eq_left hiS, combine, dite_eq_left hq]
    exact congrArg a (Subtype.ext rfl)
  · have hiS : (q : Fin n) ∉ X :=
      mem_complFinset.mp (hR ((Finset.mem_union.mp q.2).resolve_left hq))
    simp only [unionRhoRowEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, assignSplit_symm_apply, dite_eq_right hiS, combine, dite_eq_right hq]
    exact congrArg r (Subtype.ext rfl)

/-- **`P9.50`: the output distribution factorises pointwise.** Across a cut that no
two-qubit gate crosses, `p(x_A, x_R) = p(x_A) · p(x_R)`. -/
theorem marginal_mul_of_circuit_separated {n : ℕ} [NeZero n]
    (C : List (List (Gate n))) (X A R : Finset (Fin n)) (hA : A ⊆ X) (hR : R ⊆ complFinset X)
    (hdisj : Disjoint A R)
    (hX : ∀ L ∈ C, ∀ g ∈ L, ∀ i ∈ gateSupport g, ∀ j ∈ gateSupport g, (i ∈ X ↔ j ∈ X))
    (a : ↥A → Bool) (r : ↥R → Bool) :
    marginal (genProb (applyCircuit C (allZeroState n))) (A ∪ R) (combine A R a r) =
      marginal (genProb (applyCircuit C (allZeroState n))) A a *
        marginal (genProb (applyCircuit C (allZeroState n))) R r := by
  have h := rho_union_eq_kron_of_circuit_separated C X A R hA hR hdisj hX
  have h2 := congrFun (congrFun h (a, r)) (a, r)
  simp only [kron_eq_kronecker, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.submatrix_apply, unionRhoRowEquiv_symm_eq_combine hA hR hdisj] at h2
  rw [rho_apply_self_eq_marginal, rho_apply_self_eq_marginal, rho_apply_self_eq_marginal,
    ← Complex.ofReal_mul] at h2
  exact (Complex.ofReal_injective h2).symm

/-- **`P9.50`, light-cone form: the output distribution factorises pointwise.** -/
theorem marginal_mul_of_lightcone_disjoint {n : ℕ} [NeZero n]
    (C : List (List (Gate n))) (A R : Finset (Fin n))
    (h : Disjoint (A.biUnion (lightconeAt (circuitEdges C)))
      (R.biUnion (lightconeAt (circuitEdges C))))
    (a : ↥A → Bool) (r : ↥R → Bool) :
    marginal (genProb (applyCircuit C (allZeroState n))) (A ∪ R) (combine A R a r) =
      marginal (genProb (applyCircuit C (allZeroState n))) A a *
        marginal (genProb (applyCircuit C (allZeroState n))) R r :=
  marginal_mul_of_circuit_separated C (A.biUnion (lightconeAt (circuitEdges C))) A R
    (subset_biUnion_lightconeAt (circuitEdges C) A) (compl_subset_of_disjoint_lightcone C A R h)
    (disjoint_of_disjoint_lightcone C A R h) (circuit_separated_of_lightcone C A) a r

end

end QuantumComplexityTheory.Shallow2DBoundary
