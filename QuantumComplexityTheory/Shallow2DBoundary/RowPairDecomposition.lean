import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.FamilyProduct
import QuantumComplexityTheory.Shallow2DBoundary.StripFactor
import QuantumComplexityTheory.Shallow2DBoundary.RowPairDecomp

/-!

# shallow-2d formalization: the row-pair decomposition of a strip-local circuit (P11.4)

Source: `PAPER-STRUCTURED-v20.md` §11.19.4, Proposition P11.4 (inventory row
`P11.4`): for depth-3 `H,V,H` with the `V_pair` convention the **whole unitary**
factorizes as a tensor product `U = ⨂_j U_j` over the row pairs `P_j = {2j, 2j+1}`,
hence product inputs have product outputs and product output distributions.

`StripFactor.lean` proves a first step: a circuit all of whose gates lie in a block
of a pairwise disjoint family `P` sends a block product state to *some* block product
state (`exists_blockProduct_applyCircuit`). That statement only asserts the existence
of the new local factors; it does not say how each local factor is computed, and
therefore cannot express "each strip acts independently".

This file upgrades the existential to the **explicit blockwise action**:

* `applyGateOn A g` is the action of `g` on the local state of the block `A`, as an
  operator on `(↥A → Bool) → ℂ`; it is the identity whenever the support of `g` is not
  contained in `A` (`applyGateOn_eq_self_of_not_within`);
* `applyLayerOn A L` and `applyCircuitOn A C` are the layer and circuit operators on
  the local state of `A`;
* `restrictLayer A L` keeps the gates of a layer that lie in `A`, and `restrictCircuit
  A C` does the same layer by layer, dropping the layers that become empty — the
  "only the gates inside the block count" operator;
* `applyGate_blockProduct_eq`: a gate inside `A₀` acts on `blockProduct P φ` by
  updating **only** the factor `φ A₀` with `applyGateOn A₀ g`;
* `applyLayer_blockProduct` / `applyCircuit_blockProduct`: the same for a layer and for
  a whole circuit, giving
  `applyCircuit C (blockProduct P φ)
     = blockProduct P (fun A => applyCircuitOn A C (φ A))`
  whenever every gate of `C` lies in some block of `P`; every local factor therefore
  evolves under the gates of its own block only;
* `applyCircuit_blockProduct_restrict`: the same with `C` replaced on each block by the
  restricted circuit `restrictCircuit A C` — the explicit "each strip acts
  independently" form;
* `applyCircuit_blockProduct_strip`: the strip specialization, with blocks the row pairs
  `stripRows n j` (`stripFamily n`);
* `evenCircuit_blockProduct`: the P11.4 specialization to the `V_even` depth-3 `H,V,H`
  circuit of a `W × H` grid (`RowPairDecomp.evenCircuit`), all of whose gates lie in a
  row-pair strip (`RowPairDecomp.evenCircuit_gateWithin`);
* `localUnitary` / `blockUnitary`: the matrix of the restricted circuit on a block, and
  `applyCircuit_blockProduct_mulVec`: the whole circuit acts on a block product state by
  applying the block matrices to the local factors,
  `applyCircuit C (blockProduct P φ) = blockProduct P (fun A => (blockUnitary P C A).mulVec (φ A))`.

Scope. Everything here is operator algebra on the explicit `State`/`Gate` carriers of
`Basic.lean`; the matrices `localUnitary`/`blockUnitary` are *defined* as the matrices
of the local operators, and no unitarity (invertibility, `U * Uᴴ = 1`) is claimed.
P11.4's distribution-level conclusion `p = ⨂_j p_j` for the `H,V,H` circuit is not
reproved here: it is `RowPairDecomp.evenProb_eq_product`, which needs only the
existence form. See `README.md`, phase 2bw, for the precise scope and the list of
what is not proved.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open Classical

noncomputable section

/-! ### Disjointness and gate supports

One lemma turning "the gate lies in `B`" plus "`A` and `B` are disjoint" into
"the gate does not lie in `A`". It is the only place where the pairwise disjointness
of the block family enters the operator computation. -/

/-- A gate inside `B` cannot also be inside a block disjoint from `B`. -/
lemma not_gateWithin_of_disjoint {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    {g : Gate n} (h : GateWithin B g) : ¬ GateWithin A g := by
  intro hA
  obtain ⟨q, hq⟩ := gateSupport_nonempty g
  exact Finset.disjoint_left.mp hAB (hA hq) (h hq)

/-! ### The local action of a gate on a block

`applyGateOn A g` is the action of `g` on the local state of `A`. A gate whose support
is not contained in `A` is mapped to the identity, so that the operator is total and
layers can be processed without carrying a containment proof. -/

/-- The action of a gate on the local state of the block `A`. If the support of the
gate is not contained in `A` the gate acts as the identity. -/
def applyGateOn {n : ℕ} (A : Finset (Fin n)) (g : Gate n)
    (σ : (↥A → Bool) → ℂ) : (↥A → Bool) → ℂ :=
  match g with
  | Gate.H i => if h : i ∈ A then apply1qOn A hadamard i h σ else σ
  | Gate.RY i θ => if h : i ∈ A then apply1qOn A (ryMatrix θ) i h σ else σ
  | Gate.RZ i φ => if h : i ∈ A then apply1qOn A (rzMatrix φ) i h σ else σ
  | Gate.CZ i j => if h : i ∈ A ∧ j ∈ A then applyCZOn A i j h.1 h.2 σ else σ
  | Gate.CPhase i j θ =>
      if h : i ∈ A ∧ j ∈ A then applyCPhaseOn A i j h.1 h.2 θ σ else σ

/-- A Hadamard on a qubit of the block. -/
lemma applyGateOn_H {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (h : i ∈ A)
    (σ : (↥A → Bool) → ℂ) :
    applyGateOn A (Gate.H i) σ = apply1qOn A hadamard i h σ := by
  simp only [applyGateOn]
  rw [dite_eq_left h]

/-- A `y`-rotation on a qubit of the block. -/
lemma applyGateOn_RY {n : ℕ} {A : Finset (Fin n)} {i : Fin n} {θ : ℝ} (h : i ∈ A)
    (σ : (↥A → Bool) → ℂ) :
    applyGateOn A (Gate.RY i θ) σ = apply1qOn A (ryMatrix θ) i h σ := by
  simp only [applyGateOn]
  rw [dite_eq_left h]

/-- A `z`-rotation on a qubit of the block. -/
lemma applyGateOn_RZ {n : ℕ} {A : Finset (Fin n)} {i : Fin n} {φ : ℝ} (h : i ∈ A)
    (σ : (↥A → Bool) → ℂ) :
    applyGateOn A (Gate.RZ i φ) σ = apply1qOn A (rzMatrix φ) i h σ := by
  simp only [applyGateOn]
  rw [dite_eq_left h]

/-- A controlled-`Z` on a pair of qubits of the block. -/
lemma applyGateOn_CZ {n : ℕ} {A : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ A) (hj : j ∈ A) (σ : (↥A → Bool) → ℂ) :
    applyGateOn A (Gate.CZ i j) σ = applyCZOn A i j hi hj σ := by
  simp only [applyGateOn]
  rw [dite_eq_left (show i ∈ A ∧ j ∈ A from ⟨hi, hj⟩)]

/-- A controlled phase at an arbitrary angle on a pair of qubits of the block. -/
lemma applyGateOn_CPhase {n : ℕ} {A : Finset (Fin n)} {i j : Fin n} {θ : ℝ}
    (hi : i ∈ A) (hj : j ∈ A) (σ : (↥A → Bool) → ℂ) :
    applyGateOn A (Gate.CPhase i j θ) σ = applyCPhaseOn A i j hi hj θ σ := by
  simp only [applyGateOn]
  rw [dite_eq_left (show i ∈ A ∧ j ∈ A from ⟨hi, hj⟩)]

/-- **A gate outside the block acts trivially.** -/
lemma applyGateOn_eq_self_of_not_within {n : ℕ} {A : Finset (Fin n)} {g : Gate n}
    (h : ¬ GateWithin A g) (σ : (↥A → Bool) → ℂ) : applyGateOn A g σ = σ := by
  cases g with
  | H i =>
      have hi : i ∉ A := fun hi => h (gateWithin_H.mpr hi)
      simp only [applyGateOn]
      rw [dite_eq_right hi]
  | RY i θ =>
      have hi : i ∉ A := fun hi => h (gateWithin_RY.mpr hi)
      simp only [applyGateOn]
      rw [dite_eq_right hi]
  | RZ i φ =>
      have hi : i ∉ A := fun hi => h (gateWithin_RZ.mpr hi)
      simp only [applyGateOn]
      rw [dite_eq_right hi]
  | CZ i j =>
      have h' : ¬ (i ∈ A ∧ j ∈ A) := fun hh => h (gateWithin_CZ.mpr hh)
      simp only [applyGateOn]
      rw [dite_eq_right h']
  | CPhase i j θ =>
      have h' : ¬ (i ∈ A ∧ j ∈ A) := fun hh => h (gateWithin_CPhase.mpr hh)
      simp only [applyGateOn]
      rw [dite_eq_right h']

/-! ### The local action of a layer and of a circuit -/

/-- The action of a layer on the local state of the block `A`. -/
def applyLayerOn {n : ℕ} (A : Finset (Fin n)) (L : List (Gate n)) (σ : (↥A → Bool) → ℂ) :
    (↥A → Bool) → ℂ :=
  L.foldr (fun g acc => applyGateOn A g acc) σ

/-- The action of a circuit on the local state of the block `A`. -/
def applyCircuitOn {n : ℕ} (A : Finset (Fin n)) (C : List (List (Gate n)))
    (σ : (↥A → Bool) → ℂ) : (↥A → Bool) → ℂ :=
  C.foldr (fun L acc => applyLayerOn A L acc) σ

/-- The empty layer acts as the identity. -/
@[simp] lemma applyLayerOn_nil {n : ℕ} {A : Finset (Fin n)} (σ : (↥A → Bool) → ℂ) :
    applyLayerOn A [] σ = σ := rfl

/-- A layer acts gate by gate, from the right. -/
lemma applyLayerOn_cons {n : ℕ} {A : Finset (Fin n)} (g : Gate n) (L : List (Gate n))
    (σ : (↥A → Bool) → ℂ) :
    applyLayerOn A (g :: L) σ = applyGateOn A g (applyLayerOn A L σ) := rfl

/-- The empty circuit acts as the identity. -/
@[simp] lemma applyCircuitOn_nil {n : ℕ} {A : Finset (Fin n)} (σ : (↥A → Bool) → ℂ) :
    applyCircuitOn A [] σ = σ := rfl

/-- A circuit acts layer by layer, from the right. -/
lemma applyCircuitOn_cons {n : ℕ} {A : Finset (Fin n)} (L : List (Gate n))
    (C : List (List (Gate n))) (σ : (↥A → Bool) → ℂ) :
    applyCircuitOn A (L :: C) σ = applyLayerOn A L (applyCircuitOn A C σ) := rfl

/-- **The restricted layer**: the gates of `L` that lie inside the block `A`. -/
def restrictLayer {n : ℕ} (A : Finset (Fin n)) (L : List (Gate n)) : List (Gate n) :=
  L.filter (fun g => decide (GateWithin A g))

/-- Membership in a restricted layer. -/
lemma mem_restrictLayer {n : ℕ} {A : Finset (Fin n)} {L : List (Gate n)} {g : Gate n} :
    g ∈ restrictLayer A L ↔ g ∈ L ∧ GateWithin A g := by
  simp [restrictLayer, decide_eq_true_eq]

/-- A restricted layer starting with a gate inside the block keeps that gate. -/
lemma restrictLayer_cons_pos {n : ℕ} {A : Finset (Fin n)} {a : Gate n} {L : List (Gate n)}
    (h : GateWithin A a) : restrictLayer A (a :: L) = a :: restrictLayer A L := by
  simp [restrictLayer, h]

/-- A restricted layer starting with a gate outside the block drops that gate. -/
lemma restrictLayer_cons_neg {n : ℕ} {A : Finset (Fin n)} {a : Gate n} {L : List (Gate n)}
    (h : ¬ GateWithin A a) : restrictLayer A (a :: L) = restrictLayer A L := by
  simp [restrictLayer, h]

/-- A restricted layer is empty exactly when no gate of the layer lies in the block. -/
lemma restrictLayer_eq_nil_iff {n : ℕ} {A : Finset (Fin n)} {L : List (Gate n)} :
    restrictLayer A L = [] ↔ ∀ g ∈ L, ¬ GateWithin A g := by
  rw [restrictLayer, List.filter_eq_nil_iff]
  simp

/-- **The restricted circuit**: on the block `A`, only the gates lying inside `A` are
kept, and the layers that become empty are dropped. -/
def restrictCircuit {n : ℕ} (A : Finset (Fin n)) :
    List (List (Gate n)) → List (List (Gate n))
  | [] => []
  | L :: C =>
      if restrictLayer A L = [] then restrictCircuit A C
      else restrictLayer A L :: restrictCircuit A C

/-- **Restricting a layer does not change its action on the block.** -/
lemma applyLayerOn_restrictLayer_apply {n : ℕ} (A : Finset (Fin n)) (L : List (Gate n))
    (σ : (↥A → Bool) → ℂ) :
    applyLayerOn A (restrictLayer A L) σ = applyLayerOn A L σ := by
  induction L with
  | nil => rfl
  | cons g L ih =>
      by_cases hg : GateWithin A g
      · rw [restrictLayer_cons_pos hg, applyLayerOn_cons, applyLayerOn_cons, ih]
      · rw [restrictLayer_cons_neg hg, ih, applyLayerOn_cons,
            applyGateOn_eq_self_of_not_within hg]

/-- **Restricting a layer does not change its action on the block** (function form). -/
lemma applyLayerOn_restrictLayer {n : ℕ} (A : Finset (Fin n)) (L : List (Gate n)) :
    applyLayerOn A (restrictLayer A L) = applyLayerOn A L :=
  funext (applyLayerOn_restrictLayer_apply A L)

/-- **Restricting a circuit to a block does not change its action on that block.** -/
lemma applyCircuitOn_restrictCircuit_apply {n : ℕ} (A : Finset (Fin n))
    (C : List (List (Gate n))) (σ : (↥A → Bool) → ℂ) :
    applyCircuitOn A (restrictCircuit A C) σ = applyCircuitOn A C σ := by
  induction C with
  | nil => rfl
  | cons L C ih =>
      by_cases hL : restrictLayer A L = []
      · have hmap : restrictCircuit A (L :: C) = restrictCircuit A C := by
          simp [restrictCircuit, hL]
        have htriv : applyLayerOn A L = id := by
          rw [← applyLayerOn_restrictLayer A L, hL]
          rfl
        rw [hmap, ih, applyCircuitOn_cons, htriv]
        rfl
      · have hmap : restrictCircuit A (L :: C) =
            restrictLayer A L :: restrictCircuit A C := by
          simp [restrictCircuit, hL]
        rw [hmap, applyCircuitOn_cons, ih, applyLayerOn_restrictLayer, applyCircuitOn_cons]

/-- **Restricting a circuit to a block does not change its action on that block**
(function form). -/
lemma applyCircuitOn_restrictCircuit {n : ℕ} (A : Finset (Fin n))
    (C : List (List (Gate n))) :
    applyCircuitOn A (restrictCircuit A C) = applyCircuitOn A C :=
  funext (applyCircuitOn_restrictCircuit_apply A C)

/-! ### The gate, layer and circuit action on a block product state -/

/-- **A gate inside a block updates exactly one local factor.** This is the
constructive form of `StripFactor.applyGate_blockProduct`: the new local factor is
`applyGateOn A₀ g` applied to `φ A₀`, not just some unspecified function. -/
lemma applyGate_blockProduct_eq {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (g : Gate n) {A₀ : ↥P} (h : GateWithin (A₀ : Finset (Fin n)) g) :
    applyGate g (blockProduct P φ) =
      blockProduct P (Function.update φ A₀
        (applyGateOn (A₀ : Finset (Fin n)) g (φ A₀))) := by
  cases g with
  | H i =>
      rw [applyGateOn_H (gateWithin_H.mp h)]
      exact apply1q_blockProduct hdisj φ (gateWithin_H.mp h) hadamard
  | RY i θ =>
      rw [applyGateOn_RY (gateWithin_RY.mp h)]
      exact apply1q_blockProduct hdisj φ (gateWithin_RY.mp h) (ryMatrix θ)
  | RZ i φ₀ =>
      rw [applyGateOn_RZ (gateWithin_RZ.mp h)]
      exact apply1q_blockProduct hdisj φ (gateWithin_RZ.mp h) (rzMatrix φ₀)
  | CZ i j =>
      obtain ⟨hi, hj⟩ := gateWithin_CZ.mp h
      rw [applyGateOn_CZ hi hj]
      exact applyCZ_blockProduct hdisj φ hi hj
  | CPhase i j θ =>
      obtain ⟨hi, hj⟩ := gateWithin_CPhase.mp h
      rw [applyGateOn_CPhase hi hj]
      exact applyCPhase_blockProduct hdisj φ hi hj θ

/-- **A layer whose gates each lie in a block of `P` acts blockwise.** -/
theorem applyLayer_blockProduct {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ) :
    ∀ (L : List (Gate n)),
      (∀ g ∈ L, ∃ A : ↥P, GateWithin (A : Finset (Fin n)) g) →
      applyLayer L (blockProduct P φ) =
        blockProduct P (fun A : ↥P => applyLayerOn (A : Finset (Fin n)) L (φ A)) := by
  intro L
  induction L with
  | nil =>
      intro _
      exact rfl
  | cons g L ih =>
      intro hL
      obtain ⟨A₀, hA₀⟩ := hL g (List.mem_cons_self ..)
      have hL' : ∀ g' ∈ L, ∃ A : ↥P, GateWithin (A : Finset (Fin n)) g' :=
        fun g' hg' => hL g' (List.mem_cons_of_mem g hg')
      rw [applyLayer_cons, ih hL', applyGate_blockProduct_eq hdisj _ g hA₀]
      congr 1
      funext A
      by_cases hA : A = A₀
      · subst hA
        rw [Function.update_self, applyLayerOn_cons]
      · have hnot : ¬ GateWithin (A : Finset (Fin n)) g :=
          not_gateWithin_of_disjoint
            (hdisj (A : Finset (Fin n)) A.2 (A₀ : Finset (Fin n)) A₀.2
              (fun h => hA (Subtype.ext h))) hA₀
        rw [Function.update_of_ne hA, applyLayerOn_cons, applyGateOn_eq_self_of_not_within hnot]

/-- **A circuit whose gates each lie in a block of `P` acts blockwise.** Each local
factor of the block product state evolves under the gates lying in its own block. -/
theorem applyCircuit_blockProduct {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ) :
    ∀ (C : List (List (Gate n))),
      (∀ L ∈ C, ∀ g ∈ L, ∃ A : ↥P, GateWithin (A : Finset (Fin n)) g) →
      applyCircuit C (blockProduct P φ) =
        blockProduct P (fun A : ↥P => applyCircuitOn (A : Finset (Fin n)) C (φ A)) := by
  intro C
  induction C with
  | nil =>
      intro _
      exact rfl
  | cons L C ih =>
      intro hC
      have hC' : ∀ L' ∈ C, ∀ g ∈ L', ∃ A : ↥P, GateWithin (A : Finset (Fin n)) g :=
        fun L' hL' => hC L' (List.mem_cons_of_mem L hL')
      have hL : ∀ g ∈ L, ∃ A : ↥P, GateWithin (A : Finset (Fin n)) g :=
        fun g hg => hC L (List.mem_cons_self ..) g hg
      show applyLayer L (applyCircuit C (blockProduct P φ)) =
        blockProduct P (fun A : ↥P => applyLayerOn (A : Finset (Fin n)) L
          (applyCircuitOn (A : Finset (Fin n)) C (φ A)))
      rw [ih hC', applyLayer_blockProduct hdisj _ L hL]

/-- **Each block acts independently.** The `A`-th local factor of the block product
state evolves under the circuit `restrictCircuit A C`, which keeps only the gates
lying in `A` and drops the layers that become empty. -/
theorem applyCircuit_blockProduct_restrict {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (C : List (List (Gate n)))
    (hC : ∀ L ∈ C, ∀ g ∈ L, ∃ A : ↥P, GateWithin (A : Finset (Fin n)) g) :
    applyCircuit C (blockProduct P φ) =
      blockProduct P (fun A : ↥P =>
        applyCircuitOn (A : Finset (Fin n)) (restrictCircuit (A : Finset (Fin n)) C) (φ A)) := by
  rw [applyCircuit_blockProduct hdisj φ C hC]
  congr 1
  funext A
  rw [applyCircuitOn_restrictCircuit]

/-! ### The strip specialization

The blocks are the row pairs `stripRows n j` of `stripFamily n`. The hypothesis
`∃ j, WithinStrip j g` is turned into membership in the family exactly as in
`StripFactor.exists_stripProductState_of_circuit`. -/

/-- A gate lying in some strip lies in a member of the strip family. -/
lemma exists_stripFamily_of_withinStrip {n : ℕ} {g : Gate n}
    (h : ∃ j : ℕ, WithinStrip j g) : ∃ A : ↥(stripFamily n), GateWithin (A : Finset (Fin n)) g := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨q, hq⟩ := gateSupport_nonempty g
  have hqj : q.val / 2 = j := mem_stripRows.mp (hj hq)
  exact ⟨⟨stripRows n j, mem_stripFamily.mpr ⟨j, mem_stripIndexSet.mpr ⟨q, hqj⟩, rfl⟩⟩, hj⟩

/-- **P11.4, strip form: the blockwise action.** A circuit whose gates all lie in
row-pair strips acts on a strip product state by evolving each strip with the gates
that lie in it. -/
theorem applyCircuit_blockProduct_strip {n : ℕ}
    (φ : (A : ↥(stripFamily n)) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (C : List (List (Gate n)))
    (hC : ∀ L ∈ C, ∀ g ∈ L, ∃ j : ℕ, WithinStrip j g) :
    applyCircuit C (blockProduct (stripFamily n) φ) =
      blockProduct (stripFamily n) (fun A : ↥(stripFamily n) =>
        applyCircuitOn (A : Finset (Fin n)) (restrictCircuit (A : Finset (Fin n)) C) (φ A)) :=
  applyCircuit_blockProduct_restrict stripFamily_pairwiseDisjoint φ C
    (fun L hL g hg => exists_stripFamily_of_withinStrip (hC L hL g hg))

/-- **P11.4 for the `V_even` depth-3 `H,V,H` circuit.** All gates of
`RowPairDecomp.evenCircuit` lie in a row-pair strip of the `W × H` grid
(`RowPairDecomp.evenCircuit_gateWithin`), so each row-pair strip evolves under its own
restricted circuit. -/
theorem evenCircuit_blockProduct (W H : ℕ) (L₁ L₂ L₃ L₄ : List (Gate (W * H)))
    (h₁ : IsOneQubitLayer L₁) (h₂ : IsOneQubitLayer L₂)
    (h₃ : IsOneQubitLayer L₃) (h₄ : IsOneQubitLayer L₄)
    (φ : (A : ↥(gridStripFamily W H)) → (↥(A : Finset (Fin (W * H))) → Bool) → ℂ) :
    applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄) (blockProduct (gridStripFamily W H) φ) =
      blockProduct (gridStripFamily W H) (fun A : ↥(gridStripFamily W H) =>
        applyCircuitOn (A : Finset (Fin (W * H)))
          (restrictCircuit (A : Finset (Fin (W * H)))
            (evenCircuit W H L₁ L₂ L₃ L₄)) (φ A)) :=
  applyCircuit_blockProduct_restrict gridStripFamily_pairwiseDisjoint φ
    (evenCircuit W H L₁ L₂ L₃ L₄)
    (evenCircuit_gateWithin W H L₁ L₂ L₃ L₄ h₁ h₂ h₃ h₄)

/-- The restricted circuit of the strip `j`, i.e. of the row pair `stripRows n j`.
This is the `j`-indexed form of `restrictCircuit` used in the statement of P11.4; the
block product below is indexed by the family `stripFamily n`, in which each row pair
appears once. -/
def restrictCircuitStrip (n j : ℕ) (C : List (List (Gate n))) : List (List (Gate n)) :=
  restrictCircuit (stripRows n j) C

/-- The entries of the strip form of the restricted circuit. -/
lemma restrictCircuitStrip_eq (n j : ℕ) (C : List (List (Gate n))) :
    restrictCircuitStrip n j C = restrictCircuit (stripRows n j) C := rfl

/-- **P11.4 for the abstract depth-3 `H,V,H` brickwork circuit.** The Hadamard layers
contain only single-qubit gates, hence lie in strips; the `CZ` layer lies in strips by
assumption on the edge list. Therefore each strip evolves under its own restricted
circuit. -/
theorem brickworkHVH_blockProduct {n : ℕ} (pairs : List (Fin n × Fin n))
    (hpair : ∀ p ∈ pairs, ∃ j : ℕ, p.1 ∈ stripRows n j ∧ p.2 ∈ stripRows n j)
    (φ : (A : ↥(stripFamily n)) → (↥(A : Finset (Fin n)) → Bool) → ℂ) :
    applyCircuit (brickworkHVH pairs) (blockProduct (stripFamily n) φ) =
      blockProduct (stripFamily n) (fun A : ↥(stripFamily n) =>
        applyCircuitOn (A : Finset (Fin n))
          (restrictCircuit (A : Finset (Fin n)) (brickworkHVH pairs)) (φ A)) := by
  refine applyCircuit_blockProduct_strip φ (brickworkHVH pairs) ?_
  intro L hL g hg
  simp only [brickworkHVH] at hL
  obtain h1 | hL := List.mem_cons.mp hL
  · rw [h1] at hg
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    exact ⟨i.val / 2, gateWithin_H.mpr (mem_stripRows.mpr rfl)⟩
  obtain h2 | hL := List.mem_cons.mp hL
  · rw [h2] at hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, h1, h2⟩ := hpair p hp
    exact ⟨j, gateWithin_CZ.mpr ⟨h1, h2⟩⟩
  obtain h3 | hL := List.mem_cons.mp hL
  · rw [h3] at hg
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    exact ⟨i.val / 2, gateWithin_H.mpr (mem_stripRows.mpr rfl)⟩
  · exact (List.not_mem_nil hL).elim

/-! ### Linearity of the local operators

The local operators are linear in the state; this is what turns the blockwise action
into the action of a matrix on each local factor. -/

/-- Pointwise addition of local states. -/
lemma apply1qOn_add {n : ℕ} (A : Finset (Fin n)) (U : Matrix2) (i : Fin n) (hi : i ∈ A)
    (σ τ : (↥A → Bool) → ℂ) :
    apply1qOn A U i hi (σ + τ) = apply1qOn A U i hi σ + apply1qOn A U i hi τ := by
  funext a
  simp only [apply1qOn, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Homogeneity of the local single-qubit action. -/
lemma apply1qOn_smul {n : ℕ} (A : Finset (Fin n)) (U : Matrix2) (i : Fin n) (hi : i ∈ A)
    (c : ℂ) (σ : (↥A → Bool) → ℂ) :
    apply1qOn A U i hi (c • σ) = c • apply1qOn A U i hi σ := by
  funext a
  simp only [apply1qOn, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

/-- Additivity of the local `CZ` action. -/
lemma applyCZOn_add {n : ℕ} (A : Finset (Fin n)) (i j : Fin n) (hi : i ∈ A) (hj : j ∈ A)
    (σ τ : (↥A → Bool) → ℂ) :
    applyCZOn A i j hi hj (σ + τ) = applyCZOn A i j hi hj σ + applyCZOn A i j hi hj τ := by
  funext a
  simp only [applyCZOn, Pi.add_apply]
  by_cases h : a ⟨i, hi⟩ = true ∧ a ⟨j, hj⟩ = true
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]

/-- Homogeneity of the local `CZ` action. -/
lemma applyCZOn_smul {n : ℕ} (A : Finset (Fin n)) (i j : Fin n) (hi : i ∈ A) (hj : j ∈ A)
    (c : ℂ) (σ : (↥A → Bool) → ℂ) :
    applyCZOn A i j hi hj (c • σ) = c • applyCZOn A i j hi hj σ := by
  funext a
  simp only [applyCZOn, Pi.smul_apply]
  by_cases h : a ⟨i, hi⟩ = true ∧ a ⟨j, hj⟩ = true
  · rw [ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h]

/-- Additivity of the local controlled-phase action, at any angle. -/
lemma applyCPhaseOn_add {n : ℕ} (A : Finset (Fin n)) (i j : Fin n) (hi : i ∈ A)
    (hj : j ∈ A) (θ : ℝ) (σ τ : (↥A → Bool) → ℂ) :
    applyCPhaseOn A i j hi hj θ (σ + τ) =
      applyCPhaseOn A i j hi hj θ σ + applyCPhaseOn A i j hi hj θ τ := by
  funext a
  simp only [applyCPhaseOn, Pi.add_apply]
  by_cases h : a ⟨i, hi⟩ = true ∧ a ⟨j, hj⟩ = true
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]

/-- Homogeneity of the local controlled-phase action, at any angle. -/
lemma applyCPhaseOn_smul {n : ℕ} (A : Finset (Fin n)) (i j : Fin n) (hi : i ∈ A)
    (hj : j ∈ A) (θ : ℝ) (c : ℂ) (σ : (↥A → Bool) → ℂ) :
    applyCPhaseOn A i j hi hj θ (c • σ) = c • applyCPhaseOn A i j hi hj θ σ := by
  funext a
  simp only [applyCPhaseOn, Pi.smul_apply]
  by_cases h : a ⟨i, hi⟩ = true ∧ a ⟨j, hj⟩ = true
  · rw [ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h]

/-- Additivity of the local gate action. -/
lemma applyGateOn_add {n : ℕ} (A : Finset (Fin n)) (g : Gate n)
    (σ τ : (↥A → Bool) → ℂ) :
    applyGateOn A g (σ + τ) = applyGateOn A g σ + applyGateOn A g τ := by
  cases g with
  | H i =>
      by_cases h : i ∈ A
      · rw [applyGateOn_H h, applyGateOn_H h, applyGateOn_H h, apply1qOn_add]
      · have hw : ¬ GateWithin A (Gate.H i) := fun hh => h (gateWithin_H.mp hh)
        rw [applyGateOn_eq_self_of_not_within hw, applyGateOn_eq_self_of_not_within hw,
          applyGateOn_eq_self_of_not_within hw]
  | RY i θ =>
      by_cases h : i ∈ A
      · rw [applyGateOn_RY h, applyGateOn_RY h, applyGateOn_RY h, apply1qOn_add]
      · have hw : ¬ GateWithin A (Gate.RY i θ) := fun hh => h (gateWithin_RY.mp hh)
        rw [applyGateOn_eq_self_of_not_within hw, applyGateOn_eq_self_of_not_within hw,
          applyGateOn_eq_self_of_not_within hw]
  | RZ i φ =>
      by_cases h : i ∈ A
      · rw [applyGateOn_RZ h, applyGateOn_RZ h, applyGateOn_RZ h, apply1qOn_add]
      · have hw : ¬ GateWithin A (Gate.RZ i φ) := fun hh => h (gateWithin_RZ.mp hh)
        rw [applyGateOn_eq_self_of_not_within hw, applyGateOn_eq_self_of_not_within hw,
          applyGateOn_eq_self_of_not_within hw]
  | CZ i j =>
      by_cases h : i ∈ A ∧ j ∈ A
      · rw [applyGateOn_CZ h.1 h.2, applyGateOn_CZ h.1 h.2, applyGateOn_CZ h.1 h.2,
          applyCZOn_add]
      · have hw : ¬ GateWithin A (Gate.CZ i j) := fun hh => h (gateWithin_CZ.mp hh)
        rw [applyGateOn_eq_self_of_not_within hw, applyGateOn_eq_self_of_not_within hw,
          applyGateOn_eq_self_of_not_within hw]
  | CPhase i j θ =>
      by_cases h : i ∈ A ∧ j ∈ A
      · rw [applyGateOn_CPhase h.1 h.2, applyGateOn_CPhase h.1 h.2,
          applyGateOn_CPhase h.1 h.2, applyCPhaseOn_add]
      · have hw : ¬ GateWithin A (Gate.CPhase i j θ) := fun hh => h (gateWithin_CPhase.mp hh)
        rw [applyGateOn_eq_self_of_not_within hw, applyGateOn_eq_self_of_not_within hw,
          applyGateOn_eq_self_of_not_within hw]

/-- Homogeneity of the local gate action. -/
lemma applyGateOn_smul {n : ℕ} (A : Finset (Fin n)) (g : Gate n) (c : ℂ)
    (σ : (↥A → Bool) → ℂ) :
    applyGateOn A g (c • σ) = c • applyGateOn A g σ := by
  cases g with
  | H i =>
      by_cases h : i ∈ A
      · rw [applyGateOn_H h, applyGateOn_H h, apply1qOn_smul]
      · have hw : ¬ GateWithin A (Gate.H i) := fun hh => h (gateWithin_H.mp hh)
        rw [applyGateOn_eq_self_of_not_within hw, applyGateOn_eq_self_of_not_within hw]
  | RY i θ =>
      by_cases h : i ∈ A
      · rw [applyGateOn_RY h, applyGateOn_RY h, apply1qOn_smul]
      · have hw : ¬ GateWithin A (Gate.RY i θ) := fun hh => h (gateWithin_RY.mp hh)
        rw [applyGateOn_eq_self_of_not_within hw, applyGateOn_eq_self_of_not_within hw]
  | RZ i φ =>
      by_cases h : i ∈ A
      · rw [applyGateOn_RZ h, applyGateOn_RZ h, apply1qOn_smul]
      · have hw : ¬ GateWithin A (Gate.RZ i φ) := fun hh => h (gateWithin_RZ.mp hh)
        rw [applyGateOn_eq_self_of_not_within hw, applyGateOn_eq_self_of_not_within hw]
  | CZ i j =>
      by_cases h : i ∈ A ∧ j ∈ A
      · rw [applyGateOn_CZ h.1 h.2, applyGateOn_CZ h.1 h.2, applyCZOn_smul]
      · have hw : ¬ GateWithin A (Gate.CZ i j) := fun hh => h (gateWithin_CZ.mp hh)
        rw [applyGateOn_eq_self_of_not_within hw, applyGateOn_eq_self_of_not_within hw]
  | CPhase i j θ =>
      by_cases h : i ∈ A ∧ j ∈ A
      · rw [applyGateOn_CPhase h.1 h.2, applyGateOn_CPhase h.1 h.2, applyCPhaseOn_smul]
      · have hw : ¬ GateWithin A (Gate.CPhase i j θ) := fun hh => h (gateWithin_CPhase.mp hh)
        rw [applyGateOn_eq_self_of_not_within hw, applyGateOn_eq_self_of_not_within hw]

/-- Additivity of the local layer action. -/
lemma applyLayerOn_add {n : ℕ} (A : Finset (Fin n)) (L : List (Gate n))
    (σ τ : (↥A → Bool) → ℂ) :
    applyLayerOn A L (σ + τ) = applyLayerOn A L σ + applyLayerOn A L τ := by
  induction L with
  | nil => rfl
  | cons g L ih =>
      show applyGateOn A g (applyLayerOn A L (σ + τ)) =
        applyGateOn A g (applyLayerOn A L σ) + applyGateOn A g (applyLayerOn A L τ)
      rw [ih, applyGateOn_add]

/-- Homogeneity of the local layer action. -/
lemma applyLayerOn_smul {n : ℕ} (A : Finset (Fin n)) (L : List (Gate n)) (c : ℂ)
    (σ : (↥A → Bool) → ℂ) :
    applyLayerOn A L (c • σ) = c • applyLayerOn A L σ := by
  induction L with
  | nil => rfl
  | cons g L ih =>
      show applyGateOn A g (applyLayerOn A L (c • σ)) =
        c • applyGateOn A g (applyLayerOn A L σ)
      rw [ih, applyGateOn_smul]

/-- Additivity of the local circuit action. -/
lemma applyCircuitOn_add {n : ℕ} (A : Finset (Fin n)) (C : List (List (Gate n)))
    (σ τ : (↥A → Bool) → ℂ) :
    applyCircuitOn A C (σ + τ) = applyCircuitOn A C σ + applyCircuitOn A C τ := by
  induction C with
  | nil => rfl
  | cons L C ih =>
      show applyLayerOn A L (applyCircuitOn A C (σ + τ)) =
        applyLayerOn A L (applyCircuitOn A C σ) + applyLayerOn A L (applyCircuitOn A C τ)
      rw [ih, applyLayerOn_add]

/-- Homogeneity of the local circuit action. -/
lemma applyCircuitOn_smul {n : ℕ} (A : Finset (Fin n)) (C : List (List (Gate n))) (c : ℂ)
    (σ : (↥A → Bool) → ℂ) :
    applyCircuitOn A C (c • σ) = c • applyCircuitOn A C σ := by
  induction C with
  | nil => rfl
  | cons L C ih =>
      show applyLayerOn A L (applyCircuitOn A C (c • σ)) =
        c • applyLayerOn A L (applyCircuitOn A C σ)
      rw [ih, applyLayerOn_smul]

/-- The local operators send the zero state to the zero state. -/
lemma applyCircuitOn_zero {n : ℕ} (A : Finset (Fin n)) (C : List (List (Gate n))) :
    applyCircuitOn A C (0 : (↥A → Bool) → ℂ) = 0 := by
  have h := applyCircuitOn_smul A C (0 : ℂ) (0 : (↥A → Bool) → ℂ)
  simpa using h

/-- The local circuit action distributes over finite sums. -/
lemma applyCircuitOn_sum {n : ℕ} (A : Finset (Fin n)) (C : List (List (Gate n)))
    {ι : Type*} (t : Finset ι) (f : ι → (↥A → Bool) → ℂ) :
    applyCircuitOn A C (∑ i ∈ t, f i) = ∑ i ∈ t, applyCircuitOn A C (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp [applyCircuitOn_zero]
  | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat, applyCircuitOn_add, ih]

/-- **The local circuit action is the matrix action**: the amplitude at `a` of the
evolved local state is the sum, over the input strings `b`, of the matrix coefficient
`⟨a| U_C |b⟩` times the input amplitude at `b`. -/
lemma applyCircuitOn_apply_eq_sum {n : ℕ} (A : Finset (Fin n))
    (C : List (List (Gate n))) (σ : (↥A → Bool) → ℂ) (a : ↥A → Bool) :
    applyCircuitOn A C σ a =
      ∑ b : ↥A → Bool, applyCircuitOn A C (Pi.single b (1 : ℂ)) a * σ b := by
  conv_lhs => rw [show σ = ∑ b : ↥A → Bool, Pi.single b (σ b) from
    (Finset.univ_sum_single σ).symm]
  rw [applyCircuitOn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hsingle : (Pi.single b (σ b) : (↥A → Bool) → ℂ) = σ b • Pi.single b (1 : ℂ) := by
    funext x
    by_cases hx : x = b
    · subst hx
      simp
    · simp [Pi.single, hx]
  rw [hsingle, applyCircuitOn_smul]
  simp [Pi.smul_apply, smul_eq_mul, mul_comm]

/-! ### The block matrix of the restricted circuit -/

/-- **The matrix of the restricted circuit on the block `A`.** Its `(a, b)` entry is
the amplitude at `a` of the state obtained by applying the gates of `C` that lie in `A`
to the basis state at `b`. -/
def localUnitary {n : ℕ} (A : Finset (Fin n)) (C : List (List (Gate n))) :
    Matrix (↥A → Bool) (↥A → Bool) ℂ :=
  fun a b => applyCircuitOn A (restrictCircuit A C) (Pi.single b (1 : ℂ)) a

/-- **The block matrix attached to a member of the block family.** -/
def blockUnitary {n : ℕ} (P : Finset (Finset (Fin n))) (C : List (List (Gate n)))
    (A : ↥P) : Matrix (↥(A : Finset (Fin n)) → Bool) (↥(A : Finset (Fin n)) → Bool) ℂ :=
  localUnitary (A : Finset (Fin n)) C

/-- The entries of `blockUnitary`. -/
lemma blockUnitary_apply {n : ℕ} (P : Finset (Finset (Fin n))) (C : List (List (Gate n)))
    (A : ↥P) (a b : ↥(A : Finset (Fin n)) → Bool) :
    blockUnitary P C A a b =
      applyCircuitOn (A : Finset (Fin n)) (restrictCircuit (A : Finset (Fin n)) C)
        (Pi.single b (1 : ℂ)) a := rfl

/-- **The local circuit action is the action of `localUnitary`.** -/
lemma applyCircuitOn_eq_mulVec {n : ℕ} (A : Finset (Fin n))
    (C : List (List (Gate n))) (σ : (↥A → Bool) → ℂ) :
    applyCircuitOn A C σ = (localUnitary A C).mulVec σ := by
  rw [← applyCircuitOn_restrictCircuit A C]
  funext a
  rw [applyCircuitOn_apply_eq_sum]
  rfl

/-- **P11.4, matrix form: the whole circuit acts through the block matrices.** On a
block product state, the circuit acts by applying, on each block, the matrix of the
restricted circuit to the corresponding local factor. -/
theorem applyCircuit_blockProduct_mulVec {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (C : List (List (Gate n)))
    (hC : ∀ L ∈ C, ∀ g ∈ L, ∃ A : ↥P, GateWithin (A : Finset (Fin n)) g) :
    applyCircuit C (blockProduct P φ) =
      blockProduct P (fun A : ↥P => (blockUnitary P C A).mulVec (φ A)) := by
  rw [applyCircuit_blockProduct hdisj φ C hC]
  congr 1
  funext A
  rw [applyCircuitOn_eq_mulVec]
  rfl

/-- **P11.4, matrix form in the strip family.** -/
theorem applyCircuit_blockProduct_strip_mulVec {n : ℕ}
    (φ : (A : ↥(stripFamily n)) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (C : List (List (Gate n)))
    (hC : ∀ L ∈ C, ∀ g ∈ L, ∃ j : ℕ, WithinStrip j g) :
    applyCircuit C (blockProduct (stripFamily n) φ) =
      blockProduct (stripFamily n)
        (fun A : ↥(stripFamily n) => (blockUnitary (stripFamily n) C A).mulVec (φ A)) :=
  applyCircuit_blockProduct_mulVec stripFamily_pairwiseDisjoint φ C
    (fun L hL g hg => exists_stripFamily_of_withinStrip (hC L hL g hg))

end

end QuantumComplexityTheory.Shallow2DBoundary
