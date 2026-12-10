import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.Frontier
import QuantumComplexityTheory.Shallow2DBoundary.FamilyProduct

/-!

# shallow-2d formalization: operator-level strip factorization (T9.7, first step)

P9 Theorem 1 (as recorded in `Frontier.lean`, §"Set-level strip decomposition")
decomposes the grid into the horizontal strips `R_j = {(w,h) | h / 2 = j}` and
concludes `rank(B_S) = ∏_j rank(B_{S ∩ R_j})`. `Frontier.lean` formalizes only the
set-level ingredient (the cut index set splits as a product over strips). This file
formalizes the **operator-level** ingredient: a circuit whose gates each stay inside
a single strip prepares a strip product state.

Scope of this file (and what it does **not** claim):

* strips of the qubit register: `stripRows n j = {q | q / 2 = j}` (the row pair
  `{2j, 2j+1}`), the finite family `stripFamily n` of all strips, and its
  partition properties (nonempty for `0 < n`, pairwise disjoint, covering);
* the support of a gate (`gateSupport`), the predicate `GateWithin A g` that the
  support of `g` is contained in `A`, and the support lemmas: a gate inside a strip
  does not couple different row pairs, and a gate lies in at most one strip;
* the block product state `blockProduct P φ` and the **gate action** on it: a gate
  whose support lies in a block `A ∈ P` updates only the local factor of `A`
  (`apply1q_blockProduct`, `applyCZ_blockProduct`, `applyCPhase_blockProduct`,
  `applyGate_blockProduct`); `CPhase i j θ` is handled for **every** angle `θ`,
  with the same support and strip bookkeeping as `CZ`;
* the induction over layers and circuits (`exists_blockProduct_applyLayer`,
  `exists_blockProduct_applyCircuit`) and the specialization to strips:
  a circuit all of whose gates lie in some strip sends the all-zero state to a
  strip product state (`exists_stripProductState_of_circuit`);
* the **rank-one case of the cut factorization**: if every strip's local state is
  itself a product across the induced cut `S ∩ R_j | R_j \ S`, then the whole state
  is a product across `S` (`isRankOneCut_of_blockLocalRankOne`, and its strip form
  `isRankOneCut_of_stripLocalRankOne`).

Not formalized here (see `README.md`, "未证清单"): the general rank product
`cutRank ψ S = ∏_j cutRank_{R_j}(σ_j)(S ∩ R_j)`. That needs (a) the reindexing of
the two cut index sets by the strip partition, and (b) the Kronecker-product rank
formula `rank (M ⊗ N) = rank M * rank N` together with its iteration over the strip
family. Neither is available in this directory, and Mathlib v4.35.0 has no rank
formula for `Matrix.kronecker` (only `det`, `trace` and the bilinearity/reindexing
lemmas); only the rank-one (`1 = ∏ 1`) instance of the product formula is proved
here. Nothing in this file claims T9.7 as a whole, and no gate decomposition beyond
`Gate` as defined in `Basic.lean` is assumed.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### Strips of the qubit register

The register of `Basic.lean` is `Fin n`, with no grid structure. A strip is the row
pair `{2j, 2j+1}` read off the qubit index; this is the same filter as
`Frontier.strip` (which applies it to the row coordinate of a grid vertex), see
`strip_eq_filter`.
-/

/-- The `j`-th strip of an `n`-qubit register: the qubit indices `q` with `q / 2 = j`,
i.e. the row pair `{2j, 2j+1}`. -/
def stripRows (n j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun q : Fin n => q.val / 2 = j)

/-- Membership in a strip. -/
@[simp] lemma mem_stripRows {n j : ℕ} {q : Fin n} :
    q ∈ stripRows n j ↔ q.val / 2 = j := by
  simp [stripRows]

/-- Two strips containing a common qubit are equal. -/
lemma stripRows_eq_of_mem {n j j' : ℕ} {q : Fin n}
    (h : q ∈ stripRows n j) (h' : q ∈ stripRows n j') : stripRows n j = stripRows n j' := by
  rw [mem_stripRows] at h h'
  rw [← h, ← h']

/-- Distinct strips are disjoint. -/
lemma stripRows_disjoint {n j j' : ℕ} (h : j ≠ j') :
    Disjoint (stripRows n j) (stripRows n j') := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  rw [mem_stripRows] at hq hq'
  exact h (hq.symm.trans hq')

/-- The strip indices that occur in an `n`-qubit register. -/
def stripIndexSet (n : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin n)).image (fun q : Fin n => q.val / 2)

/-- Membership in the strip index set. -/
lemma mem_stripIndexSet {n j : ℕ} :
    j ∈ stripIndexSet n ↔ ∃ q : Fin n, q.val / 2 = j := by
  simp [stripIndexSet]

/-- The finite family of all strips of the register. -/
def stripFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  (stripIndexSet n).image (stripRows n)

/-- Membership in the strip family. -/
lemma mem_stripFamily {n : ℕ} {A : Finset (Fin n)} :
    A ∈ stripFamily n ↔ ∃ j ∈ stripIndexSet n, stripRows n j = A := by
  simp [stripFamily]

/-- The strips of a nonempty register form a nonempty family. -/
lemma stripFamily_nonempty {n : ℕ} (hn : 0 < n) : (stripFamily n).Nonempty := by
  refine ⟨stripRows n 0, mem_stripFamily.mpr ⟨0, ?_, rfl⟩⟩
  exact mem_stripIndexSet.mpr ⟨⟨0, hn⟩, by simp⟩

/-- Distinct members of the strip family are disjoint. -/
lemma stripFamily_pairwiseDisjoint {n : ℕ} :
    ∀ A ∈ stripFamily n, ∀ B ∈ stripFamily n, A ≠ B → Disjoint A B := by
  intro A hA B hB hAB
  obtain ⟨j, -, rfl⟩ := mem_stripFamily.mp hA
  obtain ⟨j', -, rfl⟩ := mem_stripFamily.mp hB
  exact stripRows_disjoint (fun h => hAB (by rw [h]))

/-- The strips cover the register. -/
lemma stripFamily_biUnion {n : ℕ} : (stripFamily n).biUnion id = Finset.univ := by
  ext q
  constructor
  · intro _; exact Finset.mem_univ q
  · intro _
    refine Finset.mem_biUnion.mpr ⟨stripRows n (q.val / 2), ?_, ?_⟩
    · exact mem_stripFamily.mpr ⟨q.val / 2, mem_stripIndexSet.mpr ⟨q, rfl⟩, rfl⟩
    · exact mem_stripRows.mpr rfl

/-- **Consistency with `Frontier.strip`.** The grid-vertex strip of `Frontier.lean`
is the same filter, applied to the row coordinate `v.2`. Only the register on which
the filter acts differs: `Frontier` works on grid vertices, this file on the qubit
index of a `State n`. -/
lemma strip_eq_filter (s j : ℕ) :
    strip s j = Finset.univ.filter (fun v : GridVertex s => v.2.val / 2 = j) := rfl

/-! ### Gate support

`Gate` (`Basic.lean`) has single-qubit gates `H`, `RY`, `RZ`, the two-qubit
`CZ`, and the arbitrary-angle controlled phase `CPhase`. The support of a gate is
the set of qubits it touches; in particular `CPhase i j θ` and `CZ i j` share the
support `{i, j}`, so the strip bookkeeping is the same for every angle `θ`.
-/

/-- The support of a gate: the set of qubits on which it acts. -/
def gateSupport {n : ℕ} : Gate n → Finset (Fin n)
  | Gate.H i => {i}
  | Gate.RY i _ => {i}
  | Gate.RZ i _ => {i}
  | Gate.CZ i j => {i, j}
  | Gate.CPhase i j _ => {i, j}

/-- The gate acts inside the block `A`: its support is contained in `A`. -/
def GateWithin {n : ℕ} (A : Finset (Fin n)) (g : Gate n) : Prop := gateSupport g ⊆ A

/-- The gate acts inside the strip `j`. -/
def WithinStrip {n : ℕ} (j : ℕ) (g : Gate n) : Prop := GateWithin (stripRows n j) g

lemma gateWithin_H {n : ℕ} {A : Finset (Fin n)} {i : Fin n} :
    GateWithin A (Gate.H i) ↔ i ∈ A := by
  simp [GateWithin, gateSupport]

lemma gateWithin_RY {n : ℕ} {A : Finset (Fin n)} {i : Fin n} {θ : ℝ} :
    GateWithin A (Gate.RY i θ) ↔ i ∈ A := by
  simp [GateWithin, gateSupport]

lemma gateWithin_RZ {n : ℕ} {A : Finset (Fin n)} {i : Fin n} {φ : ℝ} :
    GateWithin A (Gate.RZ i φ) ↔ i ∈ A := by
  simp [GateWithin, gateSupport]

lemma gateWithin_CZ {n : ℕ} {A : Finset (Fin n)} {i j : Fin n} :
    GateWithin A (Gate.CZ i j) ↔ i ∈ A ∧ j ∈ A := by
  constructor
  · intro h
    exact ⟨h (by simp [gateSupport]), h (by simp [gateSupport])⟩
  · intro h q hq
    rw [gateSupport] at hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact h.1
    · rw [Finset.mem_singleton.mp hq]
      exact h.2

/-- A controlled phase at **any** angle has the same support as `CZ`: the two qubits
`i`, `j`. The angle is invisible to the strip bookkeeping. -/
lemma gateWithin_CPhase {n : ℕ} {A : Finset (Fin n)} {i j : Fin n} {θ : ℝ} :
    GateWithin A (Gate.CPhase i j θ) ↔ i ∈ A ∧ j ∈ A := by
  constructor
  · intro h
    exact ⟨h (by simp [gateSupport]), h (by simp [gateSupport])⟩
  · intro h q hq
    rw [gateSupport] at hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact h.1
    · rw [Finset.mem_singleton.mp hq]
      exact h.2

lemma WithinStrip_H {n : ℕ} {j : ℕ} {i : Fin n} :
    WithinStrip j (Gate.H i) ↔ i ∈ stripRows n j :=
  gateWithin_H

lemma WithinStrip_CZ {n : ℕ} {j : ℕ} {i j' : Fin n} :
    WithinStrip j (Gate.CZ i j') ↔ i ∈ stripRows n j ∧ j' ∈ stripRows n j :=
  gateWithin_CZ

lemma WithinStrip_CPhase {n : ℕ} {j : ℕ} {i j' : Fin n} {θ : ℝ} :
    WithinStrip j (Gate.CPhase i j' θ) ↔ i ∈ stripRows n j ∧ j' ∈ stripRows n j :=
  gateWithin_CPhase

/-- The support of a gate is nonempty. -/
lemma gateSupport_nonempty {n : ℕ} (g : Gate n) : (gateSupport g).Nonempty := by
  cases g with
  | H i => exact ⟨i, by simp [gateSupport]⟩
  | RY i θ => exact ⟨i, by simp [gateSupport]⟩
  | RZ i φ => exact ⟨i, by simp [gateSupport]⟩
  | CZ i j => exact ⟨i, by simp [gateSupport]⟩
  | CPhase i j θ => exact ⟨i, by simp [gateSupport]⟩

/-- **Support lemma: a gate inside a strip touches only qubits of that strip.** -/
lemma gateWithin_strip_support {n : ℕ} (g : Gate n) {j : ℕ}
    (h : WithinStrip j g) : ∀ q ∈ gateSupport g, q.val / 2 = j := by
  intro q hq
  exact mem_stripRows.mp (h hq)

/-- **Support lemma: a gate lies in at most one strip.** -/
lemma stripRows_eq_of_withinStrip {n : ℕ} (g : Gate n) {j j' : ℕ}
    (h : WithinStrip j g) (h' : WithinStrip j' g) :
    stripRows n j = stripRows n j' := by
  obtain ⟨q, hq⟩ := gateSupport_nonempty g
  exact stripRows_eq_of_mem (h hq) (h' hq)

/-- **Support lemma: a `CZ` inside a strip couples qubits of the same row pair.** -/
lemma cz_div_eq_of_withinStrip {n : ℕ} {i i' : Fin n} {j : ℕ}
    (h : WithinStrip j (Gate.CZ i i')) : i.val / 2 = i'.val / 2 := by
  obtain ⟨h1, h2⟩ := gateWithin_CZ.mp h
  rw [mem_stripRows] at h1 h2
  rw [h1, h2]

/-- **Support lemma: a `CPhase` at any angle inside a strip couples qubits of the
same row pair.** This is the strip-level content of "arbitrary `CPhase` angles do
not break the row-pair strip decomposition". -/
lemma cphase_div_eq_of_withinStrip {n : ℕ} {i i' : Fin n} {j : ℕ} {θ : ℝ}
    (h : WithinStrip j (Gate.CPhase i i' θ)) : i.val / 2 = i'.val / 2 := by
  obtain ⟨h1, h2⟩ := gateWithin_CPhase.mp h
  rw [mem_stripRows] at h1 h2
  rw [h1, h2]

/-- In particular, a gate inside the strip `j` never couples qubits of two
different row pairs. -/
lemma cz_withinStrip_of_div_eq {n : ℕ} {i i' : Fin n} {j : ℕ}
    (h : WithinStrip j (Gate.CZ i i')) {j' : ℕ} (hi : i ∈ stripRows n j') :
    i' ∈ stripRows n j' := by
  rw [mem_stripRows] at hi ⊢
  rw [← cz_div_eq_of_withinStrip h]
  exact hi

/-! ### The block product state

`familyProductState` (`FamilyProduct.lean`) is indexed by a finite family of blocks
of the register. For the circuit induction it is convenient to index the local
factors by the subtype `↥P` of members of the family; `blockProduct` is that
reindexing, and `blockProduct_apply` records the amplitude formula.
-/

/-- The product state with one local factor per member of the family `P`. -/
def blockProduct {n : ℕ} (P : Finset (Finset (Fin n)))
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ) : State n :=
  familyProductState P (fun A a => if h : A ∈ P then φ ⟨A, h⟩ a else 0)

/-- The amplitude of `blockProduct`: the product of the local factors at the
restrictions of the bit string to the blocks. -/
lemma blockProduct_apply {n : ℕ} (P : Finset (Finset (Fin n)))
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ) (x : BitString n) :
    blockProduct P φ x = ∏ A : ↥P, φ A (restrictBits (A : Finset (Fin n)) x) := by
  classical
  rw [blockProduct, familyProductState_apply]
  refine Finset.prod_bij (fun A hA => (⟨A, hA⟩ : ↥P)) ?_ ?_ ?_ ?_
  · intro A _
    exact Finset.mem_univ _
  · intro A _ B _ h
    exact congrArg Subtype.val h
  · intro A _
    exact ⟨A.val, A.2, rfl⟩
  · intro A hA
    rw [dite_eq_left hA]

/-- **The two presentations agree.** `blockProduct` is the `familyProductState` of
the family with the local factors extended by zero outside the family. -/
lemma familyProductState_dite_eq_blockProduct {n : ℕ} (P : Finset (Finset (Fin n)))
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ) :
    familyProductState P (fun A a => if h : A ∈ P then φ ⟨A, h⟩ a else 0) =
      blockProduct P φ := rfl

/-! ### Local gates on a block

The global gates `apply1q` and `applyCZ` of `Basic.lean` act on a `State n`. The
local versions below act on a state of a block, i.e. on `(↥A → Bool) → ℂ`. -/

/-- A single-qubit gate applied at the position `i` of the block `A`. -/
def apply1qOn {n : ℕ} (A : Finset (Fin n)) (U : Matrix2) (i : Fin n) (hi : i ∈ A)
    (σ : (↥A → Bool) → ℂ) : (↥A → Bool) → ℂ :=
  fun a => ∑ b : Bool, U (bitIdx (a ⟨i, hi⟩)) (bitIdx b) * σ (Function.update a ⟨i, hi⟩ b)

/-- A controlled-`Z` phase on the pair `(i, j)` of the block `A`. -/
def applyCZOn {n : ℕ} (A : Finset (Fin n)) (i j : Fin n) (hi : i ∈ A) (hj : j ∈ A)
    (σ : (↥A → Bool) → ℂ) : (↥A → Bool) → ℂ :=
  fun a => if a ⟨i, hi⟩ = true ∧ a ⟨j, hj⟩ = true then -σ a else σ a

/-- An arbitrary-angle controlled phase on the pair `(i, j)` of the block `A`. -/
def applyCPhaseOn {n : ℕ} (A : Finset (Fin n)) (i j : Fin n) (hi : i ∈ A) (hj : j ∈ A)
    (θ : ℝ) (σ : (↥A → Bool) → ℂ) : (↥A → Bool) → ℂ :=
  fun a => if a ⟨i, hi⟩ = true ∧ a ⟨j, hj⟩ = true then
    Complex.exp ((θ : ℂ) * Complex.I) * σ a else σ a

/-! ### Restriction and the global gates -/

/-- Updating a coordinate outside a block does not change the restriction to it. -/
lemma restrictBits_update_of_notMem {n : ℕ} {A : Finset (Fin n)} {i : Fin n}
    (h : i ∉ A) (x : BitString n) (b : Bool) :
    restrictBits A (Function.update x i b) = restrictBits A x := by
  funext q
  have hqi : (q : Fin n) ≠ i := fun he => h (he ▸ q.2)
  simp [restrictBits, hqi]

/-- Updating a coordinate inside a block updates the restriction to that block. -/
lemma restrictBits_update_of_mem {n : ℕ} {A : Finset (Fin n)} {i : Fin n}
    (h : i ∈ A) (x : BitString n) (b : Bool) :
    restrictBits A (Function.update x i b) =
      Function.update (restrictBits A x) ⟨i, h⟩ b := by
  funext q
  by_cases hq : q = ⟨i, h⟩
  · subst hq
    simp [restrictBits]
  · have hqi : (q : Fin n) ≠ i := fun he => hq (Subtype.ext he)
    simp [restrictBits, hqi, hq]

/-- The restriction of a restriction: a value on `S` restricts to `S ∩ A` in the
same way as the restriction to `A` does. -/
lemma restrictAssign_restrictBits {n : ℕ} {S A : Finset (Fin n)} (x : BitString n) :
    (fun q : ↥(S ∩ A) => restrictBits A x ⟨q.1, (Finset.mem_inter.mp q.2).2⟩) =
      fun q : ↥(S ∩ A) => restrictBits S x ⟨q.1, (Finset.mem_inter.mp q.2).1⟩ := by
  funext q
  rfl

/-- The complementary version: a value on `Sᶜ` restricts to `A \ S` in the same way
as the restriction to `A` does. -/
lemma restrictAssign_restrictBits_compl {n : ℕ} {S A : Finset (Fin n)} (x : BitString n) :
    (fun q : ↥(relCompl A (S ∩ A)) =>
        restrictBits A x ⟨q.1, (mem_relCompl.mp q.2).1⟩) =
      fun q : ↥(relCompl A (S ∩ A)) =>
        restrictBits (complFinset S) x
          ⟨q.1, mem_complFinset.mpr (fun hqS =>
            (mem_relCompl.mp q.2).2 (Finset.mem_inter.mpr ⟨hqS, (mem_relCompl.mp q.2).1⟩))⟩ := by
  funext q
  rfl

/-! ### The gate action on a block product state

The mathematical content of this section is that a gate supported in a block `A`
of a pairwise disjoint family changes only the local factor of `A`: all other local
factors see a restriction that is untouched by the gate.
-/

/-- **A single-qubit gate updates one local factor.** -/
lemma apply1q_blockProduct {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    {A₀ : ↥P} {i : Fin n} (hi : i ∈ (A₀ : Finset (Fin n))) (U : Matrix2) :
    apply1q U i (blockProduct P φ) =
      blockProduct P (Function.update φ A₀
        (apply1qOn (A₀ : Finset (Fin n)) U i hi (φ A₀))) := by
  classical
  -- the other blocks do not contain `i`
  have hnotmem : ∀ A : ↥P, A ≠ A₀ → i ∉ (A : Finset (Fin n)) := by
    intro A hA
    have hd : Disjoint (A : Finset (Fin n)) (A₀ : Finset (Fin n)) :=
      hdisj (A : Finset (Fin n)) A.2 (A₀ : Finset (Fin n)) A₀.2
        (fun h => hA (Subtype.ext h))
    intro hiA
    exact Finset.disjoint_left.mp hd hiA hi
  funext x
  set C : ℂ := ∏ A ∈ (Finset.univ : Finset ↥P).erase A₀,
    φ A (restrictBits (A : Finset (Fin n)) x) with hC
  -- the product at the string updated at `i`
  have hprod : ∀ b : Bool,
      (∏ A : ↥P, φ A (restrictBits (A : Finset (Fin n)) (Function.update x i b))) =
        φ A₀ (Function.update (restrictBits (A₀ : Finset (Fin n)) x) ⟨i, hi⟩ b) * C := by
    intro b
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset ↥P)
      (fun A : ↥P => φ A (restrictBits (A : Finset (Fin n)) (Function.update x i b)))
      (Finset.mem_univ A₀)
    rw [← hsplit]
    congr 1
    · rw [restrictBits_update_of_mem hi]
    · rw [hC]
      refine Finset.prod_congr rfl (fun A hA => ?_)
      have hAA₀ : A ≠ A₀ := (Finset.mem_erase.mp hA).1
      exact congrArg (φ A) (restrictBits_update_of_notMem (hnotmem A hAA₀) x b)
  -- the product of the updated family
  have hprod' :
      (∏ A : ↥P,
          (Function.update φ A₀ (apply1qOn (A₀ : Finset (Fin n)) U i hi (φ A₀))) A
            (restrictBits (A : Finset (Fin n)) x)) =
        apply1qOn (A₀ : Finset (Fin n)) U i hi (φ A₀)
            (restrictBits (A₀ : Finset (Fin n)) x) * C := by
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset ↥P)
      (fun A : ↥P =>
        (Function.update φ A₀ (apply1qOn (A₀ : Finset (Fin n)) U i hi (φ A₀))) A
          (restrictBits (A : Finset (Fin n)) x))
      (Finset.mem_univ A₀)
    rw [← hsplit, hC]
    congr 1
    · simp
    · refine Finset.prod_congr rfl (fun A hA => ?_)
      have hAA₀ : A ≠ A₀ := (Finset.mem_erase.mp hA).1
      simp [Function.update, hAA₀]
  -- the two sides
  have hL : apply1q U i (blockProduct P φ) x =
      (∑ b : Bool, U (bitIdx (x i)) (bitIdx b) *
        φ A₀ (Function.update (restrictBits (A₀ : Finset (Fin n)) x) ⟨i, hi⟩ b)) * C := by
    rw [apply1q]
    have hcongr : (∑ b : Bool, U (bitIdx (x i)) (bitIdx b) *
          (blockProduct P φ) (Function.update x i b)) =
        ∑ b : Bool, (U (bitIdx (x i)) (bitIdx b) *
          φ A₀ (Function.update (restrictBits (A₀ : Finset (Fin n)) x) ⟨i, hi⟩ b)) * C := by
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [blockProduct_apply, hprod b, mul_assoc]
    rw [hcongr]
    exact (Finset.sum_mul _ _ _).symm
  have hR : blockProduct P (Function.update φ A₀
        (apply1qOn (A₀ : Finset (Fin n)) U i hi (φ A₀))) x =
      apply1qOn (A₀ : Finset (Fin n)) U i hi (φ A₀)
          (restrictBits (A₀ : Finset (Fin n)) x) * C := by
    rw [blockProduct_apply]
    exact hprod'
  rw [hL, hR]
  congr 1

/-- **A `CZ` inside a block updates one local factor.** -/
lemma applyCZ_blockProduct {n : ℕ} {P : Finset (Finset (Fin n))}
    (_hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    {A₀ : ↥P} {i j : Fin n}
    (hi : i ∈ (A₀ : Finset (Fin n))) (hj : j ∈ (A₀ : Finset (Fin n))) :
    applyCZ i j (blockProduct P φ) =
      blockProduct P (Function.update φ A₀
        (applyCZOn (A₀ : Finset (Fin n)) i j hi hj (φ A₀))) := by
  classical
  funext x
  set C : ℂ := ∏ A ∈ (Finset.univ : Finset ↥P).erase A₀,
    φ A (restrictBits (A : Finset (Fin n)) x) with hC
  have hprod :
      (∏ A : ↥P, φ A (restrictBits (A : Finset (Fin n)) x)) =
        φ A₀ (restrictBits (A₀ : Finset (Fin n)) x) * C := by
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset ↥P)
      (fun A : ↥P => φ A (restrictBits (A : Finset (Fin n)) x)) (Finset.mem_univ A₀)
    rw [← hsplit, hC]
  have hprod' :
      (∏ A : ↥P,
          (Function.update φ A₀
            (applyCZOn (A₀ : Finset (Fin n)) i j hi hj (φ A₀))) A
            (restrictBits (A : Finset (Fin n)) x)) =
        applyCZOn (A₀ : Finset (Fin n)) i j hi hj (φ A₀)
            (restrictBits (A₀ : Finset (Fin n)) x) * C := by
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset ↥P)
      (fun A : ↥P =>
        (Function.update φ A₀ (applyCZOn (A₀ : Finset (Fin n)) i j hi hj (φ A₀))) A
          (restrictBits (A : Finset (Fin n)) x))
      (Finset.mem_univ A₀)
    rw [← hsplit, hC]
    congr 1
    · simp
    · refine Finset.prod_congr rfl (fun A hA => ?_)
      have hAA₀ : A ≠ A₀ := (Finset.mem_erase.mp hA).1
      simp [Function.update, hAA₀]
  have hL : applyCZ i j (blockProduct P φ) x =
      (if x i = true ∧ x j = true then
        -(φ A₀ (restrictBits (A₀ : Finset (Fin n)) x) * C)
        else φ A₀ (restrictBits (A₀ : Finset (Fin n)) x) * C) := by
    rw [applyCZ, blockProduct_apply, hprod]
  have hR : blockProduct P (Function.update φ A₀
        (applyCZOn (A₀ : Finset (Fin n)) i j hi hj (φ A₀))) x =
      (if x i = true ∧ x j = true then
        -(φ A₀ (restrictBits (A₀ : Finset (Fin n)) x) * C)
        else φ A₀ (restrictBits (A₀ : Finset (Fin n)) x) * C) := by
    rw [blockProduct_apply, hprod']
    show (if (restrictBits (A₀ : Finset (Fin n)) x) ⟨i, hi⟩ = true ∧
          (restrictBits (A₀ : Finset (Fin n)) x) ⟨j, hj⟩ = true
        then -φ A₀ (restrictBits (A₀ : Finset (Fin n)) x)
        else φ A₀ (restrictBits (A₀ : Finset (Fin n)) x)) * C =
      (if x i = true ∧ x j = true
        then -(φ A₀ (restrictBits (A₀ : Finset (Fin n)) x) * C)
        else φ A₀ (restrictBits (A₀ : Finset (Fin n)) x) * C)
    by_cases h : x i = true ∧ x j = true
    · have hloc : (restrictBits (A₀ : Finset (Fin n)) x) ⟨i, hi⟩ = true ∧
          (restrictBits (A₀ : Finset (Fin n)) x) ⟨j, hj⟩ = true := h
      rw [ite_eq_left h, ite_eq_left hloc]
      ring
    · have hloc : ¬ ((restrictBits (A₀ : Finset (Fin n)) x) ⟨i, hi⟩ = true ∧
          (restrictBits (A₀ : Finset (Fin n)) x) ⟨j, hj⟩ = true) := h
      rw [ite_eq_right h, ite_eq_right hloc]
  rw [hL, hR]

/-- **A controlled phase at any angle, inside a block, updates one local factor.**

This is the `CPhase` counterpart of `applyCZ_blockProduct` and the operator-level
content of "arbitrary `CPhase` angles preserve the block product form": the phase
`e^{iθ}` acts on the `|11⟩` component of the local factor of `A₀` only. -/
lemma applyCPhase_blockProduct {n : ℕ} {P : Finset (Finset (Fin n))}
    (_hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    {A₀ : ↥P} {i j : Fin n}
    (hi : i ∈ (A₀ : Finset (Fin n))) (hj : j ∈ (A₀ : Finset (Fin n))) (θ : ℝ) :
    applyCPhase i j θ (blockProduct P φ) =
      blockProduct P (Function.update φ A₀
        (applyCPhaseOn (A₀ : Finset (Fin n)) i j hi hj θ (φ A₀))) := by
  classical
  funext x
  set C : ℂ := ∏ A ∈ (Finset.univ : Finset ↥P).erase A₀,
    φ A (restrictBits (A : Finset (Fin n)) x) with hC
  have hprod :
      (∏ A : ↥P, φ A (restrictBits (A : Finset (Fin n)) x)) =
        φ A₀ (restrictBits (A₀ : Finset (Fin n)) x) * C := by
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset ↥P)
      (fun A : ↥P => φ A (restrictBits (A : Finset (Fin n)) x)) (Finset.mem_univ A₀)
    rw [← hsplit, hC]
  have hprod' :
      (∏ A : ↥P,
          (Function.update φ A₀
            (applyCPhaseOn (A₀ : Finset (Fin n)) i j hi hj θ (φ A₀))) A
            (restrictBits (A : Finset (Fin n)) x)) =
        applyCPhaseOn (A₀ : Finset (Fin n)) i j hi hj θ (φ A₀)
            (restrictBits (A₀ : Finset (Fin n)) x) * C := by
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset ↥P)
      (fun A : ↥P =>
        (Function.update φ A₀ (applyCPhaseOn (A₀ : Finset (Fin n)) i j hi hj θ (φ A₀))) A
          (restrictBits (A : Finset (Fin n)) x))
      (Finset.mem_univ A₀)
    rw [← hsplit, hC]
    congr 1
    · simp
    · refine Finset.prod_congr rfl (fun A hA => ?_)
      have hAA₀ : A ≠ A₀ := (Finset.mem_erase.mp hA).1
      simp [Function.update, hAA₀]
  have hL : applyCPhase i j θ (blockProduct P φ) x =
      (if x i = true ∧ x j = true then
        Complex.exp ((θ : ℂ) * Complex.I) *
          (φ A₀ (restrictBits (A₀ : Finset (Fin n)) x) * C)
        else φ A₀ (restrictBits (A₀ : Finset (Fin n)) x) * C) := by
    rw [applyCPhase, blockProduct_apply, hprod]
  have hR : blockProduct P (Function.update φ A₀
        (applyCPhaseOn (A₀ : Finset (Fin n)) i j hi hj θ (φ A₀))) x =
      (if x i = true ∧ x j = true then
        Complex.exp ((θ : ℂ) * Complex.I) *
          (φ A₀ (restrictBits (A₀ : Finset (Fin n)) x) * C)
        else φ A₀ (restrictBits (A₀ : Finset (Fin n)) x) * C) := by
    rw [blockProduct_apply, hprod']
    show (if (restrictBits (A₀ : Finset (Fin n)) x) ⟨i, hi⟩ = true ∧
          (restrictBits (A₀ : Finset (Fin n)) x) ⟨j, hj⟩ = true
        then Complex.exp ((θ : ℂ) * Complex.I) *
          φ A₀ (restrictBits (A₀ : Finset (Fin n)) x)
        else φ A₀ (restrictBits (A₀ : Finset (Fin n)) x)) * C =
      (if x i = true ∧ x j = true
        then Complex.exp ((θ : ℂ) * Complex.I) *
          (φ A₀ (restrictBits (A₀ : Finset (Fin n)) x) * C)
        else φ A₀ (restrictBits (A₀ : Finset (Fin n)) x) * C)
    by_cases h : x i = true ∧ x j = true
    · have hloc : (restrictBits (A₀ : Finset (Fin n)) x) ⟨i, hi⟩ = true ∧
          (restrictBits (A₀ : Finset (Fin n)) x) ⟨j, hj⟩ = true := h
      rw [ite_eq_left h, ite_eq_left hloc]
      ring
    · have hloc : ¬ ((restrictBits (A₀ : Finset (Fin n)) x) ⟨i, hi⟩ = true ∧
          (restrictBits (A₀ : Finset (Fin n)) x) ⟨j, hj⟩ = true) := h
      rw [ite_eq_right h, ite_eq_right hloc]
  rw [hL, hR]

/-- **A gate supported in a block updates one local factor.** -/
lemma applyGate_blockProduct {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (g : Gate n) {A₀ : ↥P} (h : GateWithin (A₀ : Finset (Fin n)) g) :
    ∃ φ' : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ,
      applyGate g (blockProduct P φ) = blockProduct P φ' := by
  cases g with
  | H i =>
      exact ⟨_, apply1q_blockProduct hdisj φ (gateWithin_H.mp h) hadamard⟩
  | RY i θ =>
      exact ⟨_, apply1q_blockProduct hdisj φ (gateWithin_RY.mp h) (ryMatrix θ)⟩
  | RZ i φ₀ =>
      exact ⟨_, apply1q_blockProduct hdisj φ (gateWithin_RZ.mp h) (rzMatrix φ₀)⟩
  | CZ i j =>
      obtain ⟨hi, hj⟩ := gateWithin_CZ.mp h
      exact ⟨_, applyCZ_blockProduct hdisj φ hi hj⟩
  | CPhase i j θ =>
      obtain ⟨hi, hj⟩ := gateWithin_CPhase.mp h
      exact ⟨_, applyCPhase_blockProduct hdisj φ hi hj θ⟩

/-- **A layer whose gates each lie in a block preserves the block product form.** -/
lemma exists_blockProduct_applyLayer {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ) :
    ∀ (L : List (Gate n)), (∀ g ∈ L, ∃ A : ↥P, GateWithin (A : Finset (Fin n)) g) →
      ∃ φ' : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ,
        applyLayer L (blockProduct P φ) = blockProduct P φ' := by
  intro L
  induction L with
  | nil =>
      intro _
      exact ⟨φ, rfl⟩
  | cons g L ih =>
      intro hL
      obtain ⟨φ₁, h₁⟩ := ih (fun g' hg' => hL g' (List.mem_cons_of_mem g hg'))
      obtain ⟨A₀, hA₀⟩ := hL g (by simp)
      obtain ⟨φ₂, h₂⟩ := applyGate_blockProduct hdisj φ₁ g hA₀
      refine ⟨φ₂, ?_⟩
      show applyGate g (applyLayer L (blockProduct P φ)) = blockProduct P φ₂
      rw [h₁, h₂]

/-- **A circuit whose gates each lie in a block preserves the block product form.** -/
theorem exists_blockProduct_applyCircuit {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ) :
    ∀ (C : List (List (Gate n))),
      (∀ L ∈ C, ∀ g ∈ L, ∃ A : ↥P, GateWithin (A : Finset (Fin n)) g) →
      ∃ φ' : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ,
        applyCircuit C (blockProduct P φ) = blockProduct P φ' := by
  intro C
  induction C with
  | nil =>
      intro _
      exact ⟨φ, rfl⟩
  | cons L C ih =>
      intro hC
      obtain ⟨φ₁, h₁⟩ := ih (fun L' hL' => hC L' (List.mem_cons_of_mem L hL'))
      obtain ⟨φ₂, h₂⟩ := exists_blockProduct_applyLayer hdisj φ₁ L
        (fun g hg => hC L (by simp) g hg)
      refine ⟨φ₂, ?_⟩
      show applyLayer L (applyCircuit C (blockProduct P φ)) = blockProduct P φ₂
      rw [h₁, h₂]

/-! ### The cut matrix factorizes over the blocks (rank-one case)

The general statement `cutRank ψ S = ∏_j cutRank (S ∩ R_j)` is not proved here: it
needs the reindexing of the cut index sets by the block partition and the
Kronecker-product rank formula (see `README.md`, "未证清单"). What is proved is the
rank-one instance `1 = ∏ 1`: if every block's local state is a product across the
induced cut `S ∩ A | A \ S`, then the whole state is a product across `S`.

The two global factors are assembled block by block, `U(a) = ∏_A u_A(a|_{S ∩ A})` and
`V(b) = ∏_A v_A(b|_{A \ S})`. Disjointness of the family is used only to select, for
a coordinate of `S` (or of `Sᶜ`), the unique block that contains it, so that `U` and
`V` are nonzero at one common assignment.
-/

/-- **Assembling a global assignment from local ones.** Let `F` be a finite family of
sets whose members `G A` are pairwise disjoint subsets of `T`, and let `y A` be an
assignment on each `G A`. Then there is one assignment on `T` whose restriction to
every `G A` is `y A`.

This is the index bookkeeping behind "the product of nonzero local states is
nonzero": the witnesses of nonvanishing of the local factors can be combined into a
single assignment because the members are disjoint. -/
lemma exists_assign_of_pairwiseDisjoint {n : ℕ} {T : Finset (Fin n)}
    (F : Finset (Finset (Fin n))) (G : Finset (Fin n) → Finset (Fin n))
    (hFT : ∀ A ∈ F, G A ⊆ T)
    (hdisj : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint (G A) (G B))
    (y : (A : Finset (Fin n)) → ↥(G A) → Bool) :
    ∃ a : ↥T → Bool, ∀ (A : Finset (Fin n)) (hA : A ∈ F),
      (fun q : ↥(G A) => a ⟨q.1, hFT A hA q.2⟩) = y A := by
  induction F using Finset.induction with
  | empty =>
      exact ⟨fun _ => false, by intro A hA; exact absurd hA (by simp)⟩
  | insert A₀ Q hAQ ih =>
      have hdisj' : ∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → Disjoint (G A) (G B) :=
        fun A hA B hB => hdisj A (Finset.mem_insert_of_mem hA) B (Finset.mem_insert_of_mem hB)
      obtain ⟨a, ha⟩ := ih (fun A hA => hFT A (Finset.mem_insert_of_mem hA)) hdisj'
      refine ⟨fun s => if h : (s : Fin n) ∈ G A₀ then y A₀ ⟨s.1, h⟩ else a s, ?_⟩
      intro A hA
      rcases Finset.mem_insert.mp hA with hAeq | hAQ'
      · subst A₀
        funext q
        show (if h : (q.1 : Fin n) ∈ G A then y A ⟨q.1, h⟩ else a ⟨q.1, _⟩) = y A q
        rw [dite_eq_left q.2]
      · funext q
        have hnotA₀ : (q.1 : Fin n) ∉ G A₀ := by
          intro hmem
          exact Finset.disjoint_left.mp
            (hdisj A₀ (Finset.mem_insert_self A₀ Q) A (Finset.mem_insert_of_mem hAQ')
              (fun h => hAQ (h ▸ hAQ'))) hmem q.2
        show (if h : (q.1 : Fin n) ∈ G A₀ then y A₀ ⟨q.1, h⟩ else a ⟨q.1, _⟩) = y A q
        rw [dite_eq_right hnotA₀]
        exact congrFun (ha A hAQ') q

/-- **The cut is a product cut if every block's local cut is.** -/
theorem isRankOneCut_of_blockLocalRankOne {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ) {S : Finset (Fin n)}
    (hlocal : ∀ A : ↥P,
      IsRankOneCutOn (A : Finset (Fin n)) (φ A) (S ∩ (A : Finset (Fin n)))) :
    IsRankOneCut (blockProduct P φ) S := by
  classical
  -- the two-block factorization of every local state across `S ∩ A | A \ S`
  have hfac : ∀ A : ↥P,
      ∃ (u : (↥(S ∩ (A : Finset (Fin n))) → Bool) → ℂ)
        (v : (↥(relCompl (A : Finset (Fin n)) (S ∩ (A : Finset (Fin n)))) → Bool) → ℂ),
        u ≠ 0 ∧ v ≠ 0 ∧
          ∀ y : ↥(A : Finset (Fin n)) → Bool,
            φ A y = u (fun q => y ⟨q.1, (Finset.mem_inter.mp q.2).2⟩) *
              v (fun q => y ⟨q.1, (mem_relCompl.mp q.2).1⟩) := by
    intro A
    exact exists_factors_of_cutRankOn_eq_one (C := (A : Finset (Fin n))) (σ := φ A)
      (T := S ∩ (A : Finset (Fin n))) Finset.inter_subset_right (hlocal A)
  choose u v huv using hfac
  -- a point where each local factor of `U` and of `V` is nonzero
  have hexU : ∀ A : ↥P, ∃ y : ↥(S ∩ (A : Finset (Fin n))) → Bool, u A y ≠ 0 := by
    intro A
    by_contra h
    exact (huv A).1 (funext fun y => not_not.mp (not_exists.mp h y))
  choose y0 hy0 using hexU
  have hexV : ∀ A : ↥P,
      ∃ z : ↥(relCompl (A : Finset (Fin n)) (S ∩ (A : Finset (Fin n)))) → Bool,
        v A z ≠ 0 := by
    intro A
    by_contra h
    exact (huv A).2.1 (funext fun z => not_not.mp (not_exists.mp h z))
  choose z0 hz0 using hexV
  -- the local witnesses combine into global assignments, by disjointness
  obtain ⟨a0, ha0'⟩ := exists_assign_of_pairwiseDisjoint (T := S) P
    (fun A => S ∩ A) (fun A _ => Finset.inter_subset_left)
    (fun A hA B hB hAB => by
      rw [Finset.disjoint_left]
      intro q hqA hqB
      exact Finset.disjoint_left.mp (hdisj A hA B hB hAB)
        (Finset.mem_inter.mp hqA).2 (Finset.mem_inter.mp hqB).2)
    (fun A => if h : A ∈ P then y0 ⟨A, h⟩ else fun _ => false)
  have ha0 : ∀ A : ↥P,
      (fun q : ↥(S ∩ (A : Finset (Fin n))) => a0 ⟨q.1, (Finset.mem_inter.mp q.2).1⟩) =
        y0 A := by
    intro A
    have h := ha0' (A : Finset (Fin n)) A.2
    rwa [dite_eq_left A.2] at h
  have hdisjV : ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
      Disjoint (relCompl (A : Finset (Fin n)) (S ∩ (A : Finset (Fin n))))
        (relCompl (B : Finset (Fin n)) (S ∩ (B : Finset (Fin n)))) := by
    intro A hA B hB hAB
    rw [Finset.disjoint_left]
    intro q hqA hqB
    exact Finset.disjoint_left.mp (hdisj (A : Finset (Fin n)) hA (B : Finset (Fin n)) hB hAB)
      (relCompl_subset (A : Finset (Fin n)) (S ∩ (A : Finset (Fin n))) hqA)
      (relCompl_subset (B : Finset (Fin n)) (S ∩ (B : Finset (Fin n))) hqB)
  have hFTV : ∀ A ∈ P, relCompl (A : Finset (Fin n)) (S ∩ (A : Finset (Fin n))) ⊆
      complFinset S := by
    intro A _ q hq
    exact mem_complFinset.mpr (fun hqS =>
      (mem_relCompl.mp hq).2 (Finset.mem_inter.mpr ⟨hqS, (mem_relCompl.mp hq).1⟩))
  obtain ⟨b0, hb0'⟩ := exists_assign_of_pairwiseDisjoint (T := complFinset S) P
    (fun A => relCompl A (S ∩ A)) hFTV hdisjV
    (fun A => if h : A ∈ P then z0 ⟨A, h⟩ else fun _ => false)
  have hb0 : ∀ A : ↥P,
      (fun q : ↥(relCompl (A : Finset (Fin n)) (S ∩ (A : Finset (Fin n)))) =>
        b0 ⟨q.1, hFTV (A : Finset (Fin n)) A.2 q.2⟩) = z0 A := by
    intro A
    have h := hb0' (A : Finset (Fin n)) A.2
    rwa [dite_eq_left A.2] at h
  -- the two global factors, and the amplitude factorization
  let U : (↥S → Bool) → ℂ := fun a =>
    ∏ A : ↥P, u A (fun q : ↥(S ∩ (A : Finset (Fin n))) =>
      a ⟨q.1, (Finset.mem_inter.mp q.2).1⟩)
  let V : (↥(complFinset S) → Bool) → ℂ := fun b =>
    ∏ A : ↥P, v A (fun q : ↥(relCompl (A : Finset (Fin n)) (S ∩ (A : Finset (Fin n)))) =>
      b ⟨q.1, mem_complFinset.mpr (fun hqS =>
        (mem_relCompl.mp q.2).2 (Finset.mem_inter.mpr ⟨hqS, (mem_relCompl.mp q.2).1⟩))⟩)
  have hkey : ∀ x : BitString n,
      blockProduct P φ x = U (restrictBits S x) * V (restrictBits (complFinset S) x) := by
    intro x
    have hstep : blockProduct P φ x =
        (∏ A : ↥P, u A (fun q : ↥(S ∩ (A : Finset (Fin n))) =>
          (restrictBits S x) ⟨q.1, (Finset.mem_inter.mp q.2).1⟩)) *
        (∏ A : ↥P, v A (fun q : ↥(relCompl (A : Finset (Fin n))
            (S ∩ (A : Finset (Fin n)))) =>
          (restrictBits (complFinset S) x) ⟨q.1, mem_complFinset.mpr (fun hqS =>
            (mem_relCompl.mp q.2).2
              (Finset.mem_inter.mpr ⟨hqS, (mem_relCompl.mp q.2).1⟩))⟩)) := by
      rw [blockProduct_apply]
      rw [Finset.prod_congr rfl
        (fun A (_ : A ∈ (Finset.univ : Finset ↥P)) =>
          (huv A).2.2 (restrictBits (A : Finset (Fin n)) x))]
      rw [Finset.prod_mul_distrib]
      simp only [restrictAssign_restrictBits, restrictAssign_restrictBits_compl]
    exact hstep
  -- both global factors are nonzero at one point
  have hU : U ≠ 0 := by
    intro h0
    have hval : (∏ A : ↥P, u A (y0 A)) = 0 := by
      have hcongr : (∏ A : ↥P, u A (fun q : ↥(S ∩ (A : Finset (Fin n))) =>
            a0 ⟨q.1, (Finset.mem_inter.mp q.2).1⟩)) = ∏ A : ↥P, u A (y0 A) :=
        Finset.prod_congr rfl (fun A _ => by rw [ha0 A])
      rw [← hcongr]
      exact congrFun h0 a0
    exact Finset.prod_ne_zero_iff.mpr (fun A _ => hy0 A) hval
  have hV : V ≠ 0 := by
    intro h0
    have hval : (∏ A : ↥P, v A (z0 A)) = 0 := by
      have hcongr : (∏ A : ↥P, v A (fun q : ↥(relCompl (A : Finset (Fin n))
              (S ∩ (A : Finset (Fin n)))) =>
            b0 ⟨q.1, hFTV (A : Finset (Fin n)) A.2 q.2⟩)) =
          ∏ A : ↥P, v A (z0 A) :=
        Finset.prod_congr rfl (fun A _ => by rw [hb0 A])
      rw [← hcongr]
      exact congrFun h0 b0
    exact Finset.prod_ne_zero_iff.mpr (fun A _ => hz0 A) hval
  -- the state is the product state across `S` with factors `U`, `V`
  have hψ : blockProduct P φ = productState S U V := funext hkey
  show cutRank (blockProduct P φ) S = 1
  rw [hψ]
  exact cutRank_productState S U V hU hV

/-- **T9.7, cut-matrix side, rank-one case.** The strip form of
`isRankOneCut_of_blockLocalRankOne`: if the local state of every strip is a product
across `S ∩ R_j | R_j \ S`, the global state is a product across `S`. -/
theorem isRankOneCut_of_stripLocalRankOne {n : ℕ} {S : Finset (Fin n)}
    (σ : (A : ↥(stripFamily n)) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (hσ : ∀ A : ↥(stripFamily n),
      IsRankOneCutOn (A : Finset (Fin n)) (σ A) (S ∩ (A : Finset (Fin n)))) :
    IsRankOneCut (blockProduct (stripFamily n) σ) S :=
  isRankOneCut_of_blockLocalRankOne stripFamily_pairwiseDisjoint σ hσ

/-! ### The all-zero state is a strip product state

The circuit statement above starts from a product state. The all-zero state is the
product state with the local factor "all coordinates false → 1, else 0" on every
block of a covering family.
-/

/-- The all-zero bit string state: amplitude `1` at `0…0` and `0` elsewhere. -/
def allZeroState (n : ℕ) : State n :=
  fun x => if (∀ q : Fin n, x q = false) then 1 else 0

/-- The local factor of the all-zero state on a block. -/
def allZeroFactor {n : ℕ} (A : Finset (Fin n)) : (↥A → Bool) → ℂ :=
  fun a => if (∀ q : ↥A, a q = false) then 1 else 0

/-- **The all-zero state is the product of its block local factors**, for any
family of blocks covering the register. -/
lemma blockState_allZero {n : ℕ} {P : Finset (Finset (Fin n))}
    (hcover : P.biUnion id = Finset.univ) :
    allZeroState n = blockProduct P (fun A : ↥P => allZeroFactor (A : Finset (Fin n))) := by
  classical
  funext x
  rw [blockProduct_apply]
  by_cases hx : ∀ q : Fin n, x q = false
  · rw [allZeroState, ite_eq_left hx]
    refine (Finset.prod_eq_one (s := (Finset.univ : Finset ↥P)) (f := fun A : ↥P =>
      allZeroFactor (A : Finset (Fin n)) (restrictBits (A : Finset (Fin n)) x))
      (fun A _ => ?_)).symm
    show (if ∀ q : ↥(A : Finset (Fin n)), (restrictBits (A : Finset (Fin n)) x) q = false
      then 1 else 0) = 1
    rw [ite_eq_left]
    intro q
    exact hx q.1
  · rw [allZeroState, ite_eq_right hx]
    obtain ⟨q, hq⟩ := not_forall.mp hx
    have hq' : x q = true := by
      cases h : x q <;> simp_all
    obtain ⟨A, hA, hqA⟩ :=
      Finset.mem_biUnion.mp (by rw [hcover]; exact Finset.mem_univ q)
    refine (Finset.prod_eq_zero (Finset.mem_univ (⟨A, hA⟩ : ↥P)) ?_).symm
    show (if ∀ r : ↥(A : Finset (Fin n)),
        (restrictBits (A : Finset (Fin n)) x) r = false then 1 else 0) = 0
    rw [ite_eq_right]
    intro hcontra
    have hcontra' : (restrictBits (A : Finset (Fin n)) x) ⟨q, hqA⟩ = false := hcontra ⟨q, hqA⟩
    rw [restrictBits] at hcontra'
    rw [hq'] at hcontra'
    exact absurd hcontra' (by simp)

/-! ### The strip specialization -/

/-- **T9.7, operator level: a circuit supported in strips prepares a strip product
state.** If every gate of the circuit lies in a single strip, the state prepared
from the all-zero state is a product of one local state per strip. -/
theorem exists_stripProductState_of_circuit {n : ℕ} (C : List (List (Gate n)))
    (hC : ∀ L ∈ C, ∀ g ∈ L, ∃ j : ℕ, WithinStrip j g) :
    ∃ Φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ,
      applyCircuit C (allZeroState n) = familyProductState (stripFamily n) Φ := by
  classical
  -- the existential over strips is an existential over the strip family
  have hfam : ∀ L ∈ C, ∀ g ∈ L, ∃ A : ↥(stripFamily n), GateWithin (A : Finset (Fin n)) g := by
    intro L hL g hg
    obtain ⟨j, hj⟩ := hC L hL g hg
    obtain ⟨q, hq⟩ := gateSupport_nonempty g
    have hqj : q.val / 2 = j := mem_stripRows.mp (hj hq)
    exact ⟨⟨stripRows n j,
      mem_stripFamily.mpr ⟨j, mem_stripIndexSet.mpr ⟨q, hqj⟩, rfl⟩⟩, hj⟩
  obtain ⟨φ, hφ⟩ := exists_blockProduct_applyCircuit
    (P := stripFamily n) stripFamily_pairwiseDisjoint
    (fun A : ↥(stripFamily n) => allZeroFactor (A : Finset (Fin n))) C hfam
  refine ⟨fun A a => if h : A ∈ stripFamily n then φ ⟨A, h⟩ a else 0, ?_⟩
  rw [blockState_allZero stripFamily_biUnion, hφ]
  exact (familyProductState_dite_eq_blockProduct (stripFamily n) φ).symm

end

end QuantumComplexityTheory.Shallow2DBoundary
