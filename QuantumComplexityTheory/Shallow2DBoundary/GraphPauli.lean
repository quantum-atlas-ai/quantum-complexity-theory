import QuantumComplexityTheory.Shallow2DBoundary.GraphStabilizerGroup

/-!

# shallow-2d formalization: Pauli strings, their action, weight and graph-state
# expectation

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It packages the computational-basis Pauli actions of
`GraphStabilizer.lean` into a single Pauli string, and records the expectation of the
graph-state stabilizer generator `X_i ∏_{j ∈ N_G(i)} Z_j` in the graph state.

* §1 the Pauli string `PauliString n` (`xset`, `zset`), its action `pauliApply`
  (flip the `X` bits, then multiply the amplitude by the `Z` sign), the induced bit
  flip `pauliFlip`, and the weight `pauliWeight`;
* §2 the stabilizer generator as a Pauli string, `stabilizerPauli G i`, and the
  identification `stabilizerGen_eq_pauliApply` (pointwise and as an equality of
  states).  The identification assumes that `G` looks like a simple graph *at* `i`
  (`IsSimpleGraphAt G i`): no self-loop at `i` and at most one stored edge joining
  `i` to any other vertex;
* §3 the expectation `pauliExpectation ψ P = ∑ x, conj (ψ x) * pauliApply P ψ x`,
  the general lemma `pauliExpectation_eq_one_of_fixes` that a normalised state fixed
  by `P` has expectation `1`, and the main result
  `pauliExpectation_stabilizerGen_graphState`:
  `⟨G| X_i ∏_{j ∈ N_G(i)} Z_j |G⟩ = 1`.

Boundary: this is a single-generator layer only.  It does **not** define the
stabilizer *group*, does not prove that generators of different vertices commute,
does not treat the minimum weight of a stabilizer element or `t_×`, and it does not
claim any of `P9.116`, `P9.117`, `P9.118`, `P9.141`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped Matrix

/-! ## 1. Pauli strings -/

/-- A computational-basis Pauli string on `n` qubits: `xset` carries the `X` factors and
`zset` the `Z` factors.  No global `±1` or `±i` scalar is stored, and factors on the
same qubit are not normalised (a qubit may belong to both sets). -/
structure PauliString (n : ℕ) where
  xset : Finset (Fin n)
  zset : Finset (Fin n)

/-- The bit flip induced by the `X` part of a Pauli string. -/
def pauliFlip {n : ℕ} (P : PauliString n) (x : BitString n) : BitString n :=
  fun i => if i ∈ P.xset then !(x i) else x i

/-- The `X` part flips every bit of `xset`. -/
lemma pauliFlip_of_mem {n : ℕ} (P : PauliString n) (x : BitString n) {i : Fin n}
    (h : i ∈ P.xset) : pauliFlip P x i = !(x i) := by
  simp [pauliFlip, h]

/-- The `X` part leaves every other bit untouched. -/
lemma pauliFlip_of_not_mem {n : ℕ} (P : PauliString n) (x : BitString n) {i : Fin n}
    (h : i ∉ P.xset) : pauliFlip P x i = x i := by
  simp [pauliFlip, h]

/-- The `X` part of a Pauli string flips all its bits at once. -/
lemma pauliFlip_self {n : ℕ} (P : PauliString n) (x : BitString n) :
    pauliFlip P (pauliFlip P x) = x := by
  funext i
  by_cases h : i ∈ P.xset <;> simp [pauliFlip, h]

/-- A Pauli string whose `X` set is the singleton `{i}` acts by `flipBit i`. -/
lemma pauliFlip_of_xset_eq_singleton {n : ℕ} (P : PauliString n) (i : Fin n)
    (hP : P.xset = {i}) (x : BitString n) : pauliFlip P x = flipBit i x := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [pauliFlip_of_mem _ _ (by rw [hP]; simp), flipBit_apply]
  · have hmem : j ∉ P.xset := by rw [hP]; simpa using hj
    rw [pauliFlip_of_not_mem _ _ hmem]
    exact (flipBit_apply_of_ne hj x).symm

/-- **The action of a Pauli string on a state.**  First the `Z` factors multiply the
amplitude by `(-1)^{|zset ∩ {x = 1}|}`; then the `X` factors flip every bit of `xset`.
Equivalently, it is the multiplier form `(-1)^{z·x} |x ⊕ xset⟩` of a Pauli operator. -/
def pauliApply {n : ℕ} (P : PauliString n) (ψ : State n) : State n :=
  fun x => (-1 : ℂ) ^ (P.zset.filter (fun i => x i = true)).card * ψ (pauliFlip P x)

/-- The value of a Pauli string's action at a basis string. -/
lemma pauliApply_apply {n : ℕ} (P : PauliString n) (ψ : State n) (x : BitString n) :
    pauliApply P ψ x
      = (-1 : ℂ) ^ (P.zset.filter (fun i => x i = true)).card * ψ (pauliFlip P x) :=
  rfl

/-- The `X` part of the trivial Pauli string acts as the identity. -/
@[simp] lemma pauliFlip_empty {n : ℕ} (x : BitString n) :
    pauliFlip ({ xset := ∅, zset := ∅ } : PauliString n) x = x := by
  funext i
  simp [pauliFlip]

/-- The trivial Pauli string acts as the identity. -/
@[simp] lemma pauliApply_empty {n : ℕ} (ψ : State n) :
    pauliApply ({ xset := ∅, zset := ∅ } : PauliString n) ψ = ψ := by
  funext x
  simp [pauliApply]

/-- **The weight of a Pauli string**: the number of qubits carrying a nontrivial factor,
i.e. the cardinality of `xset ∪ zset`. -/
def pauliWeight {n : ℕ} (P : PauliString n) : ℕ := (P.xset ∪ P.zset).card

/-- The trivial Pauli string has weight zero. -/
@[simp] lemma pauliWeight_empty {n : ℕ} :
    pauliWeight ({ xset := ∅, zset := ∅ } : PauliString n) = 0 := by
  simp [pauliWeight]

/-- A product of basis signs over a finite set is `(-1)` to the number of `true` bits. -/
lemma prod_pauliSign {n : ℕ} (x : BitString n) (s : Finset (Fin n)) :
    ∏ j ∈ s, pauliSign (x j) = (-1 : ℂ) ^ (s.filter (fun j => x j = true)).card := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.filter_insert]
    by_cases h : x a = true
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp [h, ha]), pow_succ]
      simp [pauliSign, h]
    · rw [ite_eq_right h]
      simp [pauliSign, h]

/-! ## 2. The stabilizer generator as a Pauli string -/

/-- The far endpoint of an edge `e` as seen from `i`: the endpoint other than `i` when
`e` is incident to `i`, and the first endpoint otherwise. -/
def farEndpoint {n : ℕ} (i : Fin n) (e : Fin n × Fin n) : Fin n :=
  if e.1 = i then e.2 else e.1

/-- The far endpoint of an edge whose first endpoint is `i`. -/
lemma farEndpoint_of_left {n : ℕ} {i : Fin n} {e : Fin n × Fin n} (h : e.1 = i) :
    farEndpoint i e = e.2 := by
  simp [farEndpoint, h]

/-- The far endpoint of an edge whose second endpoint is `i`. -/
lemma farEndpoint_of_right {n : ℕ} {i : Fin n} {e : Fin n × Fin n} (h1 : e.1 ≠ i) :
    farEndpoint i e = e.1 := by
  simp [farEndpoint, h1]

/-- **`G` looks like a simple graph at `i`**: there is no self-loop at `i`, and any two
stored edges incident to `i` with the same far endpoint are the same edge.  For a simple
undirected graph stored once per edge this always holds; the condition is only imposed at
the vertex `i` whose generator is under consideration. -/
def IsSimpleGraphAt {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n) : Prop :=
  (i, i) ∉ G ∧
    ∀ e ∈ G, ∀ e' ∈ G, (e.1 = i ∨ e.2 = i) → (e'.1 = i ∨ e'.2 = i) →
      farEndpoint i e = farEndpoint i e' → e = e'

/-- **The stabilizer generator `X_i ∏_{j ∈ N_G(i)} Z_j` as a Pauli string**: `X` on `i`
and `Z` on the far endpoints of the edges incident to `i`. -/
def stabilizerPauli {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n) : PauliString n where
  xset := {i}
  zset := (G.filter (fun e : Fin n × Fin n => e.1 = i ∨ e.2 = i)).image (farEndpoint i)

/-- The `X` set of `stabilizerPauli G i` is the singleton `{i}`. -/
@[simp] lemma stabilizerPauli_xset {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n) :
    (stabilizerPauli G i).xset = {i} := rfl

/-- The `Z` set of `stabilizerPauli G i` is the far-endpoint image of the incident
edges. -/
@[simp] lemma stabilizerPauli_zset {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n) :
    (stabilizerPauli G i).zset
      = (G.filter (fun e : Fin n × Fin n => e.1 = i ∨ e.2 = i)).image (farEndpoint i) :=
  rfl

/-- The far-endpoint map is injective on the edges incident to `i` when `G` is simple at
`i`; this is the form needed to sum over distinct neighbours. -/
lemma farEndpoint_injOn {n : ℕ} {G : Finset (Fin n × Fin n)} {i : Fin n}
    (hG : IsSimpleGraphAt G i) :
    ∀ e ∈ G.filter (fun e : Fin n × Fin n => e.1 = i ∨ e.2 = i),
      ∀ e' ∈ G.filter (fun e : Fin n × Fin n => e.1 = i ∨ e.2 = i),
        farEndpoint i e = farEndpoint i e' → e = e' := by
  intro e he e' he' h
  exact hG.2 e (Finset.mem_filter.mp he).1 e' (Finset.mem_filter.mp he').1
    (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp he').2 h

/-- An incident edge of a set that is simple at `i` contributes `Z` on its far
endpoint. -/
lemma czFlipSign_eq_pauliSign_far {n : ℕ} {G : Finset (Fin n × Fin n)} {i : Fin n}
    (hloop : (i, i) ∉ G) {e : Fin n × Fin n} (he : e ∈ G)
    (hinc : e.1 = i ∨ e.2 = i) (x : BitString n) :
    czFlipSign e i x = pauliSign (x (farEndpoint i e)) := by
  obtain ⟨a, b⟩ := e
  rcases hinc with h1 | h2
  · have hb : b ≠ i := by
      intro hbi
      apply hloop
      have h : (a, b) = (i, i) := Prod.ext h1 hbi
      rwa [h] at he
    rw [czFlipSign_eq_of_left x h1 hb, farEndpoint_of_left h1]
  · have ha : a ≠ i := by
      intro hai
      apply hloop
      have h : (a, b) = (i, i) := Prod.ext hai h2
      rwa [h] at he
    rw [czFlipSign_eq_of_right x ha h2, farEndpoint_of_right ha]

/-- **The sign layer of the generator is the product of `Z` signs over the neighbours.**
This is the Pauli-string reading of `stabilizerSign`. -/
lemma stabilizerSign_eq_prod_pauliSign {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n)
    (hG : IsSimpleGraphAt G i) (x : BitString n) :
    stabilizerSign G i x = ∏ j ∈ (stabilizerPauli G i).zset, pauliSign (x j) := by
  unfold stabilizerSign
  rw [← Finset.prod_filter_mul_prod_filter_not (s := G)
    (p := fun e : Fin n × Fin n => e.1 = i ∨ e.2 = i)
    (f := fun e => czFlipSign e i x)]
  have hnot :
      (∏ e ∈ G.filter (fun e : Fin n × Fin n => ¬ (e.1 = i ∨ e.2 = i)),
        czFlipSign e i x) = 1 := by
    refine Finset.prod_eq_one (fun e he => ?_)
    rw [Finset.mem_filter] at he
    exact czFlipSign_eq_one x (by tauto) (by tauto)
  rw [hnot, mul_one]
  have hcongr :
      (∏ e ∈ G.filter (fun e : Fin n × Fin n => e.1 = i ∨ e.2 = i),
        czFlipSign e i x)
        = ∏ e ∈ G.filter (fun e : Fin n × Fin n => e.1 = i ∨ e.2 = i),
            pauliSign (x (farEndpoint i e)) := by
    refine Finset.prod_congr rfl (fun e he => ?_)
    rw [Finset.mem_filter] at he
    exact czFlipSign_eq_pauliSign_far hG.1 he.1 he.2 x
  rw [hcongr, stabilizerPauli_zset]
  exact (Finset.prod_image (s := G.filter (fun e : Fin n × Fin n => e.1 = i ∨ e.2 = i))
    (g := farEndpoint i) (f := fun j => pauliSign (x j)) (farEndpoint_injOn hG)).symm

/-- **The generator acts as the Pauli string `stabilizerPauli G i`**, pointwise. -/
theorem stabilizerGen_eq_pauliApply_apply {n : ℕ} (G : Finset (Fin n × Fin n))
    (i : Fin n) (hG : IsSimpleGraphAt G i) (ψ : State n) (x : BitString n) :
    stabilizerGen G i ψ x = pauliApply (stabilizerPauli G i) ψ x := by
  rw [stabilizerGen_apply, pauliApply_apply, stabilizerSign_eq_prod_pauliSign G i hG x,
    prod_pauliSign, pauliFlip_of_xset_eq_singleton _ i (stabilizerPauli_xset G i) x]

/-- **The stabilizer generator equals the action of its Pauli string.** -/
theorem stabilizerGen_eq_pauliApply {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n)
    (hG : IsSimpleGraphAt G i) (ψ : State n) :
    stabilizerGen G i ψ = pauliApply (stabilizerPauli G i) ψ := by
  funext x
  exact stabilizerGen_eq_pauliApply_apply G i hG ψ x

/-! ## 3. Pauli expectation in a state -/

/-- **The expectation of a Pauli string** in the state `ψ`: the inner product
`⟨ψ| P |ψ⟩` written out in the computational basis. -/
def pauliExpectation {n : ℕ} (ψ : State n) (P : PauliString n) : ℂ :=
  ∑ x, star (ψ x) * pauliApply P ψ x

/-- The expectation is the matrix-element form of the `Basic.lean` dot product. -/
lemma pauliExpectation_eq_dotProduct {n : ℕ} (ψ : State n) (P : PauliString n) :
    pauliExpectation ψ P = star ψ ⬝ᵥ pauliApply P ψ :=
  rfl

/-- A normalised state fixed by the Pauli string has expectation `1`. -/
theorem pauliExpectation_eq_one_of_fixes {n : ℕ} (ψ : State n) (P : PauliString n)
    (hfix : ∀ x, pauliApply P ψ x = ψ x) (hnorm : normSq ψ = 1) :
    pauliExpectation ψ P = 1 := by
  have hpt : ∀ x, star (ψ x) * ψ x = (Complex.normSq (ψ x) : ℂ) := by
    intro x
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have hsum : (∑ x, (Complex.normSq (ψ x) : ℂ)) = 1 := by
    have h2 : ((∑ x, Complex.normSq (ψ x) : ℝ) : ℂ) = 1 := by
      rw [show (∑ x, Complex.normSq (ψ x)) = normSq ψ from rfl, hnorm]
      norm_num
    push_cast at h2
    exact h2
  unfold pauliExpectation
  calc ∑ x, star (ψ x) * pauliApply P ψ x
      = ∑ x, star (ψ x) * ψ x := Finset.sum_congr rfl (fun x _ => by rw [hfix x])
    _ = ∑ x, (Complex.normSq (ψ x) : ℂ) := Finset.sum_congr rfl (fun x _ => hpt x)
    _ = 1 := hsum

/-- **The expectation of a graph-state stabilizer generator is `1`.**  The generator
`X_i ∏_{j ∈ N_G(i)} Z_j` fixes `graphState G` (`stabilizerGen_graphState`), so its
expectation in the normalised graph state is `1`. -/
theorem pauliExpectation_stabilizerGen_graphState {n : ℕ}
    (G : Finset (Fin n × Fin n)) (i : Fin n) (hG : IsSimpleGraphAt G i) :
    pauliExpectation (graphState G) (stabilizerPauli G i) = 1 := by
  refine pauliExpectation_eq_one_of_fixes (graphState G) (stabilizerPauli G i) ?_
    (normSq_graphState G)
  intro x
  rw [← stabilizerGen_eq_pauliApply_apply G i hG]
  exact stabilizerGen_graphState_apply G i x

end

end QuantumComplexityTheory.Shallow2DBoundary
