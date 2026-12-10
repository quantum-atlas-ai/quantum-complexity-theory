import QuantumComplexityTheory.Shallow2DBoundary.GraphPauliExpectationClassify
import QuantumComplexityTheory.Shallow2DBoundary.GraphPauliWeight

/-!

# shallow-2d formalization: the support of a Pauli string and one-sided stabilizer predicates

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`), and in particular prepares the finite-minimum form of
`P31-6`: on a stabilizer state
`t_×(S) = min { wt(g) : g ∈ G ∖ 𝔄𝔅 }`, where `𝔄` is the subgroup of stabilizer elements
supported inside `S` and `𝔅` the subgroup supported inside the complement `Sᶜ`.

This module defines only the two set-level objects that such a minimum ranges over:

* §1 the **support** `pauliSupport P = P.xset ∪ P.zset` of a Pauli string, the identity
  `pauliWeight P = (pauliSupport P).card`, and the basic support calculus: the trivial
  string has empty support, a product is supported in the union of the supports of its
  two factors, containment of the `X` and `Z` parts implies containment of the supports,
  and empty support is equivalent to being the trivial string;
* §2 the **one-sided membership predicate** `InStabilizerGroupOn G S P`: `P` belongs to
  the stabilizer group up to phase (`InStabilizerGroup G P`) and its support is contained
  in `S`.  The trivial string belongs to every one-sided group, the predicate is monotone
  in the region `S`, and it is closed under `pauliMul` (under the hypothesis
  `∀ i, IsSimpleGraphAt G i`, which is what lets stabilizer membership be read as
  stabilisation of the graph state);
* §3 concrete checks on the single-edge graph, so that the predicate is visibly not
  vacuous.

**Boundary.**  This is a **support and predicate** layer only.  It does **not** define the
sets `𝔄`, `𝔅` as `Finset`s or `Subgroup`s, does **not** take a minimum of weights over
`G ∖ 𝔄𝔅`, does **not** state or prove any form of
`t_×(S) = min { wt(g) : g ∈ G ∖ 𝔄𝔅 }` (the `P31-6` equality), does **not** treat
Lemma 1 / Lemma 2 of the source note, and does **not** claim any of `P9.116`, `P9.117`,
`P9.118`, `P9.141`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. The support of a Pauli string -/

/-- **The support of a Pauli string**: the qubits carrying a nontrivial factor, i.e. the
union of the `X` part and the `Z` part.  A qubit may belong to both parts; the union
counts it once, which is exactly what the weight counts. -/
def pauliSupport {n : ℕ} (P : PauliString n) : Finset (Fin n) :=
  P.xset ∪ P.zset

/-- A qubit belongs to the support exactly when it carries an `X` or a `Z` factor. -/
@[simp] lemma mem_pauliSupport {n : ℕ} {P : PauliString n} {i : Fin n} :
    i ∈ pauliSupport P ↔ i ∈ P.xset ∨ i ∈ P.zset :=
  Finset.mem_union

/-- **The weight of a Pauli string is the cardinality of its support.**  This is the
definition of `pauliWeight` read through `pauliSupport`, and it is what turns "minimum
weight" into "minimum support size". -/
theorem pauliWeight_eq_card_support {n : ℕ} (P : PauliString n) :
    pauliWeight P = (pauliSupport P).card := rfl

/-- The trivial Pauli string has empty support. -/
@[simp] lemma pauliSupport_one {n : ℕ} : pauliSupport (1 : PauliString n) = ∅ := by
  simp [pauliSupport]

/-- A pure `Z` string is supported exactly on its `Z` set. -/
@[simp] lemma pauliSupport_zPauli {n : ℕ} (S : Finset (Fin n)) :
    pauliSupport (zPauli S) = S := by
  simp [pauliSupport]

/-- **The support of a stabilizer generator** is its own vertex together with its
neighbours: `supp (X_i ∏_{j ∈ N_G(i)} Z_j) = {i} ∪ N_G(i)`. -/
lemma pauliSupport_stabilizerPauli {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n) :
    pauliSupport (stabilizerPauli G i) = insert i (neighborSet G i) := by
  rw [pauliSupport, stabilizerPauli_xset, stabilizerPauli_zset_eq_neighborSet,
    Finset.singleton_union]

/-- **Containment is checked on the two parts**: a support is contained in `S` exactly
when both the `X` part and the `Z` part are. -/
lemma pauliSupport_subset_iff {n : ℕ} {P : PauliString n} {S : Finset (Fin n)} :
    pauliSupport P ⊆ S ↔ P.xset ⊆ S ∧ P.zset ⊆ S := by
  rw [pauliSupport, Finset.union_subset_iff]

/-- **Monotonicity of the support** in the two parts of a Pauli string: if both the `X`
part and the `Z` part of `P` are contained in those of `Q`, then the support of `P` is
contained in the support of `Q`. -/
lemma pauliSupport_subset_of_xset_subset_of_zset_subset {n : ℕ} {P Q : PauliString n}
    (hx : P.xset ⊆ Q.xset) (hz : P.zset ⊆ Q.zset) :
    pauliSupport P ⊆ pauliSupport Q := by
  intro i hi
  rw [mem_pauliSupport] at hi ⊢
  rcases hi with hi | hi
  · exact Or.inl (hx hi)
  · exact Or.inr (hz hi)

/-- **A product is supported in the union of the supports of its factors.**  Each part of
`pauliMul P Q` is a symmetric difference, hence a subset of the union of the two
corresponding parts. -/
lemma pauliSupport_pauliMul_subset {n : ℕ} (P Q : PauliString n) :
    pauliSupport (pauliMul P Q) ⊆ pauliSupport P ∪ pauliSupport Q := by
  intro i hi
  simp only [pauliSupport, pauliMul_xset, pauliMul_zset, Finset.mem_union,
    Finset.mem_symmDiff] at hi ⊢
  tauto

/-- **A product stays inside a region that contains both factor supports.**  This is the
support form of "the product of two elements of a one-sided stabilizer group stays on
that side". -/
lemma pauliSupport_pauliMul_subset_of_subset {n : ℕ} {P Q : PauliString n}
    {S : Finset (Fin n)} (hP : pauliSupport P ⊆ S) (hQ : pauliSupport Q ⊆ S) :
    pauliSupport (pauliMul P Q) ⊆ S :=
  (pauliSupport_pauliMul_subset P Q).trans (Finset.union_subset hP hQ)

/-- **Empty support means the trivial string.**  A Pauli string carries no factor exactly
when it is the unit string, so the minimum over nonzero stabilizer elements can be read as
a minimum over strings with nonempty support. -/
lemma pauliSupport_eq_empty_iff {n : ℕ} {P : PauliString n} :
    pauliSupport P = ∅ ↔ P = 1 := by
  constructor
  · intro h
    have hx : P.xset = ∅ :=
      Finset.subset_empty.mp (by rw [← h]; exact Finset.subset_union_left)
    have hz : P.zset = ∅ :=
      Finset.subset_empty.mp (by rw [← h]; exact Finset.subset_union_right)
    obtain ⟨px, pz⟩ := P
    have hx' : px = ∅ := hx
    have hz' : pz = ∅ := hz
    rw [hx', hz']
    rfl
  · intro h
    rw [h]
    exact pauliSupport_one

/-! ## 2. One-sided membership in the stabilizer group -/

/-- **Membership in the stabilizer group on a support region `S`**: `P` belongs to the
stabilizer group up to phase (`InStabilizerGroup G P`, the operator-level predicate of
`GraphPauliExpectationClassify.lean`) and its support is contained in `S`.

This is the `𝔄`-side predicate of `P31-6` at the level of individual elements: the
elements satisfying it for a given `S` are the candidates for the subgroup `𝔄` of
stabilizer elements supported inside `S`.  The predicate itself is deliberately not a
`Subgroup`: the group structure is only recorded through the closure lemmas below. -/
def InStabilizerGroupOn {n : ℕ} (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (P : PauliString n) : Prop :=
  InStabilizerGroup G P ∧ pauliSupport P ⊆ S

/-- The one-sided predicate unfolds definitionally. -/
theorem inStabilizerGroupOn_iff {n : ℕ} (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) (P : PauliString n) :
    InStabilizerGroupOn G S P ↔ InStabilizerGroup G P ∧ pauliSupport P ⊆ S :=
  Iff.rfl

/-- **The trivial string lies in every one-sided stabilizer group.**  It is in the
stabilizer group (`inStabilizerGroup_one`) and has empty support. -/
lemma InStabilizerGroupOn.one {n : ℕ} (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) : InStabilizerGroupOn G S (1 : PauliString n) :=
  ⟨inStabilizerGroup_one G, by rw [pauliSupport_one]; exact Finset.empty_subset S⟩

/-- **Monotonicity in the region**: a stabilizer element supported inside `S` is also
supported inside any larger region `T`. -/
lemma InStabilizerGroupOn.mono {n : ℕ} {G : Finset (Fin n × Fin n)}
    {S T : Finset (Fin n)} {P : PauliString n} (hST : S ⊆ T)
    (h : InStabilizerGroupOn G S P) : InStabilizerGroupOn G T P :=
  ⟨h.1, h.2.trans hST⟩

/-- **Stabilising up to phase puts a string in the stabilizer group**, under graph
simplicity everywhere.  This is the converse of
`isStabilizerUpToPhase_of_inStabilizerGroup` on the range that matters here: a string
stabilising the graph state up to a sign `c = ±1` has expectation `c ≠ 0`
(`pauliExpectation_eq_of_smul`), and a nonzero expectation forces membership
(`inStabilizerGroup_of_pauliExpectation_ne_zero`). -/
theorem inStabilizerGroup_of_isStabilizerUpToPhase {n : ℕ}
    (G : Finset (Fin n × Fin n)) {P : PauliString n}
    (hsimple : ∀ i, IsSimpleGraphAt G i) (h : IsStabilizerUpToPhase G P) :
    InStabilizerGroup G P := by
  refine inStabilizerGroup_of_pauliExpectation_ne_zero G hsimple ?_
  obtain ⟨c, hc, hcapp⟩ := h
  rw [pauliExpectation_eq_of_smul (graphState G) P hcapp (normSq_graphState G)]
  rcases hc with rfl | rfl <;> norm_num

/-- **The one-sided predicate is closed under `pauliMul`.**  Both factors stabilise the
graph state up to phase (the first component, read through
`isStabilizerUpToPhase_of_inStabilizerGroup`), the up-to-phase predicate is closed under
products (`isStabilizerUpToPhase_pauliMul`), and the product is put back into the
stabilizer group by `inStabilizerGroup_of_isStabilizerUpToPhase`.  The support condition is
`pauliSupport_pauliMul_subset_of_subset`.

The hypothesis `hsimple : ∀ i, IsSimpleGraphAt G i` enters only through the passage
between stabilizer membership and stabilisation of `graphState G`; the support part needs
no hypothesis on `G`. -/
theorem InStabilizerGroupOn.mul {n : ℕ} {G : Finset (Fin n × Fin n)}
    {S : Finset (Fin n)} {P Q : PauliString n}
    (hsimple : ∀ i, IsSimpleGraphAt G i)
    (hP : InStabilizerGroupOn G S P) (hQ : InStabilizerGroupOn G S Q) :
    InStabilizerGroupOn G S (pauliMul P Q) := by
  refine ⟨?_, pauliSupport_pauliMul_subset_of_subset hP.2 hQ.2⟩
  exact inStabilizerGroup_of_isStabilizerUpToPhase G hsimple
    (isStabilizerUpToPhase_pauliMul G
      (isStabilizerUpToPhase_of_inStabilizerGroup G hsimple hP.1)
      (isStabilizerUpToPhase_of_inStabilizerGroup G hsimple hQ.1))

/-- **A one-sided group element stabilises the graph state up to phase.**  This is just
the first component read through `isStabilizerUpToPhase_of_inStabilizerGroup`; it records
the semantic content that the minimum of `P31-6` ranges over stabilizer elements. -/
theorem isStabilizerUpToPhase_of_inStabilizerGroupOn {n : ℕ}
    (G : Finset (Fin n × Fin n)) {S : Finset (Fin n)} {P : PauliString n}
    (hsimple : ∀ i, IsSimpleGraphAt G i) (h : InStabilizerGroupOn G S P) :
    IsStabilizerUpToPhase G P :=
  isStabilizerUpToPhase_of_inStabilizerGroup G hsimple h.1

/-! ## 3. Concrete checks on the single-edge graph -/

/-- **The support of the first generator of the single-edge graph** is the full vertex
set: `X₀Z₁` carries a factor on both qubits. -/
theorem pauliSupport_stabilizerPauli_singleEdgeGraph_zero :
    pauliSupport (stabilizerPauli singleEdgeGraph 0) = {0, 1} := by
  rw [pauliSupport_stabilizerPauli]
  decide

/-- **A one-sided group element exists**: the first generator of the single-edge graph is
supported on the full vertex set `{0, 1}`. -/
theorem inStabilizerGroupOn_singleEdgeGraph_zero :
    InStabilizerGroupOn singleEdgeGraph {0, 1} (stabilizerPauli singleEdgeGraph 0) := by
  refine ⟨?_, ?_⟩
  · simpa using inStabilizerGroup_stabilizerPauliProd singleEdgeGraph ({0} : Finset (Fin 2))
  · rw [pauliSupport_stabilizerPauli_singleEdgeGraph_zero]

/-- **The one-sided condition is not vacuous**: the first generator of the single-edge
graph is *not* supported inside `{0}`, because it also carries `Z` on vertex `1`. -/
theorem not_inStabilizerGroupOn_singleEdgeGraph_zero :
    ¬ InStabilizerGroupOn singleEdgeGraph {0} (stabilizerPauli singleEdgeGraph 0) := by
  intro h
  have hmem : (1 : Fin 2) ∈ pauliSupport (stabilizerPauli singleEdgeGraph 0) := by
    rw [pauliSupport_stabilizerPauli_singleEdgeGraph_zero]
    simp
  exact absurd (h.2 hmem) (by simp)

/-- **Enlarging the region keeps the generator**: the same element belongs to the
one-sided group of the full vertex set by monotonicity, a sanity check on
`InStabilizerGroupOn.mono`. -/
theorem inStabilizerGroupOn_singleEdgeGraph_zero_univ :
    InStabilizerGroupOn singleEdgeGraph (Finset.univ : Finset (Fin 2))
      (stabilizerPauli singleEdgeGraph 0) :=
  InStabilizerGroupOn.mono (Finset.subset_univ _) inStabilizerGroupOn_singleEdgeGraph_zero

end

end QuantumComplexityTheory.Shallow2DBoundary
