import QuantumComplexityTheory.Shallow2DBoundary.GraphStabilizerClassify

/-!

# shallow-2d formalization: Pauli strings outside the stabilizer group have zero expectation

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It closes the implication that
`GraphPauliAnticommute.lean` and `GraphStabilizerClassify.lean` deliberately left open,
in opposite directions:

* `GraphPauliAnticommute.lean` proved *anticommute with a stabiliser `⟹` expectation zero*
  but did **not** prove the converse "not a stabiliser `⟹` expectation zero";
* `GraphStabilizerClassify.lean` proved *commuting with every generator `⟹` generator
  product* but did **not** turn that into a statement about Pauli expectations.

Composing the two gives the missing direction:

* §1 the predicate `InStabilizerGroup G P`: the action of `P` is the action of the
  generator product over its own `X` part, up to a sign `c = ±1`.  This is the
  operator-level reading of "`P` belongs to the stabilizer group (up to phase)" that the
  string-level classification hands over: `P` is in the group when
  `pauliApply P = c • pauliApply (stabilizerPauliProd G P.xset)`.  The section also
  records that the trivial string and every generator product are in the group
  (`inStabilizerGroup_one`, `inStabilizerGroup_stabilizerPauliProd`), that commuting with
  every generator puts `P` in the group (`inStabilizerGroup_of_commute_all`), and that a
  group element stabilises the graph state up to phase
  (`isStabilizerUpToPhase_of_inStabilizerGroup`), which is the direction the expectation
  corollaries consume;
* §2 `exists_anticommute_stabilizerGen_of_not_inStabilizerGroup`: a Pauli string **outside**
  the stabilizer group anticommutes with at least one generator.  The proof is the
  contrapositive of §1: if no generator anticommutes with `P`, then `P` commutes with all
  of them (`not_commute_iff_anticommute`), so the classification
  `eq_stabilizerPauliProd_of_commute_all` identifies `P` with the generator product over
  its own `X` part, which is precisely membership in the group (with `c = 1`);
* §3 `pauliExpectation_eq_zero_of_not_inStabilizerGroup`: the expectation of a
  non-stabilizer in the graph state vanishes, by §2 together with the generator form
  `pauliExpectation_eq_zero_of_anticommute_stabilizerGen` of the anticommutation layer.
  The single hypothesis `IsSimpleGraphAt G i` per vertex is again only needed to read the
  generator string as the operator fixing the state;
* §4 the **dichotomy**: under `∀ i, IsSimpleGraphAt G i`,
  `⟨G| P |G⟩ = 0 ↔ P ∉ InStabilizerGroup G P`, and a group element has expectation
  `±1` (`pauliExpectation_eq_pm_one_of_inStabilizerGroup`).  Both directions are already
  available (§3 and `pauliExpectation_eq_pm_one_of_stabilizer`), so this section is a
  packaging of the two halves;
* §5 sanity checks on the single-edge graph: the string `X₀`, which is not a stabilizer
  there, is proved outside the group, the classification route reproduces the known
  vanishing expectation `pauliExpectation_singleEdgeGraph_X_zero`, and the witness
  generator is `1`.

**Scope.**  This is the **classification of zero-expectation Pauli strings** only: "inside
the stabilizer group up to phase `⟺` expectation `±1`" and "outside it `⟺` expectation
`0`", at the level of Pauli strings and their action.  It does **not** define the
stabilizer group as a Lean `Subgroup` (no closure laws, no independence, no group order),
does **not** treat the minimum weight of a stabilizer element, `t_×` or any threshold,
does **not** treat the Pauli-frame / Clifford-conjugation form of `P9.116`, and does
**not** claim any of `P9.116`, `P9.117`, `P9.118`, `P9.141`.  In particular it is not the
whole equality of `P9.116`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. Membership in the stabilizer group, up to phase -/

/-- **`P` belongs to the stabilizer group (up to phase)**: its action is the action of the
generator product over its own `X` part, times a sign `c = ±1`.

This is the operator-level form of membership that `GraphStabilizerClassify.lean` reaches
after the string-level classification: there `P` commuting with every generator is
identified with the string `stabilizerPauliProd G P.xset`, here only the induced action is
compared, with the global sign kept as an explicit `c` because a Pauli string carries no
global phase. -/
def InStabilizerGroup {n : ℕ} (G : Finset (Fin n × Fin n)) (P : PauliString n) : Prop :=
  ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
    pauliApply P = c • pauliApply (stabilizerPauliProd G P.xset)

/-- The predicate unfolds definitionally. -/
theorem inStabilizerGroup_iff {n : ℕ} (G : Finset (Fin n × Fin n)) (P : PauliString n) :
    InStabilizerGroup G P ↔
      ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
        pauliApply P = c • pauliApply (stabilizerPauliProd G P.xset) :=
  Iff.rfl

/-- **The trivial Pauli string belongs to every stabilizer group.**  Its `X` part is empty,
so the corresponding generator product is the empty product `1`, and both sides act as the
identity with `c = 1`. -/
theorem inStabilizerGroup_one {n : ℕ} (G : Finset (Fin n × Fin n)) :
    InStabilizerGroup G (1 : PauliString n) := by
  refine ⟨1, Or.inl rfl, ?_⟩
  rw [one_xset, stabilizerPauliProd_empty, one_smul]

/-- **Every generator product belongs to the stabilizer group.**  The `X` part of
`stabilizerPauliProd G T` is `T` (`stabilizerPauliProd_xset`), so the product over its own
`X` part is itself, and `c = 1` works. -/
theorem inStabilizerGroup_stabilizerPauliProd {n : ℕ} (G : Finset (Fin n × Fin n))
    (T : Finset (Fin n)) : InStabilizerGroup G (stabilizerPauliProd G T) := by
  refine ⟨1, Or.inl rfl, ?_⟩
  rw [stabilizerPauliProd_xset, one_smul]

/-- **Commuting with every generator puts `P` in the stabilizer group.**  This is
`exists_phase_of_commute_all` rewritten as the membership predicate; since the string-level
classification produces the exact equality `P = stabilizerPauliProd G P.xset`, the sign is
`c = 1`. -/
theorem inStabilizerGroup_of_commute_all {n : ℕ} (G : Finset (Fin n × Fin n))
    (P : PauliString n) (h : ∀ i, Commute P (stabilizerPauli G i)) :
    InStabilizerGroup G P := by
  refine ⟨1, Or.inl rfl, ?_⟩
  conv_lhs => rw [eq_stabilizerPauliProd_of_commute_all G P h]
  rw [one_smul]

/-- **A group element stabilises the graph state up to phase.**  `P` acts as `c` times the
generator product over its `X` part, that product stabilises up to a sign `d`
(`isStabilizerUpToPhase_stabilizerPauliProd`), and the product `c * d` of two signs is
again `±1`.  This is the only place where the graph simplicity hypothesis enters §1. -/
theorem isStabilizerUpToPhase_of_inStabilizerGroup {n : ℕ}
    (G : Finset (Fin n × Fin n)) {P : PauliString n}
    (hsimple : ∀ i, IsSimpleGraphAt G i) (h : InStabilizerGroup G P) :
    IsStabilizerUpToPhase G P := by
  obtain ⟨c, hc, hcapp⟩ := h
  obtain ⟨d, hd, hdapp⟩ :=
    isStabilizerUpToPhase_stabilizerPauliProd G P.xset (fun i _ => hsimple i)
  refine ⟨c * d, mul_eq_one_or_neg_one hc hd, ?_⟩
  calc pauliApply P (graphState G)
      = c • pauliApply (stabilizerPauliProd G P.xset) (graphState G) := by
        rw [hcapp]
        rfl
    _ = c • (d • graphState G) := by rw [hdapp]
    _ = (c * d) • graphState G := smul_smul c d (graphState G)

/-! ## 2. A non-stabilizer anticommutes with some generator -/

/-- **Outside the stabilizer group means anticommuting with some generator.**  The proof is
the contrapositive of §1: if no generator anticommutes with `P`, then by
`not_commute_iff_anticommute` every generator commutes with `P`, the classification
`eq_stabilizerPauliProd_of_commute_all` identifies `P` with the generator product over its
`X` part, and `inStabilizerGroup_of_commute_all` puts it back in the group.

The hypothesis `IsSimpleGraphAt` that the task draft attached to this step is not needed:
neither the commutation criterion nor the string-level classification looks at the graph
state, only at the `X` and `Z` parts of the strings.  It reappears in §3, where the
generator string has to be read as an operator on `graphState G`. -/
theorem exists_anticommute_stabilizerGen_of_not_inStabilizerGroup {n : ℕ}
    (G : Finset (Fin n × Fin n)) (P : PauliString n)
    (hP : ¬ InStabilizerGroup G P) :
    ∃ i, Anticommute P (stabilizerPauli G i) := by
  by_contra h
  refine hP (inStabilizerGroup_of_commute_all G P (fun i => ?_))
  by_contra hcomm
  exact h ⟨i, (not_commute_iff_anticommute P (stabilizerPauli G i)).mp hcomm⟩

/-- **The same statement in the "no anticommuting generator" form**: a string that
anticommutes with no generator is in the stabilizer group.  This is the contrapositive
reading of §2 and makes the equivalence of the two formulations explicit. -/
theorem inStabilizerGroup_of_forall_not_anticommute {n : ℕ}
    (G : Finset (Fin n × Fin n)) (P : PauliString n)
    (h : ∀ i, ¬ Anticommute P (stabilizerPauli G i)) : InStabilizerGroup G P := by
  refine inStabilizerGroup_of_commute_all G P (fun i => ?_)
  by_contra hcomm
  exact h i ((not_commute_iff_anticommute P (stabilizerPauli G i)).mp hcomm)

/-! ## 3. The expectation of a non-stabilizer vanishes -/

/-- **A Pauli string outside the stabilizer group has zero expectation in the graph
state.**  §2 supplies a generator that anticommutes with `P`, and
`pauliExpectation_eq_zero_of_anticommute_stabilizerGen` turns that into a vanishing
expectation.  The hypotheses are exactly those needed to read the generator as the
operator fixing the state (`IsSimpleGraphAt G i` for every `i`); no Hermitian hypothesis is
required, by the inner-product route of `GraphPauliAnticommute.lean`. -/
theorem pauliExpectation_eq_zero_of_not_inStabilizerGroup {n : ℕ}
    (G : Finset (Fin n × Fin n)) (P : PauliString n)
    (hsimple : ∀ i, IsSimpleGraphAt G i) (hP : ¬ InStabilizerGroup G P) :
    pauliExpectation (graphState G) P = 0 := by
  obtain ⟨i, hanti⟩ := exists_anticommute_stabilizerGen_of_not_inStabilizerGroup G P hP
  exact pauliExpectation_eq_zero_of_anticommute_stabilizerGen G i (hsimple i) hanti

/-! ## 4. The dichotomy: group elements have expectation `±1`, the rest have `0` -/

/-- **A group element has expectation `±1`.**  It stabilises the graph state up to a sign
(§1) and a stabilising string has expectation equal to that sign
(`pauliExpectation_eq_pm_one_of_stabilizer`). -/
theorem pauliExpectation_eq_pm_one_of_inStabilizerGroup {n : ℕ}
    (G : Finset (Fin n × Fin n)) {P : PauliString n}
    (hsimple : ∀ i, IsSimpleGraphAt G i) (h : InStabilizerGroup G P) :
    pauliExpectation (graphState G) P = 1 ∨ pauliExpectation (graphState G) P = -1 :=
  pauliExpectation_eq_pm_one_of_stabilizer G
    (isStabilizerUpToPhase_of_inStabilizerGroup G hsimple h)

/-- **A Pauli string with nonzero expectation is in the stabilizer group.**  Read off the
`±1` form of §4 in the contrapositive: the expectation of a group element is `±1`, hence
never `0`. -/
theorem inStabilizerGroup_of_pauliExpectation_ne_zero {n : ℕ}
    (G : Finset (Fin n × Fin n)) {P : PauliString n}
    (hsimple : ∀ i, IsSimpleGraphAt G i)
    (h : pauliExpectation (graphState G) P ≠ 0) : InStabilizerGroup G P := by
  by_contra hP
  exact h (pauliExpectation_eq_zero_of_not_inStabilizerGroup G P hsimple hP)

/-- **The complete zero-expectation criterion**: under graph simplicity everywhere, a Pauli
string has vanishing expectation in the graph state **exactly** when it is outside the
stabilizer group.  The direction `expectation = 0 → ¬ InStabilizerGroup` uses the `±1`
expectation of group elements (equivalently `inStabilizerGroup_of_pauliExpectation_ne_zero`),
the other direction is §3. -/
theorem pauliExpectation_eq_zero_iff_not_inStabilizerGroup {n : ℕ}
    (G : Finset (Fin n × Fin n)) (P : PauliString n)
    (hsimple : ∀ i, IsSimpleGraphAt G i) :
    pauliExpectation (graphState G) P = 0 ↔ ¬ InStabilizerGroup G P := by
  constructor
  · intro hzero hin
    rcases pauliExpectation_eq_pm_one_of_inStabilizerGroup (P := P) G hsimple hin with h | h <;>
      rw [hzero] at h <;> norm_num at h
  · intro hP
    exact pauliExpectation_eq_zero_of_not_inStabilizerGroup G P hsimple hP

/-! ## 5. Concrete checks on the single-edge graph -/

/-- The single-edge graph is simple at every vertex. -/
lemma forall_isSimpleGraphAt_singleEdgeGraph : ∀ i : Fin 2, IsSimpleGraphAt singleEdgeGraph i := by
  intro i
  fin_cases i
  · exact isSimpleGraphAt_singleEdgeGraph_zero
  · exact isSimpleGraphAt_singleEdgeGraph_one

/-- **`X₀` is not in the stabilizer group of the single-edge graph.**  Its expectation in
the graph state is `0` (`pauliExpectation_singleEdgeGraph_X_zero`), whereas a group element
has expectation `±1` (§4). -/
theorem not_inStabilizerGroup_singleEdgeGraph_X_zero :
    ¬ InStabilizerGroup singleEdgeGraph (⟨{0}, ∅⟩ : PauliString 2) := by
  intro h
  rcases pauliExpectation_eq_pm_one_of_inStabilizerGroup (P := (⟨{0}, ∅⟩ : PauliString 2))
    singleEdgeGraph forall_isSimpleGraphAt_singleEdgeGraph h with h' | h' <;>
    rw [pauliExpectation_singleEdgeGraph_X_zero] at h' <;> norm_num at h'

/-- **A witness generator for `X₀` exists**: by §2 some generator anticommutes with it.  The
concrete witness at vertex `1` is already available as
`anticommute_singleEdgeGraph_X_zero_stabilizerPauli_one`; this theorem only records the
existential form produced by the classification route. -/
theorem exists_anticommute_singleEdgeGraph_X_zero :
    ∃ i : Fin 2, Anticommute (⟨{0}, ∅⟩ : PauliString 2) (stabilizerPauli singleEdgeGraph i) :=
  exists_anticommute_stabilizerGen_of_not_inStabilizerGroup singleEdgeGraph _
    not_inStabilizerGroup_singleEdgeGraph_X_zero

/-- **The classification route reproduces the known vanishing expectation.**  The same
statement as `pauliExpectation_singleEdgeGraph_X_zero`, but derived from the
non-membership in the stabilizer group rather than from a concrete anticommuting pair;
since it goes through a different argument, it also checks that the two routes agree. -/
theorem pauliExpectation_singleEdgeGraph_X_zero_of_not_inStabilizerGroup :
    pauliExpectation (graphState singleEdgeGraph) (⟨{0}, ∅⟩ : PauliString 2) = 0 :=
  pauliExpectation_eq_zero_of_not_inStabilizerGroup singleEdgeGraph
    (⟨{0}, ∅⟩ : PauliString 2) forall_isSimpleGraphAt_singleEdgeGraph
    not_inStabilizerGroup_singleEdgeGraph_X_zero

/-- **A generator product is in the stabilizer group and has expectation `±1`**, the
two-sided sanity check of §4 on the concrete single-edge graph: the product over the full
vertex set `{0, 1}` is the string `X₀Z₁ · Z₀X₁`, and its expectation is the sign of its
action. -/
theorem pauliExpectation_singleEdgeGraph_pair_pm_one :
    pauliExpectation (graphState singleEdgeGraph)
        (stabilizerPauliProd singleEdgeGraph {0, 1}) = 1 ∨
      pauliExpectation (graphState singleEdgeGraph)
        (stabilizerPauliProd singleEdgeGraph {0, 1}) = -1 :=
  pauliExpectation_eq_pm_one_of_inStabilizerGroup singleEdgeGraph
    forall_isSimpleGraphAt_singleEdgeGraph
    (inStabilizerGroup_stabilizerPauliProd singleEdgeGraph {0, 1})

end

end QuantumComplexityTheory.Shallow2DBoundary
