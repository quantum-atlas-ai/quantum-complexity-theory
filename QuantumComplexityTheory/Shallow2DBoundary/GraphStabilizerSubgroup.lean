import QuantumComplexityTheory.Shallow2DBoundary.GraphPauliProd

/-!

# shallow-2d formalization: the stabilisation predicate and its behaviour under
# `pauliMul`

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `GraphPauli.lean` (`pauliApply`) and
`GraphPauliProd.lean` (`pauliMul`, `pauliPhase`, `pauliApply_mul`), and studies the
**semantic** predicate "the Pauli string `P` fixes the graph state of `G`".

* §1 the predicate `IsStabilizer G P := pauliApply P (graphState G) = graphState G`;
  the trivial string fixes every graph state (`isStabilizer_one`) and every generator
  fixes its own vertex (`isStabilizer_stabilizerPauli`, under `IsSimpleGraphAt G i`,
  which the translation `stabilizerGen_eq_pauliApply` needs);
* §2 the product rule `pauliApply_pauliMul_eq_phase_smul`: if `P` and `Q` both fix the
  state then the *product string* `pauliMul P Q` fixes it **up to the composite phase**
  `pauliPhase P Q`.  The phase is `±1` and can be cancelled, but cancelling does not
  delete it: the product string acts as `pauliPhase P Q • graphState G`, not as
  `graphState G`;
* §3 consequently the predicate is **not** closed under `pauliMul`.  The exact statement
  is `isStabilizer_pauliMul_iff : IsStabilizer G (pauliMul P Q) ↔ pauliPhase P Q = 1`
  whenever `P` and `Q` stabilise, with the sufficient condition
  `isStabilizer_pauliMul_of_phase` (and its corollary `..._of_disjoint`) and the
  unconditional `isStabilizer_pauliMul_self` (the string square is the trivial string);
* §4 an explicit two-qubit graph state with two stabilising generators whose product
  string has phase `-1`, so it does not stabilise (`not_closed_counterexample`);
* §5 the up-to-phase predicate `IsStabilizerUpToPhase`, which **is** closed under
  `pauliMul` (`isStabilizerUpToPhase_pauliMul`), the commutation-up-to-phase identity
  `pauliApply_comm_phase`, and its consequence for two stabilising strings
  `pauliPhase P Q * pauliPhase Q P = 1` (`pauliPhase_mul_comm_of_isStabilizer`): two
  stabilising generators commute as operators, even though their product string may pick
  up a sign.

**Scope.**  This is the closure of a *predicate*, not the Lean `Subgroup` structure: no
`Subgroup`, no independent generators, no group order, no minimum-weight theory.  The
minimum weight of a stabilizer element and `t_×` are not treated, and nothing here is
claimed as `P9.116`, `P9.117`, `P9.118` or `P9.141`.

**Sign caveat (important).**  `IsStabilizer` is exact equality of states, while
`pauliMul` forgets global phase: `pauliMul P Q` is the operator product `P · Q` up to a
sign.  Hence "closed under multiplication" cannot hold exactly for `IsStabilizer`; it
holds for the up-to-phase predicate, or for pairs whose composite phase is `+1`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. The stabilisation predicate -/

/-- **The stabilisation predicate**: the Pauli string `P` fixes the graph state of the
edge set `G`.  This is a semantic definition — it speaks about the state, not about a
list of generators or a generated group. -/
def IsStabilizer {n : ℕ} (G : Finset (Fin n × Fin n)) (P : PauliString n) : Prop :=
  pauliApply P (graphState G) = graphState G

/-- The predicate unfolds definitionally. -/
lemma isStabilizer_iff {n : ℕ} (G : Finset (Fin n × Fin n)) (P : PauliString n) :
    IsStabilizer G P ↔ pauliApply P (graphState G) = graphState G :=
  Iff.rfl

/-- **The trivial Pauli string stabilises every graph state.** -/
lemma isStabilizer_one {n : ℕ} (G : Finset (Fin n × Fin n)) :
    IsStabilizer G ({ xset := ∅, zset := ∅ } : PauliString n) := by
  unfold IsStabilizer
  rw [pauliApply_empty]

/-- **Every generator stabilises its own graph state.**  This is
`stabilizerGen_graphState` transported across `stabilizerGen_eq_pauliApply`; the latter
needs `G` to look like a simple graph at `i` (`IsSimpleGraphAt G i`). -/
theorem isStabilizer_stabilizerPauli {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n)
    (hG : IsSimpleGraphAt G i) : IsStabilizer G (stabilizerPauli G i) := by
  unfold IsStabilizer
  rw [← stabilizerGen_eq_pauliApply G i hG]
  exact stabilizerGen_graphState G i

/-! ## 2. The composite phase of two stabilising strings -/

/-- **The composite phase is its own inverse**, because it is `±1`. -/
lemma pauliPhase_mul_self {n : ℕ} (P Q : PauliString n) :
    pauliPhase P Q * pauliPhase P Q = 1 := by
  rcases pauliPhase_eq_one_or_neg_one P Q with h | h <;> rw [h] <;> norm_num

/-- **A nonzero state fixed by a `±1` scalar is fixed trivially.**  One nonzero amplitude
turns `c • ψ = ψ` into `c * (ψ x) = 1 * (ψ x)`, which cancels. -/
lemma eq_one_of_smul_eq_self {n : ℕ} {ψ : State n} (hne : ∃ x, ψ x ≠ 0) {c : ℂ}
    (h : c • ψ = ψ) : c = 1 := by
  obtain ⟨x, hx⟩ := hne
  have hpt : c * ψ x = ψ x := by
    simpa using congrFun h x
  exact mul_right_cancel₀ hx (by simpa using hpt)

/-- **The graph state is a nonzero state**: every basis amplitude is nonzero. -/
lemma graphState_exists_ne_zero {n : ℕ} (G : Finset (Fin n × Fin n)) :
    ∃ x, graphState G x ≠ 0 :=
  ⟨fun _ => false, graphState_ne_zero G _⟩

/-- **Applying a Pauli string is linear in a scalar multiple of the state.** -/
lemma pauliApply_smul {n : ℕ} (P : PauliString n) (a : ℂ) (ψ : State n) :
    pauliApply P (a • ψ) = a • pauliApply P ψ := by
  funext x
  simp only [pauliApply_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Product rule up to phase.**  If `P` and `Q` both stabilise `G`, then the product
string `pauliMul P Q` acts on the graph state as `pauliPhase P Q • graphState G`.

This is `pauliApply_mul` with both hypotheses substituted: the left-hand side collapses
to `graphState G`, and multiplying by the (self-inverse) phase moves it across.  The phase
survives on the right-hand side — it cannot be dropped. -/
theorem pauliApply_pauliMul_eq_phase_smul {n : ℕ} (G : Finset (Fin n × Fin n))
    {P Q : PauliString n} (hP : IsStabilizer G P) (hQ : IsStabilizer G Q) :
    pauliApply (pauliMul P Q) (graphState G) = pauliPhase P Q • graphState G := by
  have hmul := pauliApply_mul P Q (graphState G)
  unfold IsStabilizer at hP hQ
  rw [hQ, hP] at hmul
  -- `hmul : graphState G = pauliPhase P Q • pauliApply (pauliMul P Q) (graphState G)`
  funext x
  have hx : graphState G x = pauliPhase P Q * pauliApply (pauliMul P Q) (graphState G) x := by
    simpa using congrFun hmul x
  have hsq := pauliPhase_mul_self P Q
  simp only [Pi.smul_apply, smul_eq_mul]
  calc pauliApply (pauliMul P Q) (graphState G) x
      = (pauliPhase P Q * pauliPhase P Q) *
          pauliApply (pauliMul P Q) (graphState G) x := by rw [hsq, one_mul]
    _ = pauliPhase P Q * (pauliPhase P Q *
          pauliApply (pauliMul P Q) (graphState G) x) := by ring
    _ = pauliPhase P Q * graphState G x := by rw [← hx]

/-! ## 3. Closure fails exactly when the phase is `-1` -/

/-- **Sufficient condition for closure:** if the composite phase is `+1`, the product
string of two stabilising strings stabilises. -/
theorem isStabilizer_pauliMul_of_phase {n : ℕ} (G : Finset (Fin n × Fin n))
    {P Q : PauliString n} (hP : IsStabilizer G P) (hQ : IsStabilizer G Q)
    (hphase : pauliPhase P Q = 1) : IsStabilizer G (pauliMul P Q) := by
  unfold IsStabilizer
  rw [pauliApply_pauliMul_eq_phase_smul G hP hQ, hphase, one_smul]

/-- **The product string stabilises if and only if the composite phase is `+1`.**  The
forward direction is where the phase bites: `graphState G` is nonzero, so
`graphState G = pauliPhase P Q • graphState G` forces `pauliPhase P Q = 1`.  In
particular the naive closure statement `IsStabilizer G P → IsStabilizer G Q →
IsStabilizer G (pauliMul P Q)` is **false**; §4 exhibits a graph state where it fails. -/
theorem isStabilizer_pauliMul_iff {n : ℕ} (G : Finset (Fin n × Fin n))
    {P Q : PauliString n} (hP : IsStabilizer G P) (hQ : IsStabilizer G Q) :
    IsStabilizer G (pauliMul P Q) ↔ pauliPhase P Q = 1 := by
  constructor
  · intro hPQ
    unfold IsStabilizer at hPQ
    have h := pauliApply_pauliMul_eq_phase_smul G hP hQ
    rw [hPQ] at h
    -- `h : graphState G = pauliPhase P Q • graphState G`
    exact eq_one_of_smul_eq_self (graphState_exists_ne_zero G) h.symm
  · intro hphase
    exact isStabilizer_pauliMul_of_phase G hP hQ hphase

/-- **A disjointness condition gives closure.**  If the `X` part of `P` is disjoint from
the `Z` part of `Q`, there is no anticommutation, the composite phase is `1`, and the
product string stabilises. -/
theorem isStabilizer_pauliMul_of_disjoint {n : ℕ} (G : Finset (Fin n × Fin n))
    {P Q : PauliString n} (hP : IsStabilizer G P) (hQ : IsStabilizer G Q)
    (hdisj : Disjoint P.xset Q.zset) : IsStabilizer G (pauliMul P Q) := by
  refine isStabilizer_pauliMul_of_phase G hP hQ ?_
  unfold pauliPhase
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]
  simp

/-- **The string square of any Pauli string stabilises.**  `pauliMul P P` is the trivial
string (each part is a symmetric difference of a set with itself), so it acts as the
identity; no hypothesis on `P` is needed.  In operator terms `P · P` may well be `-1`; the
Pauli *string* keeps no global sign. -/
theorem isStabilizer_pauliMul_self {n : ℕ} (G : Finset (Fin n × Fin n))
    (P : PauliString n) : IsStabilizer G (pauliMul P P) := by
  have htriv : pauliMul P P = ({ xset := ∅, zset := ∅ } : PauliString n) := by
    cases P
    simp [pauliMul]
  rw [htriv]
  exact isStabilizer_one G

/-! ## 4. A concrete counterexample: two stabilising generators whose product string
does not stabilise

Take the two-vertex graph with the single edge `0–1`.  Its graph state is stabilised by
both generators `X₀Z₁` and `Z₀X₁`.  The `X` part of the first meets the `Z` part of the
second in `{0}`, so the composite phase is `-1`: the product string `X₀X₁Z₀Z₁` acts as
`-1`. -/

/-- The two-vertex graph with a single edge between the two vertices. -/
def singleEdgeGraph : Finset (Fin 2 × Fin 2) := {((0 : Fin 2), (1 : Fin 2))}

/-- The single-edge graph is simple at vertex `0`. -/
lemma isSimpleGraphAt_singleEdgeGraph_zero : IsSimpleGraphAt singleEdgeGraph 0 := by
  refine ⟨?_, ?_⟩
  · simp [singleEdgeGraph]
  · intro e he e' he' _ _ _
    have he1 : e = ((0 : Fin 2), (1 : Fin 2)) := by simpa [singleEdgeGraph] using he
    have he1' : e' = ((0 : Fin 2), (1 : Fin 2)) := by simpa [singleEdgeGraph] using he'
    rw [he1, he1']

/-- The single-edge graph is simple at vertex `1`. -/
lemma isSimpleGraphAt_singleEdgeGraph_one : IsSimpleGraphAt singleEdgeGraph 1 := by
  refine ⟨?_, ?_⟩
  · simp [singleEdgeGraph]
  · intro e he e' he' _ _ _
    have he1 : e = ((0 : Fin 2), (1 : Fin 2)) := by simpa [singleEdgeGraph] using he
    have he1' : e' = ((0 : Fin 2), (1 : Fin 2)) := by simpa [singleEdgeGraph] using he'
    rw [he1, he1']

/-- **The two generator strings of the single-edge graph have composite phase `-1`.** -/
theorem pauliPhase_singleEdgeGraph :
    pauliPhase (stabilizerPauli singleEdgeGraph 0) (stabilizerPauli singleEdgeGraph 1)
      = -1 := by
  have hcard :
      ((stabilizerPauli singleEdgeGraph 0).xset ∩
        (stabilizerPauli singleEdgeGraph 1).zset).card = 1 := by
    decide
  unfold pauliPhase
  rw [hcard]
  norm_num

/-- **The product string of the two generators acts as `-1` on the single-edge graph
state.**  This is the quantitative form of the counterexample. -/
theorem pauliApply_pauliMul_singleEdgeGraph :
    pauliApply (pauliMul (stabilizerPauli singleEdgeGraph 0) (stabilizerPauli singleEdgeGraph 1))
      (graphState singleEdgeGraph) = -graphState singleEdgeGraph := by
  have h0 : IsStabilizer singleEdgeGraph (stabilizerPauli singleEdgeGraph 0) :=
    isStabilizer_stabilizerPauli _ 0 isSimpleGraphAt_singleEdgeGraph_zero
  have h1 : IsStabilizer singleEdgeGraph (stabilizerPauli singleEdgeGraph 1) :=
    isStabilizer_stabilizerPauli _ 1 isSimpleGraphAt_singleEdgeGraph_one
  rw [pauliApply_pauliMul_eq_phase_smul _ h0 h1, pauliPhase_singleEdgeGraph, neg_one_smul]

/-- **The stabilisation predicate is not closed under `pauliMul`.**  The single-edge
graph state is stabilised by both generating Pauli strings, but not by their product
string. -/
theorem not_closed_counterexample :
    ∃ (G : Finset (Fin 2 × Fin 2)) (P Q : PauliString 2),
      IsStabilizer G P ∧ IsStabilizer G Q ∧ ¬ IsStabilizer G (pauliMul P Q) := by
  have h0 : IsStabilizer singleEdgeGraph (stabilizerPauli singleEdgeGraph 0) :=
    isStabilizer_stabilizerPauli _ 0 isSimpleGraphAt_singleEdgeGraph_zero
  have h1 : IsStabilizer singleEdgeGraph (stabilizerPauli singleEdgeGraph 1) :=
    isStabilizer_stabilizerPauli _ 1 isSimpleGraphAt_singleEdgeGraph_one
  refine ⟨singleEdgeGraph, stabilizerPauli singleEdgeGraph 0, stabilizerPauli singleEdgeGraph 1,
    h0, h1, ?_⟩
  rw [isStabilizer_pauliMul_iff _ h0 h1, pauliPhase_singleEdgeGraph]
  norm_num

/-! ## 5. The up-to-phase predicate is closed -/

/-- **Stabilisation up to a global phase**: the Pauli string acts on the graph state as
`±1` times the graph state.  This is the right notion of "stabiliser" for a Pauli string,
which carries no global sign. -/
def IsStabilizerUpToPhase {n : ℕ} (G : Finset (Fin n × Fin n)) (P : PauliString n) : Prop :=
  ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ pauliApply P (graphState G) = c • graphState G

/-- Exact stabilisation implies stabilisation up to phase. -/
lemma isStabilizerUpToPhase_of_isStabilizer {n : ℕ} (G : Finset (Fin n × Fin n))
    {P : PauliString n} (h : IsStabilizer G P) : IsStabilizerUpToPhase G P := by
  refine ⟨1, Or.inl rfl, ?_⟩
  rw [one_smul]
  exact h

/-- The trivial string stabilises up to phase. -/
lemma isStabilizerUpToPhase_one {n : ℕ} (G : Finset (Fin n × Fin n)) :
    IsStabilizerUpToPhase G ({ xset := ∅, zset := ∅ } : PauliString n) :=
  isStabilizerUpToPhase_of_isStabilizer G (isStabilizer_one G)

/-- **Every generator stabilises up to phase.** -/
theorem isStabilizerUpToPhase_stabilizerPauli {n : ℕ} (G : Finset (Fin n × Fin n))
    (i : Fin n) (hG : IsSimpleGraphAt G i) : IsStabilizerUpToPhase G (stabilizerPauli G i) :=
  isStabilizerUpToPhase_of_isStabilizer G (isStabilizer_stabilizerPauli G i hG)

/-- **The product of two `±1` scalars is `±1`.** -/
lemma mul_eq_one_or_neg_one {c d : ℂ} (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    c * d = 1 ∨ c * d = -1 := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num

/-- **The up-to-phase predicate is closed under `pauliMul`.**  This is the honest form of
"products of stabilisers are stabilisers": the composite phase is `±1`, so the product
string acts as `±1` times the graph state. -/
theorem isStabilizerUpToPhase_pauliMul {n : ℕ} (G : Finset (Fin n × Fin n))
    {P Q : PauliString n} (hP : IsStabilizerUpToPhase G P)
    (hQ : IsStabilizerUpToPhase G Q) : IsStabilizerUpToPhase G (pauliMul P Q) := by
  obtain ⟨c, hc, hPc⟩ := hP
  obtain ⟨d, hd, hQd⟩ := hQ
  have hmul := pauliApply_mul P Q (graphState G)
  rw [hQd, pauliApply_smul, hPc, smul_smul] at hmul
  -- `hmul : (d * c) • graphState G = pauliPhase P Q • pauliApply (pauliMul P Q) (graphState G)`
  refine ⟨pauliPhase P Q * (d * c), ?_, ?_⟩
  · exact mul_eq_one_or_neg_one (pauliPhase_eq_one_or_neg_one P Q)
      (mul_eq_one_or_neg_one hd hc)
  · have hsq := pauliPhase_mul_self P Q
    have hY : pauliApply (pauliMul P Q) (graphState G)
        = (pauliPhase P Q * (d * c)) • graphState G := by
      have h := congrArg (fun s => pauliPhase P Q • s) hmul
      simpa [smul_smul, hsq] using h.symm
    rw [hY]

/-- **The product of two Pauli strings is commutative at the level of strings** (both
parts are symmetric differences).  Only the *actions* differ by a phase. -/
lemma pauliMul_comm {n : ℕ} (P Q : PauliString n) : pauliMul P Q = pauliMul Q P := by
  obtain ⟨Px, Pz⟩ := P
  obtain ⟨Qx, Qz⟩ := Q
  simp only [pauliMul]
  rw [symmDiff_comm Px Qx, symmDiff_comm Pz Qz]

/-- **Two stabilising strings commute up to the product of the two composite phases.**
This is the string-level statement of "`P` and `Q` commute as operators up to a sign";
the sign is `pauliPhase P Q * pauliPhase Q P`. -/
theorem pauliApply_comm_phase {n : ℕ} (P Q : PauliString n) (ψ : State n) :
    pauliApply P (pauliApply Q ψ)
      = (pauliPhase P Q * pauliPhase Q P) • pauliApply Q (pauliApply P ψ) := by
  rw [pauliApply_mul P Q ψ, pauliApply_mul Q P ψ, pauliMul_comm Q P, smul_smul,
    mul_assoc, pauliPhase_mul_self Q P, mul_one]

/-- **Two stabilisers have trivial total anticommutation.**  Both `P` and `Q` fix the
graph state, so `P` after `Q` and `Q` after `P` are both the identity on it; the phase
relating them must therefore be `1`.  In operator terms: two Pauli strings stabilising
the same state commute. -/
theorem pauliPhase_mul_comm_of_isStabilizer {n : ℕ} (G : Finset (Fin n × Fin n))
    {P Q : PauliString n} (hP : IsStabilizer G P) (hQ : IsStabilizer G Q) :
    pauliPhase P Q * pauliPhase Q P = 1 := by
  have hcomm := pauliApply_comm_phase P Q (graphState G)
  unfold IsStabilizer at hP hQ
  simp only [hP, hQ] at hcomm
  -- `hcomm : graphState G = (pauliPhase P Q * pauliPhase Q P) • graphState G`
  exact eq_one_of_smul_eq_self (graphState_exists_ne_zero G) hcomm.symm

end

end QuantumComplexityTheory.Shallow2DBoundary
