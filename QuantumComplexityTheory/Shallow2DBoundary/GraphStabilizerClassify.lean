import QuantumComplexityTheory.Shallow2DBoundary.GraphStabilizerCommute

/-!

# shallow-2d formalization: Pauli strings commuting with every stabilizer generator

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `GraphStabilizerCommute.lean` (`Commute`,
`commute_pauliMul_left`, `commute_stabilizerPauliProd_stabilizerPauli`),
`GraphStabilizerAction.lean` (`stabilizerPauliProd`, `stabilizerPauliProd_xset`) and
`GraphPauliWeight.lean` (`neighborSet`), and supplies the **classification** that the
previous layer deliberately left open: *which* Pauli strings commute with every graph-state
generator `X_i ∏_{j ∈ N_G(i)} Z_j`?

* §1 pure `Z` strings `zPauli S = ⟨∅, S⟩`: their `X`/`Z` parts, the fact that a string
  with empty `X` part *is* a pure `Z` string (`eq_zPauli_of_xset_eq_empty`), that its action
  is diagonal (`pauliFlip_zPauli`, `pauliApply_zPauli`), and the criterion
  `commute_zPauli_stabilizerPauli_iff : Commute (zPauli S) (stabilizerPauli G i) ↔ i ∉ S`
  (`Z` anticommutes with the `X_i` factor exactly when `i` carries a `Z`);
* §2 the consequence `zPauli_eq_empty_of_commute_all`: a pure `Z` string commuting with
  **every** generator has empty support (equivalently `zPauli_eq_one_of_commute_all`: it is
  the unit string);
* §3 the classification theorem `eq_stabilizerPauliProd_of_commute_all`: a Pauli string
  commuting with every generator *is* the product of the generators over its own `X` part,
  `P = stabilizerPauliProd G P.xset`.  The proof is the standard one: multiply `P` by the
  product over `P.xset` to cancel its `X` part, obtaining a pure `Z` string that still
  commutes with every generator, and apply §2.  Note that `PauliString` stores no global
  phase, so the conclusion is an honest equality of strings and the leftover scalar in the
  `∃ c` form `exists_phase_of_commute_all` is necessarily `1`;
* §4 the state-level corollary `isStabilizerUpToPhase_of_commute_all`: with
  `IsSimpleGraphAt G i` for every `i`, a Pauli string commuting with every generator
  stabilises the graph state up to a sign — this is where the graph simplicity that the
  earlier layers used to identify `stabilizerPauli G i` with the operator really enters;
* §5 sanity checks on concrete graphs: the criterion is not vacuous
  (`not_commute_zPauli_singleton`), a single generator is the product over its own `X` part
  (`stabilizerPauli_singleEdgeGraph_zero_eq_prod`), and the state-level corollary fires on
  the single-edge graph (`isStabilizerUpToPhase_singleEdgeGraph_zero`).

**Graph hypothesis.**  The task draft of this stage carried `IsSimpleGraphAt G i` through
§1 and §2.  It is not needed there: `Commute` is decided purely by the two strings' `X` and
`Z` parts, and `zPauli S` has empty `X` part, so the phase against `stabilizerPauli G i` is
`1` on one side and `(-1)^{|{i} ∩ S|}` on the other.  Both the criterion and §2/§3 are
therefore proved for an **arbitrary** edge set `G`.  The simplicity hypothesis reappears
only in §4, where the product string has to be read as an operator on `graphState G`.

Boundary: this is a **classification** layer only, at the level of Pauli strings and their
action.  It does **not** define the stabilizer group as a Lean `Subgroup`, does not treat
the order of the stabilizer group or the independence of the generators, does not treat the
minimum weight of a stabilizer element or `t_×`, and does not claim any of `P9.116`,
`P9.117`, `P9.118`, `P9.141`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped symmDiff

/-! ## 1. Pure `Z` strings and the commutation criterion -/

/-- **The pure `Z` Pauli string with support `S`**: no `X` factor, and `Z` exactly on `S`. -/
def zPauli {n : ℕ} (S : Finset (Fin n)) : PauliString n := ⟨∅, S⟩

/-- A pure `Z` string has empty `X` part. -/
@[simp] lemma zPauli_xset {n : ℕ} (S : Finset (Fin n)) : (zPauli S).xset = ∅ := rfl

/-- The `Z` part of a pure `Z` string is its support. -/
@[simp] lemma zPauli_zset {n : ℕ} (S : Finset (Fin n)) : (zPauli S).zset = S := rfl

/-- The pure `Z` string with empty support is the unit Pauli string. -/
@[simp] lemma zPauli_empty {n : ℕ} : zPauli (∅ : Finset (Fin n)) = 1 := rfl

/-- **A Pauli string with empty `X` part is the pure `Z` string on its `Z` part.**  This is
the bridge that lets the criteria of this file be applied to any string whose `X` part has
been cancelled. -/
lemma eq_zPauli_of_xset_eq_empty {n : ℕ} {P : PauliString n} (h : P.xset = ∅) :
    P = zPauli P.zset := by
  obtain ⟨px, pz⟩ := P
  have h' : px = ∅ := h
  rw [h']
  rfl

/-- A pure `Z` string has no `X` factor, so it flips no bit. -/
lemma pauliFlip_zPauli {n : ℕ} (S : Finset (Fin n)) (x : BitString n) :
    pauliFlip (zPauli S) x = x := by
  funext i
  simp [pauliFlip]

/-- **A pure `Z` string acts diagonally**: it only multiplies the amplitude at `x` by the
product of the `Z` signs on its support. -/
lemma pauliApply_zPauli {n : ℕ} (S : Finset (Fin n)) (ψ : State n) (x : BitString n) :
    pauliApply (zPauli S) ψ x
      = (-1 : ℂ) ^ (S.filter (fun i => x i = true)).card * ψ x := by
  rw [pauliApply_apply, zPauli_zset, pauliFlip_zPauli]

/-- **A pure `Z` string commutes with the generator at `i` exactly when `i` is outside its
support.**  The composite phase of `zPauli S` against `stabilizerPauli G i` is `1` because
`zPauli S` has no `X` part; the reverse composite phase is `(-1)^{|{i} ∩ S|}`, i.e. it is
`-1` exactly when the `Z_i` of the string anticommutes with the `X_i` of the generator.
Nothing here depends on `G`, so no `IsSimpleGraphAt` hypothesis is needed. -/
theorem commute_zPauli_stabilizerPauli_iff {n : ℕ} (G : Finset (Fin n × Fin n))
    (i : Fin n) (S : Finset (Fin n)) :
    Commute (zPauli S) (stabilizerPauli G i) ↔ i ∉ S := by
  have hleft : pauliPhase (zPauli S) (stabilizerPauli G i) = 1 := by
    simp [pauliPhase]
  have hright :
      pauliPhase (stabilizerPauli G i) (zPauli S) = if i ∈ S then -1 else 1 := by
    unfold pauliPhase
    rw [stabilizerPauli_xset, zPauli_zset]
    by_cases h : i ∈ S
    · rw [Finset.singleton_inter_of_mem h, Finset.card_singleton, pow_one, ite_eq_left h]
    · rw [Finset.singleton_inter_of_notMem h, Finset.card_empty, pow_zero, ite_eq_right h]
  have hne : (1 : ℂ) ≠ -1 := by norm_num
  unfold Commute
  rw [hleft, hright]
  by_cases h : i ∈ S
  · rw [ite_eq_left h]
    exact ⟨fun hc => absurd hc hne, fun hc => absurd h hc⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ => h, fun _ => rfl⟩

/-! ## 2. A pure `Z` string commuting with everything is trivial -/

/-- **A pure `Z` string that commutes with every generator has empty support.**  By the
criterion, `i ∈ S` would force `i ∉ S`; since *every* vertex carries a generator, this
rules out every element of `S`. -/
theorem zPauli_eq_empty_of_commute_all {n : ℕ} (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) (h : ∀ i, Commute (zPauli S) (stabilizerPauli G i)) :
    S = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => ?_)
  exact ((commute_zPauli_stabilizerPauli_iff G i S).mp (h i)) hi

/-- **A pure `Z` string commuting with every generator is the unit Pauli string.**  This is
`zPauli_eq_empty_of_commute_all` read at the level of strings: empty support means no `Z`
factor and hence `zPauli S = 1`. -/
theorem zPauli_eq_one_of_commute_all {n : ℕ} (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) (h : ∀ i, Commute (zPauli S) (stabilizerPauli G i)) :
    zPauli S = 1 := by
  rw [zPauli_eq_empty_of_commute_all G S h]
  rfl

/-! ## 3. The classification: commuting with everything means being a generator product -/

/-- Two Pauli strings whose `X` parts agree and whose `Z` parts differ by nothing are equal.
Used to turn "the `Z` parts have empty symmetric difference" into an equality of strings. -/
lemma eq_of_xset_eq_of_symmDiff_zset_eq_empty {n : ℕ} {P Q : PauliString n}
    (hx : P.xset = Q.xset) (hz : P.zset ∆ Q.zset = ∅) : P = Q := by
  have hz' : P.zset = Q.zset := Finset.symmDiff_eq_empty.mp hz
  obtain ⟨px, pz⟩ := P
  obtain ⟨qx, qz⟩ := Q
  have hx' : px = qx := hx
  have hz'' : pz = qz := hz'
  rw [hx', hz'']

/-- **The classification, in the strong form.**  A Pauli string commuting with every
graph-state generator is *equal*, as a Pauli string, to the product of the generators over
its own `X` part.

The proof multiplies `P` by `Q := stabilizerPauliProd G P.xset`.  The `X` parts are both
`P.xset` (`stabilizerPauliProd_xset`), so the symmetric difference vanishes and `P * Q` is a
pure `Z` string.  That string still commutes with every generator, because a generator
product commutes with every generator (`commute_stabilizerPauliProd_stabilizerPauli`) and
`commute_pauliMul_left` removes the commuting factor.  §2 then forces its `Z` part to be
empty, i.e. the symmetric difference of the `Z` parts of `P` and of the product is `∅`, which
is precisely `P = Q`. -/
theorem eq_stabilizerPauliProd_of_commute_all {n : ℕ} (G : Finset (Fin n × Fin n))
    (P : PauliString n) (h : ∀ i, Commute P (stabilizerPauli G i)) :
    P = stabilizerPauliProd G P.xset := by
  have hQx : (pauliMul P (stabilizerPauliProd G P.xset)).xset = ∅ := by
    rw [pauliMul_xset, stabilizerPauliProd_xset]
    exact Finset.symmDiff_eq_empty.mpr rfl
  have hQc : ∀ i,
      Commute (pauliMul P (stabilizerPauliProd G P.xset)) (stabilizerPauli G i) := by
    intro i
    exact (commute_pauliMul_left P (stabilizerPauliProd G P.xset) (stabilizerPauli G i)
      (commute_stabilizerPauliProd_stabilizerPauli G P.xset i)).mpr (h i)
  have hQz : (pauliMul P (stabilizerPauliProd G P.xset)).zset = ∅ := by
    have hQ : pauliMul P (stabilizerPauliProd G P.xset)
        = zPauli (pauliMul P (stabilizerPauliProd G P.xset)).zset :=
      eq_zPauli_of_xset_eq_empty hQx
    refine zPauli_eq_empty_of_commute_all G _ (fun i => ?_)
    rw [← hQ]
    exact hQc i
  refine eq_of_xset_eq_of_symmDiff_zset_eq_empty ?_ ?_
  · rw [stabilizerPauliProd_xset]
  · have hz := hQz
    rw [pauliMul_zset] at hz
    exact hz

/-- **The classification, as an action statement**: the action of `P` is the action of the
generator product over `P.xset`, up to a scalar `c ∈ {1, -1}`.  As `PauliString` carries no
global phase, the scalar produced here is `1`; the disjunction keeps the statement usable in
the "up to a phase" formulation of the classification. -/
theorem exists_phase_of_commute_all {n : ℕ} (G : Finset (Fin n × Fin n))
    (P : PauliString n) (h : ∀ i, Commute P (stabilizerPauli G i)) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      pauliApply P = c • pauliApply (stabilizerPauliProd G P.xset) := by
  refine ⟨1, Or.inl rfl, ?_⟩
  have hP : P = stabilizerPauliProd G P.xset := eq_stabilizerPauliProd_of_commute_all G P h
  conv_lhs => rw [hP]
  rw [one_smul]

/-! ## 4. State-level corollary: commuting strings stabilise the graph state up to phase -/

/-- **Commuting with every generator implies stabilising the graph state up to a sign.**
This is the semantic reading of §3: rewriting `P` as the generator product over `P.xset`,
the product stabilises `graphState G` up to phase (`isStabilizerUpToPhase_stabilizerPauliProd`).
Unlike §1–§3 this *does* need the graph to look simple everywhere, because the product string
has to be identified with the operator acting on `graphState G`. -/
theorem isStabilizerUpToPhase_of_commute_all {n : ℕ} (G : Finset (Fin n × Fin n))
    (P : PauliString n) (hsimple : ∀ i, IsSimpleGraphAt G i)
    (h : ∀ i, Commute P (stabilizerPauli G i)) :
    IsStabilizerUpToPhase G P := by
  rw [eq_stabilizerPauliProd_of_commute_all G P h]
  exact isStabilizerUpToPhase_stabilizerPauliProd G P.xset (fun i _ => hsimple i)

/-! ## 5. Concrete checks -/

/-- **The criterion is not vacuous**: the pure `Z` string on `{i}` does *not* commute with
the generator at `i`, since its `Z_i` anticommutes with the generator's `X_i`. -/
theorem not_commute_zPauli_singleton {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n) :
    ¬ Commute (zPauli {i}) (stabilizerPauli G i) := by
  rw [commute_zPauli_stabilizerPauli_iff]
  simp

/-- **A generator is its own generator product**: applying the classification to
`stabilizerPauli singleEdgeGraph 0` returns the product over its own `X` part `{0}`. -/
theorem stabilizerPauli_singleEdgeGraph_zero_eq_prod :
    stabilizerPauli singleEdgeGraph 0
      = stabilizerPauliProd singleEdgeGraph (stabilizerPauli singleEdgeGraph 0).xset :=
  eq_stabilizerPauliProd_of_commute_all singleEdgeGraph _
    (fun i => commute_stabilizerPauli singleEdgeGraph 0 i)

/-- **The state-level corollary fires on the single-edge graph**: the first generator
commutes with every generator and therefore stabilises the graph state up to phase. -/
theorem isStabilizerUpToPhase_singleEdgeGraph_zero :
    IsStabilizerUpToPhase singleEdgeGraph (stabilizerPauli singleEdgeGraph 0) := by
  refine isStabilizerUpToPhase_of_commute_all singleEdgeGraph _
    (fun i => ?_) (fun i => commute_stabilizerPauli singleEdgeGraph 0 i)
  fin_cases i
  · exact isSimpleGraphAt_singleEdgeGraph_zero
  · exact isSimpleGraphAt_singleEdgeGraph_one

end

end QuantumComplexityTheory.Shallow2DBoundary
