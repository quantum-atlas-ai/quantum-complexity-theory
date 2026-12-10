import QuantumComplexityTheory.Shallow2DBoundary.GraphPauliAnticommute

/-!

# shallow-2d formalization: the commutation criterion and commuting generator products

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `GraphPauliProd.lean` (`pauliMul`,
`pauliPhase`), `GraphStabilizerAction.lean` (`stabilizerPauliProd`) and
`GraphPauliAnticommute.lean` (`Anticommute`), and supplies the *positive* counterpart of
anticommutation together with the fact that a product of graph-state generators commutes
with every single generator.

* §1 the predicate `Commute P Q := pauliPhase P Q = pauliPhase Q P`, its symmetry
  (`commute_comm`), its relation to anticommutation
  (`not_commute_iff_anticommute`, definitionally `¬ (a = b) ↔ a ≠ b`), and the unit laws
  `commute_one_left` / `commute_one_right`;
* §2 the parity tools behind the multiplicative behaviour of `pauliPhase`: the cardinality
  identity `|s ∆ t| + 2 |s ∩ t| = |s| + |t|`
  (`card_symmDiff_add_two_card_inter`), the resulting sign identity
  `(-1)^{|s ∆ t|} = (-1)^{|s|} * (-1)^{|t|}`
  (`neg_one_pow_card_symmDiff`), and distributivity of intersection over symmetric
  difference (`symmDiff_inter`, `inter_symmDiff`);
* §3 the product formulas
  `pauliPhase (pauliMul R P) Q = pauliPhase R Q * pauliPhase P Q` (`pauliPhase_mul_left`)
  and its mirror image `pauliPhase P (pauliMul R Q) = pauliPhase P R * pauliPhase P Q`
  (`pauliPhase_mul_right`); consequently commutation is invariant under multiplying
  either entry by a Pauli string that commutes with the other
  (`commute_pauliMul_left`, `commute_pauliMul_right`);
* §4 the neighbour-set symmetry `j ∈ N(i) ↔ i ∈ N(j)` (`mem_neighborSet_comm`) and the
  generator–generator commutation `Commute (stabilizerPauli G a) (stabilizerPauli G i)`
  (`commute_stabilizerPauli`);
* §5 the main theorem
  `commute_stabilizerPauliProd_stabilizerPauli`:
  every product `∏_{j ∈ T} stabilizerPauli G j` commutes with every single generator
  `stabilizerPauli G i`, by induction on `T` using §3 and §4.  No `IsSimpleGraphAt`
  hypothesis is needed here: the proof never identifies a generator with its action, and
  neighbour membership is symmetric for an arbitrary edge set.

**Scope.**  This is a **commutation-criterion** layer only.  It proves the criterion and
the commutation of generator products with generators; it does **not** prove the
classification "a Pauli string commuting with all generators belongs to the stabilizer
group" (and indeed does not define the stabilizer group as a Lean `Subgroup`), does
**not** treat the minimum weight of a stabilizer element or `t_×`, and does **not** claim
any of `P9.116`, `P9.117`, `P9.118`, `P9.141`.  In particular the expectation statements
of `GraphPauliAnticommute.lean` are not revisited here.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped symmDiff

/-! ## 1. The commutation predicate -/

/-- **Two Pauli strings commute** when their two composite phases agree.  Both phases are
`±1` (`pauliPhase_eq_one_or_neg_one`), so this is the `+1` case of the operator-level
relation `pauliApply P (pauliApply Q ψ) = (pauliPhase P Q * pauliPhase Q P) • ⋯`
(`pauliApply_comm_phase`); the `-1` case is `Anticommute`. -/
def Commute {n : ℕ} (P Q : PauliString n) : Prop :=
  pauliPhase P Q = pauliPhase Q P

/-- Commutation is symmetric. -/
lemma commute_comm {n : ℕ} {P Q : PauliString n} (h : Commute P Q) : Commute Q P :=
  h.symm

/-- **The commutation criterion.**  Not commuting is exactly anticommuting, because
`Commute P Q` is the equality of the two composite phases and `Anticommute P Q` is their
inequality; no case analysis is needed. -/
lemma not_commute_iff_anticommute {n : ℕ} (P Q : PauliString n) :
    ¬ Commute P Q ↔ Anticommute P Q :=
  Iff.rfl

/-- The trivial Pauli string commutes with every Pauli string on the left. -/
lemma commute_one_left {n : ℕ} (P : PauliString n) : Commute 1 P := by
  unfold Commute pauliPhase
  simp

/-- The trivial Pauli string commutes with every Pauli string on the right. -/
lemma commute_one_right {n : ℕ} (P : PauliString n) : Commute P 1 := by
  unfold Commute pauliPhase
  simp

/-! ## 2. Parity tools for symmetric differences

The composite phase is `(-1)` to the cardinality of an intersection.  Multiplying two
Pauli strings turns that intersection into a symmetric difference, so the two facts used
below are the cardinality identity `|s ∆ t| + 2 |s ∩ t| = |s| + |t|` and its sign
consequence. -/

section Parity

variable {α : Type*} [DecidableEq α]

/-- **Cardinality of a symmetric difference.**  Removing the common part once from each
set gives `|s ∆ t| + 2 |s ∩ t| = |s| + |t|`. -/
lemma card_symmDiff_add_two_card_inter (s t : Finset α) :
    (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have hs : (s \ t).card + (s ∩ t).card = s.card := Finset.card_sdiff_add_card_inter s t
  have ht : (t \ s).card + (t ∩ s).card = t.card := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at ht
  have hd : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_sdiff] at hx hx'
    exact hx.2 hx'.1
  have hst : (s ∆ t).card = (s \ t).card + (t \ s).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hd]
  omega

/-- **The sign of a symmetric difference is multiplicative.**  The extra `2 |s ∩ t|`
from `card_symmDiff_add_two_card_inter` contributes `(-1)^{2c} = 1`. -/
lemma neg_one_pow_card_symmDiff (s t : Finset α) :
    (-1 : ℂ) ^ (s ∆ t).card = (-1 : ℂ) ^ s.card * (-1 : ℂ) ^ t.card := by
  have hcard := card_symmDiff_add_two_card_inter s t
  have h2 : (-1 : ℂ) ^ (2 * (s ∩ t).card) = 1 := by
    rw [pow_mul]
    norm_num
  calc (-1 : ℂ) ^ (s ∆ t).card
      = (-1 : ℂ) ^ (s ∆ t).card * 1 := (mul_one _).symm
    _ = (-1 : ℂ) ^ (s ∆ t).card * (-1 : ℂ) ^ (2 * (s ∩ t).card) := by rw [h2]
    _ = (-1 : ℂ) ^ ((s ∆ t).card + 2 * (s ∩ t).card) := (pow_add _ _ _).symm
    _ = (-1 : ℂ) ^ (s.card + t.card) := by rw [hcard]
    _ = (-1 : ℂ) ^ s.card * (-1 : ℂ) ^ t.card := pow_add _ _ _

/-- Intersection distributes over symmetric difference on the right. -/
lemma symmDiff_inter (s t u : Finset α) :
    (s ∆ t) ∩ u = (s ∩ u) ∆ (t ∩ u) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_symmDiff]
  tauto

/-- Intersection distributes over symmetric difference on the left. -/
lemma inter_symmDiff (s t u : Finset α) :
    s ∩ (t ∆ u) = (s ∩ t) ∆ (s ∩ u) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_symmDiff]
  tauto

end Parity

/-! ## 3. `pauliPhase` is multiplicative in either argument -/

/-- A composite phase is never zero, since it is `±1`. -/
lemma pauliPhase_ne_zero {n : ℕ} (P Q : PauliString n) : pauliPhase P Q ≠ 0 := by
  rcases pauliPhase_eq_one_or_neg_one P Q with h | h <;> rw [h] <;> norm_num

/-- **The composite phase is multiplicative in its left argument.**  Multiplying `R` on
the left replaces `P.xset` by `R.xset ∆ P.xset`, and intersection with `Q.zset`
distributes over the symmetric difference. -/
lemma pauliPhase_mul_left {n : ℕ} (R P Q : PauliString n) :
    pauliPhase (pauliMul R P) Q = pauliPhase R Q * pauliPhase P Q := by
  unfold pauliPhase
  rw [pauliMul_xset, symmDiff_inter, neg_one_pow_card_symmDiff]

/-- **The composite phase is multiplicative in its right argument.**  This is the mirror
image of `pauliPhase_mul_left`: multiplying `Q` on the right replaces `Q.zset` by
`R.zset ∆ Q.zset`, and the intersection with `P.xset` distributes. -/
lemma pauliPhase_mul_right {n : ℕ} (P R Q : PauliString n) :
    pauliPhase P (pauliMul R Q) = pauliPhase P R * pauliPhase P Q := by
  unfold pauliPhase
  rw [pauliMul_zset, inter_symmDiff, neg_one_pow_card_symmDiff]

/-- **Commutation is invariant under a left multiplication by a commuting string.**  If
`P` and `Q` commute, then `R * P` commutes with `Q` exactly when `R` does: the common
`±1` factor `pauliPhase P Q = pauliPhase Q P` cancels. -/
lemma commute_pauliMul_left {n : ℕ} (R P Q : PauliString n) (h : Commute P Q) :
    Commute (pauliMul R P) Q ↔ Commute R Q := by
  unfold Commute at h ⊢
  rw [pauliPhase_mul_left, pauliPhase_mul_right, h]
  exact ⟨fun h' => mul_right_cancel₀ (pauliPhase_ne_zero Q P) h', fun h' => by rw [h']⟩

/-- **Commutation is invariant under a right multiplication by a commuting string.**  If
`P` and `Q` commute, then `P` commutes with `R * Q` exactly when it commutes with `R`. -/
lemma commute_pauliMul_right {n : ℕ} (P R Q : PauliString n) (h : Commute P Q) :
    Commute P (pauliMul R Q) ↔ Commute P R := by
  unfold Commute at h ⊢
  rw [pauliPhase_mul_right, pauliPhase_mul_left, h]
  exact ⟨fun h' => mul_right_cancel₀ (pauliPhase_ne_zero Q P) h', fun h' => by rw [h']⟩

/-! ## 4. Generators commute with each other -/

/-- **The far endpoint swaps with the base point.**  If `e` is an edge incident to `i`
whose far endpoint from `i` is `j`, then `e` is incident to `j` and its far endpoint from
`j` is `i`.  Only the two stored endpoints are involved, so no simplicity hypothesis on
`G` is needed. -/
lemma farEndpoint_swap {n : ℕ} {i j : Fin n} {e : Fin n × Fin n}
    (hinc : e.1 = i ∨ e.2 = i) (hfar : farEndpoint i e = j) :
    (e.1 = j ∨ e.2 = j) ∧ farEndpoint j e = i := by
  obtain ⟨a, b⟩ := e
  by_cases hai : a = i
  · have hbj : b = j := by
      rw [farEndpoint_of_left (e := (a, b)) (i := i) hai] at hfar
      exact hfar
    refine ⟨Or.inr hbj, ?_⟩
    by_cases haj : a = j
    · rw [farEndpoint_of_left (e := (a, b)) (i := j) haj, hbj]
      rw [← haj, hai]
    · rw [farEndpoint_of_right (e := (a, b)) (i := j) haj, hai]
  · have hbi : b = i := by
      rcases hinc with h | h
      · exact absurd h hai
      · exact h
    have haj : a = j := by
      rw [farEndpoint_of_right (e := (a, b)) (i := i) hai] at hfar
      exact hfar
    refine ⟨Or.inl haj, ?_⟩
    rw [farEndpoint_of_left (e := (a, b)) (i := j) haj, hbi]

/-- **Neighbourhood is symmetric**: `j` is a neighbour of `i` exactly when `i` is a
neighbour of `j`.  Holds for an arbitrary edge set `G`, without `IsSimpleGraphAt`. -/
lemma mem_neighborSet_comm {n : ℕ} {G : Finset (Fin n × Fin n)} {i j : Fin n} :
    j ∈ neighborSet G i ↔ i ∈ neighborSet G j := by
  simp only [mem_neighborSet]
  constructor
  · rintro ⟨e, he, hinc, hfar⟩
    obtain ⟨hinc', hfar'⟩ := farEndpoint_swap hinc hfar
    exact ⟨e, he, hinc', hfar'⟩
  · rintro ⟨e, he, hinc, hfar⟩
    obtain ⟨hinc', hfar'⟩ := farEndpoint_swap hinc hfar
    exact ⟨e, he, hinc', hfar'⟩

/-- **The phase of one generator against another, as an `if`.**  The `X` part of
`stabilizerPauli G a` is the singleton `{a}` and its `Z` part is `neighborSet G i` for the
second generator, so the phase is `-1` exactly when `a ∈ N_G(i)`. -/
lemma pauliPhase_stabilizerPauli_ite {n : ℕ} (G : Finset (Fin n × Fin n)) (a i : Fin n) :
    pauliPhase (stabilizerPauli G a) (stabilizerPauli G i)
      = if a ∈ neighborSet G i then -1 else 1 := by
  unfold pauliPhase
  rw [stabilizerPauli_xset, stabilizerPauli_zset_eq_neighborSet]
  by_cases h : a ∈ neighborSet G i
  · have hset : ({a} ∩ neighborSet G i : Finset (Fin n)) = {a} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, _⟩
        rfl
      · intro hx
        exact ⟨hx, hx ▸ h⟩
    rw [hset, Finset.card_singleton, pow_one]
    simp [h]
  · have hset : ({a} ∩ neighborSet G i : Finset (Fin n)) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr h)
    rw [hset, Finset.card_empty, pow_zero]
    simp [h]

/-- **Two graph-state generators commute.**  Both phases are `-1` exactly when the two
vertices are neighbours of each other; by `mem_neighborSet_comm` the two conditions
coincide. -/
lemma commute_stabilizerPauli {n : ℕ} (G : Finset (Fin n × Fin n)) (a i : Fin n) :
    Commute (stabilizerPauli G a) (stabilizerPauli G i) := by
  unfold Commute
  rw [pauliPhase_stabilizerPauli_ite G a i, pauliPhase_stabilizerPauli_ite G i a]
  by_cases h : a ∈ neighborSet G i
  · have h' : i ∈ neighborSet G a := (mem_neighborSet_comm (G := G)).mp h
    simp [h, h']
  · have h' : i ∉ neighborSet G a := fun hh => h ((mem_neighborSet_comm (G := G)).mpr hh)
    simp [h, h']

/-! ## 5. Products of generators commute with generators -/

/-- **A product of generators commutes with every generator.**  Induction on the vertex
set `T`: the empty product is `1` and commutes by `commute_one_left`; inserting `a`
multiplies on the left, and `commute_pauliMul_left` reduces the claim to
`commute_stabilizerPauli`.  No `IsSimpleGraphAt` hypothesis is required. -/
theorem commute_stabilizerPauliProd_stabilizerPauli {n : ℕ}
    (G : Finset (Fin n × Fin n)) (T : Finset (Fin n)) (i : Fin n) :
    Commute (stabilizerPauliProd G T) (stabilizerPauli G i) := by
  classical
  induction T using Finset.induction with
  | empty =>
    rw [stabilizerPauliProd_empty]
    exact commute_one_left (stabilizerPauli G i)
  | insert a T ha ih =>
    rw [stabilizerPauliProd_insert G ha]
    show Commute (pauliMul (stabilizerPauli G a) (stabilizerPauliProd G T))
      (stabilizerPauli G i)
    exact (commute_pauliMul_left (stabilizerPauli G a) (stabilizerPauliProd G T)
      (stabilizerPauli G i) ih).mpr (commute_stabilizerPauli G a i)

/-! ## 6. Concrete checks on the single-edge graph -/

/-- **The two generators of the single-edge graph commute**, as an instance of §5. -/
theorem commute_singleEdgeGraph_generators :
    Commute (stabilizerPauli singleEdgeGraph 0) (stabilizerPauli singleEdgeGraph 1) :=
  commute_stabilizerPauli singleEdgeGraph 0 1

/-- **The concrete anticommuting pair of `GraphPauliAnticommute.lean` does not commute**,
which shows that the criterion `not_commute_iff_anticommute` is not vacuous. -/
theorem not_commute_singleEdgeGraph_X_zero_stabilizerPauli_one :
    ¬ Commute (⟨{0}, ∅⟩ : PauliString 2) (stabilizerPauli singleEdgeGraph 1) :=
  (not_commute_iff_anticommute _ _).mpr
    anticommute_singleEdgeGraph_X_zero_stabilizerPauli_one

end

end QuantumComplexityTheory.Shallow2DBoundary
