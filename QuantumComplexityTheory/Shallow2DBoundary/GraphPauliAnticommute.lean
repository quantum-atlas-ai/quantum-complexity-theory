import QuantumComplexityTheory.Shallow2DBoundary.GraphPauliExpectation
import QuantumComplexityTheory.Shallow2DBoundary.GraphPauliSelfAdjoint

/-!

# shallow-2d formalization: an anticommuting stabiliser forces a vanishing expectation

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `GraphPauli.lean` (`PauliString`,
`pauliApply`, `pauliExpectation`), `GraphPauliProd.lean` (`pauliMul`, `pauliPhase`,
`pauliApply_mul`, `pauliPhase_eq_one_or_neg_one`), `GraphStabilizerSubgroup.lean`
(`IsStabilizerUpToPhase`, `isStabilizerUpToPhase_stabilizerPauli`) and
`GraphPauliInner.lean` (`dotProduct_star_pauliApply`, the inner-product preservation of a
Pauli action), and proves the one implication

`Q` stabilises the graph state up to phase **and** `P` anticommutes with `Q`
  `⟹ ⟨G| P |G⟩ = 0`.

* §1 the predicate `Anticommute P Q := pauliPhase P Q ≠ pauliPhase Q P`.  Both composite
  phases are `±1` (`pauliPhase_eq_one_or_neg_one`), so inequality means
  `pauliPhase Q P = - pauliPhase P Q` and hence
  `pauliPhase Q P * pauliPhase P Q = -1`
  (`pauliPhase_eq_neg_of_anticommute`, `pauliPhase_mul_comm_eq_neg_one_of_anticommute`,
  and the characterisation `anticommute_iff_pauliPhase_mul_eq_neg_one`);
* §2 the operator-level statement `pauliApply_anticommute_apply`: if
  `pauliApply Q ψ = c • ψ` with `c = ±1` and `P` anticommutes with `Q`, then
  `pauliApply Q (pauliApply P ψ) = (-c) • pauliApply P ψ`.  It is the composition law
  `pauliApply_mul` applied twice: applying `P` after `Q` to `ψ` gives
  `c • (P ψ) = pauliPhase P Q • (PQ ψ)`, so `PQ ψ` is a scalar multiple of `P ψ`, and
  moving `Q` back to the left multiplies by the phase product `-1`;
* §3 the expectation statement `pauliExpectation_eq_neg_self`:
  `⟨G| P |G⟩ = - ⟨G| P |G⟩`.  The argument uses **inner-product preservation** of the
  Pauli action (`dotProduct_star_pauliApply`) rather than self-adjointness of `Q`:

  `⟨G| P |G⟩ = ⟨Q G| Q P G⟩ = ⟨c • G| (-c) • P G⟩ = -‖c‖² ⟨G| P |G⟩ = -⟨G| P |G⟩`,

  with `‖c‖² = 1` because `c = ±1`.  This route needs no Hermitian hypothesis on `Q`, so
  the theorem holds for an **arbitrary** stabilising Pauli string, not only for a
  generator;
* §4 the vanishing `pauliExpectation_eq_zero_of_anticommute`, by characteristic zero
  (`x = -x → x = 0`, using `two_ne_zero`), and two corollaries: the generator form
  `pauliExpectation_eq_zero_of_anticommute_stabilizerGen` (no `IsHermitianPauli` is
  needed either, so the generator hypothesis `IsSimpleGraphAt G i` is the only extra
  input), and `not_isStabilizerUpToPhase_of_anticommute` (`P` itself is then not a
  stabiliser, since stabilisers have expectation `±1`);
* §5 a concrete non-vacuity check on the two-vertex single-edge graph: `X₀`
  anticommutes with the generator at vertex `1`, and its expectation in the graph state
  is `0`.

**Scope.**  This is a **single vanishing-expectation** layer only: it proves
"anticommute with a stabiliser `⟹` expectation zero" and nothing else.  It does **not**
prove the full classification of zero-expectation Pauli strings (the converse, "not in
the stabiliser group `⟹` expectation zero", is not treated, and neither is the
intermediate case of a Pauli string that commutes but does not stabilise), does **not**
define the stabilizer group as a Lean `Subgroup`, does **not** treat the minimum weight
of a stabilizer element or `t_×`, and does **not** claim any of `P9.116`, `P9.117`,
`P9.118`, `P9.141`.  In particular it is not the whole equality of `P9.116`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open Matrix
open scoped Matrix

/-! ## 1. Anticommutation of two Pauli strings -/

/-- **Two Pauli strings anticommute** when the two composite phases differ.  Both are
`±1` (`pauliPhase_eq_one_or_neg_one`), so this says that one is the negative of the
other; at the operator level the two orders of the actions then differ by the sign `-1`
(`pauliApply_anticommute_swap`). -/
def Anticommute {n : ℕ} (P Q : PauliString n) : Prop :=
  pauliPhase P Q ≠ pauliPhase Q P

/-- Anticommutation is symmetric. -/
theorem anticommute_symm {n : ℕ} {P Q : PauliString n} (h : Anticommute P Q) :
    Anticommute Q P :=
  h.symm

/-- No Pauli string anticommutes with itself. -/
theorem not_anticommute_self {n : ℕ} (P : PauliString n) : ¬ Anticommute P P :=
  fun h => h rfl

/-- **Unequal composite phases are opposite**, because both are `±1`. -/
theorem pauliPhase_eq_neg_of_anticommute {n : ℕ} {P Q : PauliString n}
    (h : Anticommute P Q) : pauliPhase Q P = - pauliPhase P Q := by
  rcases pauliPhase_eq_one_or_neg_one P Q with h1 | h1 <;>
    rcases pauliPhase_eq_one_or_neg_one Q P with h2 | h2
  · exact absurd (h1.trans h2.symm) h
  · rw [h1, h2]
  · rw [h1, h2]; norm_num
  · exact absurd (h1.trans h2.symm) h

/-- **Anticommuting phases multiply to `-1`.**  This is the scalar that the composition
law picks up when the two Pauli actions are swapped. -/
theorem pauliPhase_mul_comm_eq_neg_one_of_anticommute {n : ℕ} {P Q : PauliString n}
    (h : Anticommute P Q) : pauliPhase Q P * pauliPhase P Q = -1 := by
  rw [pauliPhase_eq_neg_of_anticommute h, neg_mul, pauliPhase_mul_self]

/-- **The phase-multiplication characterisation of anticommutation**: two Pauli strings
anticommute exactly when the product of the two composite phases is `-1`. -/
theorem anticommute_iff_pauliPhase_mul_eq_neg_one {n : ℕ} (P Q : PauliString n) :
    Anticommute P Q ↔ pauliPhase P Q * pauliPhase Q P = -1 := by
  constructor
  · intro h
    rw [mul_comm]
    exact pauliPhase_mul_comm_eq_neg_one_of_anticommute h
  · intro h heq
    rw [heq, pauliPhase_mul_self] at h
    exact absurd h (by norm_num)

/-! ## 2. An anticommuting stabiliser flips the sign of `P ψ` -/

/-- **`Q` sends `P ψ` to `-c • P ψ`.**  If `Q` acts on `ψ` as the sign `c` and
anticommutes with `P`, then the *same* `Q` acts on `P ψ` with the opposite sign.

Both applications of `pauliApply_mul` are used: `P` after `Q` on `ψ` gives
`c • (P ψ) = pauliPhase P Q • (PQ ψ)`, hence `PQ ψ = (pauliPhase P Q * c) • P ψ`; moving
`Q` back to the left multiplies by `pauliPhase Q P`, and the phase product is `-1`. -/
theorem pauliApply_anticommute_apply {n : ℕ} (G : Finset (Fin n × Fin n))
    {P Q : PauliString n} {c : ℂ}
    (hcapp : pauliApply Q (graphState G) = c • graphState G)
    (hanti : Anticommute P Q) :
    pauliApply Q (pauliApply P (graphState G)) = (-c) • pauliApply P (graphState G) := by
  have hmulPQ := pauliApply_mul P Q (graphState G)
  rw [hcapp, pauliApply_smul] at hmulPQ
  -- `hmulPQ : c • P ψ = pauliPhase P Q • pauliApply (pauliMul P Q) ψ`
  have hX : pauliApply (pauliMul P Q) (graphState G)
      = (pauliPhase P Q * c) • pauliApply P (graphState G) := by
    have h := congrArg (fun s => pauliPhase P Q • s) hmulPQ
    rw [smul_smul, smul_smul, pauliPhase_mul_self, one_smul] at h
    exact h.symm
  rw [pauliApply_mul Q P (graphState G), pauliMul_comm Q P, hX, smul_smul, ← mul_assoc,
    pauliPhase_mul_comm_eq_neg_one_of_anticommute hanti, neg_one_mul]

/-- **Anticommuting Pauli actions anticommute as operators.**  For anticommuting `P` and
`Q`, the two orders of application differ exactly by the sign `-1`:
`pauliApply P (pauliApply Q ψ) = - pauliApply Q (pauliApply P ψ)`.  This is
`pauliApply_comm_phase` read through `pauliPhase P Q * pauliPhase Q P = -1`. -/
theorem pauliApply_anticommute_swap {n : ℕ} (P Q : PauliString n) (ψ : State n)
    (hanti : Anticommute P Q) :
    pauliApply P (pauliApply Q ψ) = - pauliApply Q (pauliApply P ψ) := by
  rw [pauliApply_comm_phase P Q ψ, mul_comm,
    pauliPhase_mul_comm_eq_neg_one_of_anticommute hanti, neg_one_smul]

/-! ## 3. The expectation equals its own negative -/

/-- A sign `c = ±1` is fixed by complex conjugation. -/
lemma star_eq_self_of_eq_one_or_neg_one {c : ℂ} (hc : c = 1 ∨ c = -1) : star c = c := by
  rcases hc with rfl | rfl <;> simp

/-- A sign `c = ±1` satisfies `c * c = 1`. -/
lemma mul_self_eq_one_of_eq_one_or_neg_one {c : ℂ} (hc : c = 1 ∨ c = -1) : c * c = 1 := by
  rcases hc with rfl | rfl <;> norm_num

/-- **Pairing two scaled states.**  The bilinear form `⬝ᵥ` is linear in both arguments
over `ℂ`, and the left argument is conjugated first. -/
lemma dotProduct_star_smul_smul {n : ℕ} (a b : ℂ) (u v : State n) :
    star (a • u) ⬝ᵥ (b • v) = (star a * b) * (star u ⬝ᵥ v) := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul]

/-- **A stabiliser that anticommutes with `P` forces `⟨G| P |G⟩ = -⟨G| P |G⟩`.**

Write `Q |G⟩ = c |G⟩` with `c = ±1`.  Inner-product preservation of the Pauli action
(`dotProduct_star_pauliApply`) gives

`⟨G| P |G⟩ = ⟨Q G| Q P G⟩`,

and §2 turns the right-hand side into
`⟨c • G| (-c) • P G⟩ = (star c * -c) ⟨G| P |G⟩ = -⟨G| P |G⟩`.

Only the `±1` nature of `c` and the unitarity of the Pauli action are used; no
self-adjointness (and hence no Hermitian hypothesis on `Q`) is needed. -/
theorem pauliExpectation_eq_neg_self {n : ℕ} (G : Finset (Fin n × Fin n))
    {P Q : PauliString n} (hQ : IsStabilizerUpToPhase G Q)
    (hanti : Anticommute P Q) :
    pauliExpectation (graphState G) P = - pauliExpectation (graphState G) P := by
  obtain ⟨c, hc, hcapp⟩ := hQ
  have hcstar : star c = c := star_eq_self_of_eq_one_or_neg_one hc
  have hcc : c * -c = -1 := by
    rw [mul_neg, mul_self_eq_one_of_eq_one_or_neg_one hc]
  have hinner := dotProduct_star_pauliApply Q (graphState G)
    (pauliApply P (graphState G))
  rw [hcapp, pauliApply_anticommute_apply G hcapp hanti] at hinner
  -- `hinner : star (c • G) ⬝ᵥ ((-c) • P G) = star G ⬝ᵥ P G`
  rw [dotProduct_star_smul_smul, hcstar, hcc,
    ← pauliExpectation_eq_dotProduct (graphState G) P] at hinner
  simpa using hinner.symm

/-! ## 4. The expectation vanishes -/

/-- **An anticommuting stabiliser makes the expectation vanish.**

`⟨G| P |G⟩ = -⟨G| P |G⟩` from §3, and `ℂ` has characteristic zero: `2 * x = 0` forces
`x = 0` (`two_ne_zero`). -/
theorem pauliExpectation_eq_zero_of_anticommute {n : ℕ}
    (G : Finset (Fin n × Fin n)) {P Q : PauliString n}
    (hQ : IsStabilizerUpToPhase G Q) (hanti : Anticommute P Q) :
    pauliExpectation (graphState G) P = 0 := by
  have h := pauliExpectation_eq_neg_self G hQ hanti
  have h2 : (2 : ℂ) * pauliExpectation (graphState G) P = 0 := by
    rw [two_mul]
    nth_rewrite 1 [h]
    ring
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Generator form.**  Every graph-state stabilizer generator `X_i ∏_{j ∈ N_G(i)} Z_j`
stabilises up to phase (`isStabilizerUpToPhase_stabilizerPauli`), so any Pauli string
anticommuting with it has expectation zero.  The only extra input is
`IsSimpleGraphAt G i`, which the identification of the generator with its Pauli string
needs; no Hermitian hypothesis on the generator appears. -/
theorem pauliExpectation_eq_zero_of_anticommute_stabilizerGen {n : ℕ}
    (G : Finset (Fin n × Fin n)) (i : Fin n) (hG : IsSimpleGraphAt G i)
    {P : PauliString n} (hanti : Anticommute P (stabilizerPauli G i)) :
    pauliExpectation (graphState G) P = 0 :=
  pauliExpectation_eq_zero_of_anticommute G
    (isStabilizerUpToPhase_stabilizerPauli G i hG) hanti

/-- **A Pauli string anticommuting with a stabiliser is not itself a stabiliser.**
Stabilisers have expectation `±1` (`pauliExpectation_eq_pm_one_of_stabilizer`), whereas
an anticommuting string has expectation `0`. -/
theorem not_isStabilizerUpToPhase_of_anticommute {n : ℕ}
    (G : Finset (Fin n × Fin n)) {P Q : PauliString n}
    (hQ : IsStabilizerUpToPhase G Q) (hanti : Anticommute P Q) :
    ¬ IsStabilizerUpToPhase G P := by
  intro hP
  have hzero := pauliExpectation_eq_zero_of_anticommute G hQ hanti
  rcases pauliExpectation_eq_pm_one_of_stabilizer G hP with h | h <;>
    rw [hzero] at h <;> norm_num at h

/-! ## 5. A concrete non-vacuity check on the single-edge graph -/

/-- **On the single-edge graph, `X₀` anticommutes with the generator at vertex `1`.**
The generator `stabilizerPauli singleEdgeGraph 1` is `X₁Z₀`.  The `Z` part of `X₀` is
empty, so `pauliPhase (stabilizerPauli singleEdgeGraph 1) X₀ = 1`; the `X` part of `X₀` is
`{0}` and meets the generator's `Z` part `{0}`, so
`pauliPhase X₀ (stabilizerPauli singleEdgeGraph 1) = -1`.  The two composite phases
differ, which is exactly anticommutation. -/
theorem anticommute_singleEdgeGraph_X_zero_stabilizerPauli_one :
    Anticommute (⟨{0}, ∅⟩ : PauliString 2) (stabilizerPauli singleEdgeGraph 1) := by
  unfold Anticommute pauliPhase
  have h1 : (({0} : Finset (Fin 2)) ∩ (stabilizerPauli singleEdgeGraph 1).zset).card = 1 := by
    decide
  have h2 : ((stabilizerPauli singleEdgeGraph 1).xset ∩ (∅ : Finset (Fin 2))).card = 0 := by
    simp
  rw [h1, h2]
  norm_num

/-- **The expectation of `X₀` in the single-edge graph state is zero.**  This is §4
instantiated on the concrete anticommuting pair of §5: the theorem is not vacuous. -/
theorem pauliExpectation_singleEdgeGraph_X_zero :
    pauliExpectation (graphState singleEdgeGraph) (⟨{0}, ∅⟩ : PauliString 2) = 0 :=
  pauliExpectation_eq_zero_of_anticommute_stabilizerGen _ 1
    isSimpleGraphAt_singleEdgeGraph_one
    anticommute_singleEdgeGraph_X_zero_stabilizerPauli_one

end

end QuantumComplexityTheory.Shallow2DBoundary
