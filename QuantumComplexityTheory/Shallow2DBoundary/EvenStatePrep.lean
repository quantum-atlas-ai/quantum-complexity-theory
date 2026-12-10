/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CNOTGate
import QuantumComplexityTheory.Shallow2DBoundary.StabilizerEven
import QuantumComplexityTheory.Shallow2DBoundary.P11Counterexample

set_option autoImplicit false

/-!

# Preparing the even-parity state with a Clifford circuit

Part 1: Hadamard on qubits `0, 1, 2, 3` applied to the all-zero state. The result
is uniform (amplitude `hadamardScale ^ 4`) on the strings whose last bit is `0`,
and zero elsewhere.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

/-- Hadamard on every qubit of `S`, applied to the all-zero state: amplitude
`hadamardScale ^ |S|` on strings that vanish outside `S`, zero elsewhere. -/
noncomputable def hState {n : ℕ} (S : Finset (Fin n)) : State n :=
  fun x => if (∀ q, q ∉ S → x q = false) then (hadamardScale ^ S.card : ℂ) else 0

/-- A string with a `true` bit outside `S` has amplitude zero. -/
lemma hState_zero {n : ℕ} (S : Finset (Fin n)) {x : BitString n}
    (h : ¬ ∀ q, q ∉ S → x q = false) : hState S x = 0 := by
  unfold hState
  rw [ite_eq_right h]

/-- A string that vanishes outside `S` has amplitude `hadamardScale ^ |S|`. -/
lemma hState_of_forall {n : ℕ} (S : Finset (Fin n)) {x : BitString n}
    (h : ∀ q, q ∉ S → x q = false) : hState S x = hadamardScale ^ S.card := by
  unfold hState
  rw [ite_eq_left h]

lemma hState_empty (n : ℕ) : hState (∅ : Finset (Fin n)) = allZeroState n := by
  funext x
  unfold hState allZeroState
  simp

/-- **One more Hadamard adds its qubit to the support.** -/
lemma hState_insert {n : ℕ} (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) :
    apply1q hadamard i (hState S) = hState (insert i S) := by
  have hcard : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hi
  funext x
  have hnot : hState S (Function.update x i true) = 0 := by
    refine hState_zero S (fun h => absurd (h i hi) ?_)
    rw [Function.update_self i true x]
    exact fun h' => Bool.noConfusion h'
  cases hxi : x i with
  | false =>
    rw [apply1q_hadamard_of_false i _ hxi, hnot, add_zero]
    have hPQ : (∀ q, q ∉ insert i S → x q = false) → (∀ q, q ∉ S → x q = false) := by
      intro hP q hq
      by_cases hqi : q = i
      · rw [hqi]
        exact hxi
      · exact hP q (by simp [Finset.mem_insert, hqi, hq])
    by_cases hP : ∀ q, q ∉ insert i S → x q = false
    · rw [hState_of_forall _ hP, hState_of_forall S (hPQ hP), hcard, pow_succ']
    · have hzero : hState S x = 0 := by
        refine hState_zero S (fun hQ => hP ?_)
        intro q hq
        by_cases hqi : q = i
        · rw [hqi]
          exact hxi
        · exact hQ q (fun hqS => hq (Finset.mem_insert_of_mem hqS))
      rw [hzero, hState_zero _ hP]
      ring
  | true =>
    rw [apply1q_hadamard_of_true i _ hxi,
      hState_zero S (x := x) (fun h => absurd (h i hi) (by rw [hxi]; simp)), sub_zero]
    have hQP : (∀ q, q ∉ S → (Function.update x i false) q = false) →
        (∀ q, q ∉ insert i S → x q = false) := by
      intro hQ q hq
      simp only [Finset.mem_insert, not_or] at hq
      obtain ⟨hqi, hqS⟩ := hq
      rw [← Function.update_of_ne hqi false x]
      exact hQ q hqS
    by_cases hP : ∀ q, q ∉ insert i S → x q = false
    · have hQ : ∀ q, q ∉ S → (Function.update x i false) q = false := by
        intro q hq
        by_cases hqi : q = i
        · rw [hqi]
          exact Function.update_self i false x
        · rw [Function.update_of_ne hqi false x]
          exact hP q (by simp [Finset.mem_insert, hqi, hq])
      rw [hState_of_forall S hQ, hState_of_forall _ hP, hcard, pow_succ']
    · rw [hState_zero _ hP, hState_zero S (fun hQ => hP (hQP hQ))]
      ring

/-- **Hadamard on qubits `0, 1, 2, 3` of the all-zero state.** -/
lemma hState_0123 :
    apply1q hadamard 0 (apply1q hadamard 1 (apply1q hadamard 2
      (apply1q hadamard 3 (allZeroState 5)))) = hState ({0, 1, 2, 3} : Finset (Fin 5)) := by
  rw [← hState_empty, hState_insert ∅ (i := 3) (by decide),
    hState_insert _ (i := 2) (by decide), hState_insert _ (i := 1) (by decide),
    hState_insert _ (i := 0) (by decide)]
  have hset : (insert 0 (insert 1 (insert 2 (insert 3 ∅)))) = ({0, 1, 2, 3} : Finset (Fin 5)) := by
    decide
  rw [hset]

/-- The same state, as one layer of the circuit model (layers act right to left). -/
lemma applyLayer_H0123 :
    applyLayer [Gate.H 0, Gate.H 1, Gate.H 2, Gate.H 3] (allZeroState 5) =
      hState ({0, 1, 2, 3} : Finset (Fin 5)) := by
  exact hState_0123

/-- The amplitude on the supported strings is `1 / 4`. -/
lemma hadamardScale_pow_four : hadamardScale ^ 4 = 1 / 4 := by
  have h2 : hadamardScale ^ 2 = 1 / 2 := by
    rw [pow_two]
    exact hadamardScale_mul_self
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2]
  norm_num

/-! ### Part 2: four `CNOT`s -/

/-- Parity of the bits in `S`. -/
def parOn {n : ℕ} (S : Finset (Fin n)) (x : BitString n) : ZMod 2 :=
  ∑ q ∈ S, (if x q = true then (1 : ZMod 2) else 0)

lemma parOn_insert {n : ℕ} (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) (x : BitString n) :
    parOn (insert i S) x = (if x i = true then (1 : ZMod 2) else 0) + parOn S x := by
  unfold parOn
  rw [Finset.sum_insert hi]

lemma parOn_update {n : ℕ} (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) (x : BitString n)
    (b : Bool) : parOn S (Function.update x i b) = parOn S x := by
  unfold parOn
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hqi : q ≠ i := fun h => hi (h ▸ hq)
  rw [Function.update_of_ne hqi b x]

/-- After `CNOT (q → 4)` for every `q` in `T`: amplitude `1 / 4` on the strings
whose parity over `T ∪ {4}` is even, zero elsewhere. -/
noncomputable def cState (T : Finset (Fin 5)) : State 5 :=
  fun x => if parOn (insert 4 T) x = 0 then (1 / 4 : ℂ) else 0

/-- **One more `CNOT (c → 4)` adds its control to the parity.** -/
lemma cState_insert (T : Finset (Fin 5)) {c : Fin 5} (hc : c ∉ T) (hc4 : c ≠ 4)
    (h4 : 4 ∉ T) : applyCNOT c 4 (cState T) = cState (insert c T) := by
  have h4c : 4 ∉ insert c T := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨Ne.symm hc4, h4⟩
  funext x
  have hparU : parOn (insert 4 (insert c T)) x =
      (if x 4 = true then (1 : ZMod 2) else 0) +
        ((if x c = true then (1 : ZMod 2) else 0) + parOn T x) := by
    rw [parOn_insert _ h4c x, parOn_insert T hc x]
  have hparT : parOn (insert 4 T) x =
      (if x 4 = true then (1 : ZMod 2) else 0) + parOn T x := parOn_insert T h4 x
  have hbool : (if (Bool.not (x 4)) = true then (1 : ZMod 2) else 0) =
      (if x 4 = true then (1 : ZMod 2) else 0) + 1 := by
    cases h : x 4 <;> decide
  unfold applyCNOT cState
  cases hxc : x c with
  | false =>
    have hEq : parOn (insert 4 (insert c T)) x = parOn (insert 4 T) x := by
      rw [hparU, hparT, hxc]
      simp
    rw [hEq]
    simp
  | true =>
    have hEq : parOn (insert 4 (insert c T)) x =
        parOn (insert 4 T) (Function.update x 4 (!(x 4))) := by
      rw [parOn_insert T h4, parOn_insert _ h4c x, parOn_insert T hc x,
        Function.update_self 4 (!(x 4)) x, parOn_update T h4 x (!(x 4)), hbool, hxc]
      simp
      ring
    rw [hEq]
    simp

/-- Before any `CNOT`, the parity state is the Hadamard state. -/
lemma cState_empty : cState ∅ = hState ({0, 1, 2, 3} : Finset (Fin 5)) := by
  have hcard : ({0, 1, 2, 3} : Finset (Fin 5)).card = 4 := by decide
  funext x
  unfold cState hState
  rw [hcard, hadamardScale_pow_four]
  have hpar : parOn (insert 4 ∅) x = (if x 4 = true then (1 : ZMod 2) else 0) := by
    rw [parOn_insert ∅ (by decide) x]
    simp [parOn]
  rw [hpar]
  by_cases h4f : x 4 = false
  · have hall : ∀ q, q ∉ ({0, 1, 2, 3} : Finset (Fin 5)) → x q = false := by
      intro q hq
      have hq4 : q = 4 := by
        fin_cases q <;> simp_all
      rw [hq4]
      exact h4f
    have hL : (if x 4 = true then (1 : ZMod 2) else 0) = 0 := by
      rw [h4f]
      simp
    rw [ite_eq_left hL, ite_eq_left hall]
  · have hx4 : x 4 = true := by
      cases h : x 4 with
      | false => exact absurd h h4f
      | true => rfl
    have hall : ¬ ∀ q, q ∉ ({0, 1, 2, 3} : Finset (Fin 5)) → x q = false := by
      intro h
      rw [h 4 (by decide)] at hx4
      exact Bool.noConfusion hx4
    have hL : ¬ ((if x 4 = true then (1 : ZMod 2) else 0) = 0) := by
      rw [hx4]
      decide
    rw [ite_eq_right hL, ite_eq_right hall]

/-- After all four `CNOT`s, the parity state is the even-parity state. -/
lemma cState_full : cState ({0, 1, 2, 3} : Finset (Fin 5)) = evenState := by
  have hset : insert (4 : Fin 5) ({0, 1, 2, 3} : Finset (Fin 5)) = Finset.univ := by decide
  funext x
  unfold cState evenState
  rw [hset]
  have hpar : parOn (Finset.univ : Finset (Fin 5)) x = parityWeight x := by
    unfold parOn parityWeight
    exact Finset.sum_congr rfl (fun q _ => rfl)
  rw [hpar]

/-- **Four `CNOT`s turn the Hadamard state into the even-parity state.** -/
lemma cState_chain :
    applyCNOT 3 4 (applyCNOT 2 4 (applyCNOT 1 4
      (applyCNOT 0 4 (hState ({0, 1, 2, 3} : Finset (Fin 5)))))) =
      cState ({0, 1, 2, 3} : Finset (Fin 5)) := by
  rw [← cState_empty,
    cState_insert ∅ (c := 0) (by decide) (by decide) (by decide),
    cState_insert (insert 0 ∅) (c := 1) (by decide) (by decide) (by decide),
    cState_insert (insert 1 (insert 0 ∅)) (c := 2) (by decide) (by decide) (by decide),
    cState_insert (insert 2 (insert 1 (insert 0 ∅))) (c := 3) (by decide) (by decide)
      (by decide)]
  congr 1
  decide

/-- Applying the concatenation of two circuits applies them in list order. -/
lemma applyCircuit_append_eq {n : ℕ} (C D : List (List (Gate n))) (ψ : State n) :
    applyCircuit (List.append C D) ψ = applyCircuit C (applyCircuit D ψ) :=
  List.foldr_append

/-- The target-side part of `CNOT (c → 4)`: `H`, `CZ`, `H`, as three layers
(last-applied first). -/
def cnotCircuit (c : Fin 5) : List (List (Gate 5)) := [[Gate.H 4], [Gate.CZ c 4], [Gate.H 4]]

/-- Hadamard on qubits `0, 1, 2, 3`, as one layer. -/
def hLayer : List (Gate 5) := [Gate.H 0, Gate.H 1, Gate.H 2, Gate.H 3]

/-- The same layer as a one-layer circuit. -/
def hCircuit : Circuit 5 := List.cons hLayer List.nil

/-- **The preparing circuit.** Hadamard on qubits `0, 1, 2, 3`, then
`CNOT (q → 4)` for `q = 0, 1, 2, 3`, each `CNOT` written as `H – CZ – H`. The
list follows the repository convention: the last-applied segment comes first. -/
def evenPrepCircuit : List (List (Gate 5)) :=
  List.append (cnotCircuit 3) (List.append (cnotCircuit 2)
    (List.append (cnotCircuit 1) (List.append (cnotCircuit 0) hCircuit)))

lemma applyCircuit_cnotCircuit {c : Fin 5} (h : c ≠ 4) (ψ : State 5) :
    applyCircuit (cnotCircuit c) ψ = applyCNOT c 4 ψ := by
  unfold cnotCircuit
  exact applyCircuit_hczh_eq_applyCNOT h ψ

/-- **A Clifford circuit prepares the even-parity state from the all-zero state.**

The proof is a chain of small definitional equalities. Rewriting tactics cannot be
used here: `applyCircuit` takes a `Circuit 5`, and list literals elaborate to
`List (List (Gate 5))`, which the rewriter's comparison does not identify. -/
theorem applyCircuit_evenPrepCircuit :
    applyCircuit evenPrepCircuit (allZeroState 5) = evenState := by
  have h0 : (0 : Fin 5) ≠ 4 := by decide
  have h1 : (1 : Fin 5) ≠ 4 := by decide
  have h2 : (2 : Fin 5) ≠ 4 := by decide
  have h3 : (3 : Fin 5) ≠ 4 := by decide
  have hflat : applyCircuit hCircuit (allZeroState 5) =
      applyLayer hLayer (allZeroState 5) := rfl
  have p0 : applyCircuit (cnotCircuit 0) (applyCircuit hCircuit (allZeroState 5)) =
      applyCNOT 0 4 (applyLayer hLayer (allZeroState 5)) :=
    (congrArg (applyCircuit (cnotCircuit 0)) hflat).trans (applyCircuit_cnotCircuit h0 _)
  have p1 : applyCircuit (cnotCircuit 1)
        (applyCircuit (cnotCircuit 0) (applyCircuit hCircuit (allZeroState 5))) =
      applyCNOT 1 4 (applyCNOT 0 4 (applyLayer hLayer (allZeroState 5))) :=
    (congrArg (applyCircuit (cnotCircuit 1)) p0).trans (applyCircuit_cnotCircuit h1 _)
  have p2 : applyCircuit (cnotCircuit 2)
        (applyCircuit (cnotCircuit 1) (applyCircuit (cnotCircuit 0) (applyCircuit hCircuit (allZeroState 5)))) =
      applyCNOT 2 4 (applyCNOT 1 4 (applyCNOT 0 4 (applyLayer hLayer (allZeroState 5)))) :=
    (congrArg (applyCircuit (cnotCircuit 2)) p1).trans (applyCircuit_cnotCircuit h2 _)
  have p3 : applyCircuit (cnotCircuit 3)
        (applyCircuit (cnotCircuit 2) (applyCircuit (cnotCircuit 1)
          (applyCircuit (cnotCircuit 0) (applyCircuit hCircuit (allZeroState 5))))) =
      applyCNOT 3 4 (applyCNOT 2 4 (applyCNOT 1 4 (applyCNOT 0 4 (applyLayer hLayer (allZeroState 5))))) :=
    (congrArg (applyCircuit (cnotCircuit 3)) p2).trans (applyCircuit_cnotCircuit h3 _)
  have last : applyCNOT 3 4 (applyCNOT 2 4 (applyCNOT 1 4 (applyCNOT 0 4
        (applyLayer [Gate.H 0, Gate.H 1, Gate.H 2, Gate.H 3] (allZeroState 5))))) = evenState :=
    (congrArg (applyCNOT 3 4) (congrArg (applyCNOT 2 4) (congrArg (applyCNOT 1 4)
      (congrArg (applyCNOT 0 4) applyLayer_H0123)))).trans (cState_chain.trans cState_full)
  exact (applyCircuit_append_eq _ _ _).trans
    ((congrArg (applyCircuit (cnotCircuit 3))
      ((applyCircuit_append_eq _ _ _).trans
        (congrArg (applyCircuit (cnotCircuit 2))
          ((applyCircuit_append_eq _ _ _).trans
            (congrArg (applyCircuit (cnotCircuit 1)) (applyCircuit_append_eq _ _ _)))))).trans
      (p3.trans last))

/-- **The counterexample distribution is the measurement distribution of the circuit.** -/
lemma normSq_evenState (x : BitString 5) : Complex.normSq (evenState x) = evenP x := by
  unfold evenState evenP
  by_cases h : parityWeight x = 0
  · rw [ite_eq_left h, ite_eq_left h, Complex.normSq_apply]
    simp
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    simp

end QuantumComplexityTheory.Shallow2DBoundary
