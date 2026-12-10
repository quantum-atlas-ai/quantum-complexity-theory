import QuantumComplexityTheory.Shallow2DBoundary.GraphStabilizer

/-!

# shallow-2d formalization: the product action of stabilizer generators

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `GraphStabilizer.lean`, which proves the
single identity `stabilizerGen G i (graphState G) = graphState G`, and records that a
*finite product* of such generators still fixes the graph state.

* §1 the product action `stabilizerProd G T`: apply `stabilizerGen G i` for every
  `i ∈ T`, in increasing order of the index, to a state; the empty set and a singleton
  (`stabilizerProd_empty`, `stabilizerProd_singleton`);
* §2 the general fixpoint lemma `foldl_stabilizerGen_of_fixes`: if every generator in a
  list fixes `ψ`, then the folded product fixes `ψ`, and its finset form
  `stabilizerProd_eq_of_forall_fixes`.  The proof only uses that each generator fixes the
  *same* state `ψ`; it does **not** need generators of different vertices to commute;
* §3 `stabilizerProd_graphState`: a product of stabilizer generators fixes the graph
  state, together with the pointwise form `stabilizerProd_graphState_apply`;
* §4 `stabilizerGen_sq`: one generator is its own inverse, via
  `stabilizerSign_mul_flip` (`stabilizerGen_sq`, `stabilizerGen_involutive`).

Boundary: this is a product-action layer only.  It does **not** define the stabilizer
*group* (no closure under multiplication, no independence, no order, no generation of a
subgroup), it does not prove that generators of different vertices commute, and it does
not treat Pauli expectation values, the minimum weight of a stabilizer element, or
`t_×`.  Nothing here is claimed as `P9.116`, `P9.117`, `P9.118` or `P9.141`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. The product action -/

/-- **The product action** of a finite set of stabilizer generators: apply
`stabilizerGen G i` for every `i ∈ T`, in increasing order of the index `i`. -/
def stabilizerProd {n : ℕ} (G : Finset (Fin n × Fin n)) (T : Finset (Fin n)) :
    State n → State n :=
  fun ψ => (T.sort (· ≤ ·)).foldl (fun ψ i => stabilizerGen G i ψ) ψ

/-- The product action is the fold of the generator over the sorted index list. -/
lemma stabilizerProd_apply {n : ℕ} (G : Finset (Fin n × Fin n)) (T : Finset (Fin n))
    (ψ : State n) :
    stabilizerProd G T ψ = (T.sort (· ≤ ·)).foldl (fun ψ i => stabilizerGen G i ψ) ψ :=
  rfl

/-- The product over the empty set acts as the identity. -/
@[simp] lemma stabilizerProd_empty {n : ℕ} (G : Finset (Fin n × Fin n)) (ψ : State n) :
    stabilizerProd G ∅ ψ = ψ := by
  rw [stabilizerProd_apply]
  simp

/-- The product over a singleton is the single generator. -/
lemma stabilizerProd_singleton {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n)
    (ψ : State n) : stabilizerProd G {i} ψ = stabilizerGen G i ψ := by
  rw [stabilizerProd_apply]
  simp

/-! ## 2. A folded product fixes every state that all its generators fix -/

/-- **List form.**  If every generator in the list `l` fixes the state `ψ`, then the
folded product over `l` fixes `ψ`.  The head of the list is applied first, and after that
only fixed points are revisited, so no commutation of the generators is needed. -/
lemma foldl_stabilizerGen_of_fixes {n : ℕ} (G : Finset (Fin n × Fin n)) (l : List (Fin n))
    (ψ : State n) (h : ∀ i ∈ l, stabilizerGen G i ψ = ψ) :
    l.foldl (fun ψ i => stabilizerGen G i ψ) ψ = ψ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, h a (by simp)]
    exact ih (fun i hi => h i (by simp [hi]))

/-- **Finset form.**  If every generator indexed by `T` fixes the state `ψ`, then the
product action `stabilizerProd G T` fixes `ψ`. -/
lemma stabilizerProd_eq_of_forall_fixes {n : ℕ} (G : Finset (Fin n × Fin n))
    (T : Finset (Fin n)) {ψ : State n} (h : ∀ i ∈ T, stabilizerGen G i ψ = ψ) :
    stabilizerProd G T ψ = ψ := by
  rw [stabilizerProd_apply]
  exact foldl_stabilizerGen_of_fixes G (T.sort (· ≤ ·)) ψ
    (fun i hi => h i ((Finset.mem_sort (· ≤ ·)).mp hi))

/-! ## 3. The product action fixes the graph state -/

/-- **A product of stabilizer generators fixes the graph state.**  Every generator fixes
`graphState G` by `stabilizerGen_graphState`, so any finite product does too; no
commutation of generators of different vertices is used. -/
theorem stabilizerProd_graphState {n : ℕ} (G : Finset (Fin n × Fin n))
    (T : Finset (Fin n)) :
    stabilizerProd G T (graphState G) = graphState G :=
  stabilizerProd_eq_of_forall_fixes G T (fun i _ => stabilizerGen_graphState G i)

/-- **Pointwise form** of `stabilizerProd_graphState`. -/
theorem stabilizerProd_graphState_apply {n : ℕ} (G : Finset (Fin n × Fin n))
    (T : Finset (Fin n)) (x : BitString n) :
    stabilizerProd G T (graphState G) x = graphState G x := by
  rw [stabilizerProd_graphState]

/-! ## 4. One generator is its own inverse -/

/-- The sign attached by `X_i` to one edge does not see the value of bit `i`. -/
lemma czFlipSign_flip {n : ℕ} (e : Fin n × Fin n) (i : Fin n) (x : BitString n) :
    czFlipSign e i (flipBit i x) = czFlipSign e i x := by
  unfold czFlipSign
  by_cases h1 : e.1 = i
  · by_cases h2 : e.2 = i
    · simp [h1, h2]
    · simp [h1, h2, flipBit_apply_of_ne h2]
  · by_cases h2 : e.2 = i
    · simp [h1, h2, flipBit_apply_of_ne h1]
    · simp [h1, h2]

/-- The whole sign layer of the generator is unchanged by flipping bit `i`. -/
lemma stabilizerSign_flip {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n)
    (x : BitString n) :
    stabilizerSign G i (flipBit i x) = stabilizerSign G i x := by
  unfold stabilizerSign
  exact Finset.prod_congr rfl (fun e _ => czFlipSign_flip e i x)

/-- The sign layer taken at `x` and at the flipped string `flipBit i x` multiply to
one, since each is its own inverse and they agree. -/
lemma stabilizerSign_mul_flip {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n)
    (x : BitString n) :
    stabilizerSign G i x * stabilizerSign G i (flipBit i x) = 1 := by
  rw [stabilizerSign_flip G i x, stabilizerSign_mul_self]

/-- **A stabilizer generator is its own inverse**: applying it twice returns the
original state. -/
theorem stabilizerGen_sq {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n) (ψ : State n) :
    stabilizerGen G i (stabilizerGen G i ψ) = ψ := by
  funext x
  rw [stabilizerGen_apply, stabilizerGen_apply, flipBit_involutive, ← mul_assoc,
    stabilizerSign_mul_flip, one_mul]

/-- `stabilizerGen G i` is an involution on states. -/
lemma stabilizerGen_involutive {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n) :
    Function.Involutive (stabilizerGen G i) :=
  fun ψ => stabilizerGen_sq G i ψ

end

end QuantumComplexityTheory.Shallow2DBoundary
