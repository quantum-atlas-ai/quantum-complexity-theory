/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.SingleCrossingFormula

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The yes-predicate of `K_single` is a monotone read-once 2-CNF

Source: `VALT-CLOSURE-P38.md`, §3.4, proposition P38-8 (inventory label P38-8).

**The claim of the source.** In `K_single`, with `M` the crossing matching and the pinned bits `x_q = [|P_q| = 1]`,
`[rank B_S = 1] = ⋀_{(u,v) ∈ M} (x_u ∨ x_v)`. So the predicate is a monotone read-once 2-CNF: depth 2, size at
most `n`, computable in time `O(n)`, in (non-uniform) `AC⁰`, decision-tree complexity at most `n`. Consequently it
cannot express parity or majority.

**What is formalised.**
* `(3.3)` (`rank_one_iff`): the cut rank is one exactly when every crossing edge has a pinned endpoint. This is
  the rank formula of the item P9.135 (`rank_cutMatrix_eq_one_iff`) read through the pinned bit: a nonempty local
  support has one or two elements, so "not free" is "pinned" (`card_ne_two_iff`).
* **Monotone** (`yes_mono`): turning a bit from `0` to `1` keeps a yes-instance a yes-instance.
* **Read once** (`read_once`): in a matching every qubit is an endpoint of at most one clause.
* **Size at most `n`** (`size_le`): a matching on `n` qubits has at most `n` clauses.
* **Not parity** (`not_parity`): with a crossing edge present, the predicate is not "the number of ones is odd":
  the all-ones assignment and the assignment with that edge's two endpoints set to `0` have the same parity and
  different yes-values.
* **Not majority** (`not_majority`): for `n ≥ 4` it is not "at least half of the bits are `1`": the same second
  assignment is a majority but not a yes-instance.

**Not formalised.** Membership in `AC⁰`, the decision-tree bound, and the corollaries about reductions (they
quote `PARITY ∉ AC⁰`, a theorem of circuit complexity).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.MonotoneTwoCNF

open scoped Matrix
open QuantumComplexityTheory.Shallow2DBoundary (Matching Pu cutMatrix applyCZLayer localProductState)

noncomputable section

variable {n : ℕ}

/-- The pinned bit of the source: `x_q = [|P_q| = 1]`. -/
def pinned (u : (q : Fin n) → Bool → ℂ) (q : Fin n) : Bool := decide ((Pu u q).card = 1)

/-- The yes-predicate on pinned bits: every crossing edge has a pinned endpoint. -/
def yesP (u : (q : Fin n) → Bool → ℂ) (M : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ M, pinned u e.1 = true ∨ pinned u e.2 = true

/-- The yes-predicate on an assignment of bits (the truth-table form): a monotone 2-CNF. -/
def yes (M : Finset (Fin n × Fin n)) (x : Fin n → Bool) : Prop := ∀ e ∈ M, x e.1 = true ∨ x e.2 = true

/-- A nonempty local support has one or two elements: so "not free" is "pinned". -/
lemma card_ne_two_iff {s : Finset Bool} (h : s.Nonempty) : ¬ s.card = 2 ↔ s.card = 1 := by
  have h1 : s.card ≤ 2 := by simpa using Finset.card_le_univ s
  have h0 : 1 ≤ s.card := Finset.Nonempty.card_pos h
  omega

/-- **(3.3)**: the cut rank is one exactly when every crossing edge has a pinned endpoint. -/
theorem rank_one_iff (S : Finset (Fin n)) (M : Finset (Fin n × Fin n)) (u : (q : Fin n) → Bool → ℂ)
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M) (hu : ∀ q, (Pu u q).Nonempty) :
    (cutMatrix (applyCZLayer M (localProductState u)) S).rank = 1 ↔ yesP u M := by
  rw [rank_cutMatrix_eq_one_iff S M u hcross hmatch hu]
  constructor
  · intro h e he
    by_cases h2 : (Pu u e.1).card = 2
    · right
      rw [pinned, decide_eq_true_iff]
      exact (card_ne_two_iff (hu e.2)).mp fun hc => h e he ⟨h2, hc⟩
    · left
      rw [pinned, decide_eq_true_iff]
      exact (card_ne_two_iff (hu e.1)).mp h2
  · intro h e he hp
    have h1 := h e he
    rcases h1 with hp1 | hp2
    · rw [pinned, decide_eq_true_iff] at hp1
      omega
    · rw [pinned, decide_eq_true_iff] at hp2
      omega

/-- The pinned form and the truth-table form agree. -/
lemma yesP_iff (u : (q : Fin n) → Bool → ℂ) (M : Finset (Fin n × Fin n)) : yesP u M ↔ yes M (pinned u) := Iff.rfl

/-- **Monotone.** -/
theorem yes_mono (M : Finset (Fin n × Fin n)) {x y : Fin n → Bool} (h : ∀ q, x q = true → y q = true)
    (hy : yes M x) : yes M y := by
  intro e he
  rcases hy e he with h1 | h2
  · exact Or.inl (h _ h1)
  · exact Or.inr (h _ h2)

/-- **Read once**: in a matching every qubit is an endpoint of at most one clause. -/
theorem read_once {M : Finset (Fin n × Fin n)} (hmatch : Matching M) (q : Fin n) :
    (M.filter fun e => q = e.1 ∨ q = e.2).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e he f hf
  have heM : e ∈ M := (Finset.mem_filter.mp he).1
  have hfM : f ∈ M := (Finset.mem_filter.mp hf).1
  simp only [Finset.mem_filter] at he hf
  rcases he.2 with h | h
  · rcases hf.2 with h' | h'
    · exact hmatch e heM f hfM (Or.inl (h.symm.trans h'))
    · exact hmatch e heM f hfM (Or.inr (Or.inl (h.symm.trans h')))
  · rcases hf.2 with h' | h'
    · exact hmatch e heM f hfM (Or.inr (Or.inr (Or.inl (h.symm.trans h'))))
    · exact hmatch e heM f hfM (Or.inr (Or.inr (Or.inr (h.symm.trans h'))))

/-- **Size at most `n`**: a matching on `n` qubits has at most `n` clauses. -/
theorem size_le {M : Finset (Fin n × Fin n)} (hmatch : Matching M) : M.card ≤ n := by
  have h1 : M.card ≤ (Finset.univ.filter fun q => ∃ e ∈ M, e.1 = q).card :=
    Finset.card_le_card_of_injOn (fun e => e.1)
      (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, he, rfl⟩⟩)
      (fun e he f hf h => hmatch e he f hf (Or.inl h))
  exact le_trans h1 (by simpa using Finset.card_le_univ (Finset.univ.filter (fun q => ∃ e ∈ M, e.1 = q)))

/-- The number of ones of an assignment. -/
def cnt (x : Fin n → Bool) : ℕ := (Finset.univ.filter fun q => x q = true).card

/-- The all-ones assignment has `n` ones and is a yes-instance. -/
lemma all_true (M : Finset (Fin n × Fin n)) : yes M (fun _ : Fin n => true) ∧ cnt (fun _ : Fin n => true) = n := by
  refine ⟨fun e _ => Or.inl rfl, ?_⟩
  simp [cnt]

/-- The assignment with the two endpoints of `e` set to `0`: `n - 2` ones; it fails exactly at the edges whose
endpoints meet those of `e`. -/
lemma zero_two (e : Fin n × Fin n) (h : e.1 ≠ e.2) :
    cnt (fun q => !(q = e.1 || q = e.2)) = n - 2 := by
  have hset : Finset.univ.filter (fun q => !(q = e.1 || q = e.2)) = (Finset.univ : Finset (Fin n)) \ {e.1, e.2} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases h1 : q = e.1 <;> by_cases h2 : q = e.2 <;> simp [h1, h2]
  rw [cnt, hset]
  have h2 : ({e.1, e.2} : Finset (Fin n)).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using h), Finset.card_singleton]
  have h3 := Finset.card_sdiff_add_card_inter (s := (Finset.univ : Finset (Fin n))) (t := {e.1, e.2})
  rw [Finset.univ_inter, h2] at h3
  simp only [Finset.card_univ, Fintype.card_fin] at h3
  omega

/-- The two endpoints of a crossing edge are distinct, and `n ≥ 2`. -/
lemma endpoints_distinct (S : Finset (Fin n)) {M : Finset (Fin n × Fin n)}
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) {e : Fin n × Fin n} (heM : e ∈ M) : e.1 ≠ e.2 ∧ 2 ≤ n := by
  have hne : e.1 ≠ e.2 := by
    intro h
    obtain ⟨h1, h2⟩ := hcross e heM
    rw [h] at h1
    exact h2 h1
  refine ⟨hne, ?_⟩
  have hsub : ({e.1, e.2} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton] at h2
  simpa [Finset.card_univ] using h2

/-- **The predicate is not parity.** With a crossing edge present, it is not "the number of ones is odd". -/
theorem not_parity (S : Finset (Fin n)) {M : Finset (Fin n × Fin n)} (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (he : M.Nonempty) : ¬ (∀ x, yes M x ↔ cnt x % 2 = 1) := by
  obtain ⟨e, heM⟩ := he
  obtain ⟨hne, hn⟩ := endpoints_distinct S hcross heM
  intro hpar
  obtain ⟨hy, hcy⟩ := all_true M
  have hpy := (hpar (fun _ : Fin n => true)).mp hy
  rw [hcy] at hpy
  have hx : ¬ yes M (fun q => !(q = e.1 || q = e.2)) := by
    intro hy
    have h := hy e heM
    simp at h
  have hno := (hpar (fun q => !(q = e.1 || q = e.2))).not.mp hx
  rw [zero_two e hne] at hno
  omega

/-- **The predicate is not majority** (for `n ≥ 4`): it is not "at least half of the bits are `1`". -/
theorem not_majority (S : Finset (Fin n)) {M : Finset (Fin n × Fin n)} (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (he : M.Nonempty) (hn : 4 ≤ n) : ¬ (∀ x, yes M x ↔ 2 * cnt x ≥ n) := by
  obtain ⟨e, heM⟩ := he
  obtain ⟨hne, h2⟩ := endpoints_distinct S hcross heM
  intro hmaj
  have hx : ¬ yes M (fun q => !(q = e.1 || q = e.2)) := by
    intro hy
    have h := hy e heM
    simp at h
  have hge := (hmaj (fun q => !(q = e.1 || q = e.2))).not.mp hx
  rw [zero_two e hne] at hge
  omega

end

end QuantumComplexityTheory.Shallow2DBoundary.MonotoneTwoCNF
