/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.DeltaStar

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.76, interface counting: the CMI chain over `k` contiguous segments

Source: `DELTA2D-P25.md` §3 (lemma P9.76, inventory label P25-2). For an exact matrix-product
decomposition with bond dimension `D`, let `C` have `k` maximal contiguous segments
`C_1 < ... < C_k` in the linear order; then for pairwise disjoint `A, B, C`

  `I_p(A : C | B) ≤ 2 (k + 1) log D`.

The proof splits the order into the `k + 1` gaps around the segments, writes
`A_j = A ∩ G_j`, applies the chain rule
`I(A_0 ... A_k : C | B) = Σ_j I(A_j : C | B, A_{<j})`, and bounds each term by
`I(A_j : C_{≤ j} | B, A_{<j}) + I(A_j : C_{> j} | B, A_{<j}, C_{≤ j}) ≤ 2 log D`
by the interface bound of `P9.75` (both conditions sit on one side of the interface `max A_j < min C`).

**What is formalised.**
* `classicalCMI_union_left`: the binary chain rule
  `I(A ∪ A' : C | B) = I(A : C | B) + I(A' : C | B ∪ A)` — an identity, only the unions are used
  (no subadditivity);
* `classicalCMI_union_right`: the same with the right slot split;
* `unionAll`, `chainSum`, `classicalCMI_chain`: the iterated chain rule over a finite list of pieces;
* `interface_counting`: if every piece contributes at most `2 log D`, the total is at most
  `2 (k + 1) log D` (the list has `k + 1` entries, one per gap);
* `interface_counting_segments`: the same with the length written as `k + 1`.

**Not formalised.** The interface bound `I(A_j : C | B) ≤ log D` of `P9.75` is used as a hypothesis
on each piece (`hpiece`); the bridge from the rank argument of `P9.75` to `classicalCMI` is not built
here. The geometric bookkeeping ("`k` maximal contiguous segments of `C` leave `k + 1` gaps") is not
formalised: the length of the list plays the role of the number of gaps. The site bookkeeping of the
source (columns vs qubits, the MPD itself) is not formalised.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.InterfaceCounting

open QuantumComplexityTheory.Shallow2DBoundary
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-! ## 1. The binary chain rule -/

/-- **The binary chain rule for the classical conditional mutual information.**
`I(A ∪ A' : C | B) = I(A : C | B) + I(A' : C | B ∪ A)`. -/
theorem classicalCMI_union_left (p : Prob n) (A A' B C : Finset (Fin n)) :
    classicalCMI p (A ∪ A') B C = classicalCMI p A B C + classicalCMI p A' (B ∪ A) C := by
  unfold classicalCMI
  have e1 : A' ∪ (B ∪ A) = (A ∪ A') ∪ B := by
    ext q; simp only [Finset.mem_union]; tauto
  have e2 : (B ∪ A) ∪ C = (A ∪ B) ∪ C := by
    ext q; simp only [Finset.mem_union]; tauto
  have e3 : B ∪ A = A ∪ B := Finset.union_comm B A
  rw [e1, e2, e3]
  ring

/-- **The binary chain rule with the right slot split**:
`I(A : C ∪ C' | B) = I(A : C | B) + I(A : C' | B ∪ C)`. -/
theorem classicalCMI_union_right (p : Prob n) (A B C C' : Finset (Fin n)) :
    classicalCMI p A B (C ∪ C') = classicalCMI p A B C + classicalCMI p A (B ∪ C) C' := by
  have s1 : classicalCMI p A B (C ∪ C') = classicalCMI p (C ∪ C') B A :=
    classicalCMI_symm p A B (C ∪ C')
  have s2 : classicalCMI p (C ∪ C') B A = classicalCMI p (C' ∪ C) B A := by
    rw [Finset.union_comm C C']
  have s2' : classicalCMI p (C' ∪ C) B A = classicalCMI p (C ∪ C') B A := by
    rw [Finset.union_comm C' C]
  have s3 : classicalCMI p (C ∪ C') B A = classicalCMI p C B A + classicalCMI p C' (B ∪ C) A :=
    classicalCMI_union_left p C C' B A
  have s4 : classicalCMI p C B A = classicalCMI p A B C := classicalCMI_symm p C B A
  have s5 : classicalCMI p C' (B ∪ C) A = classicalCMI p A (B ∪ C) C' :=
    classicalCMI_symm p C' (B ∪ C) A
  rw [s1, s2, s2', s3, s4, s5]

/-! ## 2. The iterated chain rule over a list of pieces -/

/-- The union of a list of sets. -/
def unionAll : List (Finset (Fin n)) → Finset (Fin n)
  | [] => ∅
  | s :: l => s ∪ unionAll l

@[simp] lemma unionAll_nil : unionAll ([] : List (Finset (Fin n))) = ∅ := rfl

@[simp] lemma unionAll_cons (s : Finset (Fin n)) (l : List (Finset (Fin n))) :
    unionAll (s :: l) = s ∪ unionAll l := rfl

/-- The chain sum `Σ_j I(A_j : C | B, A_{<j})`. -/
def chainSum (p : Prob n) (B C : Finset (Fin n)) : List (Finset (Fin n)) → ℝ
  | [] => 0
  | s :: l => classicalCMI p s B C + chainSum p (B ∪ s) C l

@[simp] lemma chainSum_nil (p : Prob n) (B C : Finset (Fin n)) :
    chainSum p B C ([] : List (Finset (Fin n))) = 0 := rfl

@[simp] lemma chainSum_cons (p : Prob n) (B C : Finset (Fin n)) (s : Finset (Fin n))
    (l : List (Finset (Fin n))) :
    chainSum p B C (s :: l) = classicalCMI p s B C + chainSum p (B ∪ s) C l := rfl

/-- **The iterated chain rule**: `I(A_0 ∪ ... ∪ A_k : C | B) = Σ_j I(A_j : C | B, A_{<j})`. -/
theorem classicalCMI_chain (p : Prob n) (B C : Finset (Fin n)) (As : List (Finset (Fin n))) :
    classicalCMI p (unionAll As) B C = chainSum p B C As := by
  induction As generalizing B with
  | nil =>
      simp only [unionAll_nil, chainSum_nil]
      exact classicalCMI_empty_left p B C
  | cons s l ih =>
      rw [unionAll_cons, chainSum_cons, classicalCMI_union_left p s (unionAll l) B C,
        ih (B ∪ s)]

/-! ## 3. Interface counting -/

/-- **Interface counting**: if every piece of a list of `k + 1` gaps contributes
`I(A_j : C | B, A_{<j}) ≤ 2 log D`, then the total interface term is at most
`2 (k + 1) log D`. -/
theorem interface_counting (p : Prob n) (B C : Finset (Fin n)) (As : List (Finset (Fin n)))
    {D : ℝ} (hpiece : ∀ s ∈ As, ∀ B' : Finset (Fin n), classicalCMI p s B' C ≤ 2 * Real.log D) :
    classicalCMI p (unionAll As) B C ≤ (As.length : ℝ) * (2 * Real.log D) := by
  rw [classicalCMI_chain]
  have hsum : chainSum p B C As ≤ (As.length : ℝ) * (2 * Real.log D) := by
    induction As generalizing B with
    | nil => simp
    | cons s l ih =>
        rw [chainSum_cons, List.length_cons]
        push_cast
        have hs : classicalCMI p s B C ≤ 2 * Real.log D := hpiece s (List.mem_cons_self) B
        have hl : chainSum p (B ∪ s) C l ≤ (l.length : ℝ) * (2 * Real.log D) :=
          ih (B ∪ s) (fun t ht B' => hpiece t (List.mem_cons_of_mem s ht) B')
        nlinarith
  exact hsum

/-- **Interface counting with `k` contiguous segments**: `k` maximal contiguous segments leave
`k + 1` gaps, so with one piece per gap the interface term is at most `2 (k + 1) log D`. -/
theorem interface_counting_segments (p : Prob n) (B C : Finset (Fin n)) (As : List (Finset (Fin n)))
    (k : ℕ) (hlen : As.length = k + 1) {D : ℝ}
    (hpiece : ∀ s ∈ As, ∀ B' : Finset (Fin n), classicalCMI p s B' C ≤ 2 * Real.log D) :
    classicalCMI p (unionAll As) B C ≤ 2 * ((k : ℝ) + 1) * Real.log D := by
  have h := interface_counting p B C As hpiece
  rw [hlen] at h
  push_cast at h
  nlinarith

end
