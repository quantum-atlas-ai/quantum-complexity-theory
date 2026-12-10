/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ConsumerRequirements
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The random projection test: rank one is never detected, rank at least two is detected with positive probability

Source: `DECIDE-COMPLEXITY-P18.md`, §3, theorem (3.1) (inventory label P18-3, T9.39).

**The claim of the source.** Let `B = B_S` be the cut matrix, with rows indexed by the basis states of `S` and
columns by the outcomes of `S^c`. For product states `φ_1, φ_2` let `w_j = B† φ_j` and `G_ij = ⟨w_i | w_j⟩`.
If `rank B = 1` the matrix `G` has rank one for every choice; if `rank B ≥ 2` then with probability one (over
Haar-random product states) `rank G ≥ 2`.

**What is formalised (the discrete version).** The computational basis states are product states. For a pair of
them `(i, j)` the images are the rows `w i`, `w j` of `B`, and `rank G ≥ 2` exactly when `w i`, `w j` are
linearly independent. Let `good B` be the set of pairs that are detected this way, under the uniform measure on
pairs:
* `rank_one` : if `rank B = 1`, no pair is detected (`(good B).card = 0`);
* `rank_ge_two` : if `2 ≤ rank B`, some pair is detected (`0 < (good B).card`), so with positive probability.

So the one-sided test never rejects a rank-one instance and detects a rank-two instance with positive
probability; the source's "probability one" is the continuous analogue of the second statement.

**Not formalised.** The Gram matrix itself (the equivalence between its rank and the independence of the
images), Haar measure on product states, and the algorithmic part (3.2) of the source.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.RandomProjectionTest

open scoped _root_.Matrix BigOperators
open Classical

noncomputable section

variable {N M : ℕ}

/-- The images of the product basis states: the rows of `B`. -/
def w (B : Matrix (Fin N) (Fin M) Complex) : Fin N → (Fin M → Complex) := fun i c => B i c

/-- The pairs of product states whose images are linearly independent (the pairs the test detects). -/
def good (B : Matrix (Fin N) (Fin M) Complex) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun q => LinearIndependent Complex ![w B q.1, w B q.2]

/-- The rank of `B` is the dimension of the space spanned by the rows. -/
lemma rank_eq_finrank_span_rows (B : Matrix (Fin N) (Fin M) Complex) :
    B.rank = Module.finrank Complex (Submodule.span Complex (Set.range (w B))) := by
  rw [Matrix.rank_eq_finrank_span_row]
  rfl

/-- Two linearly independent rows span a space of dimension two. -/
lemma finrank_span_pair {i j : Fin N} (B : Matrix (Fin N) (Fin M) Complex)
    (h : LinearIndependent Complex ![w B i, w B j]) :
    Module.finrank Complex (Submodule.span Complex (Set.range ![w B i, w B j])) = 2 := by
  rw [finrank_span_eq_card h]
  norm_num

/-- The space spanned by two rows is contained in the space spanned by all rows. -/
lemma span_pair_le {i j : Fin N} (B : Matrix (Fin N) (Fin M) Complex) :
    Submodule.span Complex (Set.range ![w B i, w B j]) ≤ Submodule.span Complex (Set.range (w B)) := by
  apply Submodule.span_le.2
  rintro x ⟨k, rfl⟩
  fin_cases k
  · exact Submodule.subset_span ⟨i, rfl⟩
  · exact Submodule.subset_span ⟨j, rfl⟩

/-- **Rank one is never detected.** -/
theorem rank_one (B : Matrix (Fin N) (Fin M) Complex) (h : B.rank = 1) : (good B).card = 0 := by
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  have hli := (Finset.mem_filter.1 hq).2
  have h1 := finrank_span_pair B hli
  have h2 := Submodule.finrank_mono (span_pair_le (i := q.1) (j := q.2) B)
  rw [rank_eq_finrank_span_rows B] at h
  omega

set_option linter.style.haveILetI false in
/-- **Rank at least two is detected by some pair.** -/
theorem rank_ge_two (B : Matrix (Fin N) (Fin M) Complex) (h : 2 ≤ B.rank) : 0 < (good B).card := by
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent Complex (Set.range (w B))
  letI : Fintype b := ((Set.finite_range (w B)).subset hbs).fintype
  have hcard : 1 < Fintype.card b := by
    have hspan' : Submodule.span Complex (b : Set (Fin M → Complex)) =
        Submodule.span Complex (Set.range (Subtype.val : b → (Fin M → Complex))) := by
      apply le_antisymm
      · apply Submodule.span_le.2
        intro x hx
        exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
      · apply Submodule.span_le.2
        rintro x ⟨y, hy⟩
        rw [← hy]
        exact Submodule.subset_span y.2
    have h2 : Module.finrank Complex (Submodule.span Complex (Set.range (w B))) ≤
        Module.finrank Complex (Submodule.span Complex (b : Set (Fin M → Complex))) := by
      rw [hbspan]
    have h3 : Module.finrank Complex (Submodule.span Complex (b : Set (Fin M → Complex))) = Fintype.card b := by
      rw [hspan']
      exact finrank_span_eq_card hbli
    rw [rank_eq_finrank_span_rows B] at h
    omega
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff_nontrivial.1 hcard
  obtain ⟨i, hi⟩ := hbs x.2
  obtain ⟨j, hj⟩ := hbs y.2
  have hli : LinearIndependent Complex ![w B i, w B j] := by
    let g : Fin 2 → b := fun k => if k = 0 then x else y
    have hgv : (Subtype.val ∘ g) = ![w B i, w B j] := by
      funext k
      fin_cases k <;> simp [g, hi, hj]
    have hg : Function.Injective g := by
      intro a a' ha
      fin_cases a <;> fin_cases a' <;> simp only [g] at ha
      · rfl
      · exact absurd ha hxy
      · exact absurd ha.symm hxy
      · rfl
    rw [← hgv]
    exact hbli.comp g hg
  exact Finset.card_pos.2 ⟨(i, j), by
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hli⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.RandomProjectionTest
