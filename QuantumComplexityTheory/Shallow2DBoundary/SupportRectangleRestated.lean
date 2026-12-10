import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.SupportCover
import QuantumComplexityTheory.Shallow2DBoundary.SingleCrossing

/-!

# shallow-2d formalization: P38-1, the support-rectangle lemma restated

Source: the research draft, §2.1,
lemma P38-1 ("支撑矩形（P34-1 的重述）"), inventory row `P38-1`, which restates
`P9.132` (`Valt/SupportRectangle.lean`). The lemma has three numbered items:

1. `rank(K ∘ B) ≤ r ⇒ Ω = supp B` is covered by at most `r` rectangles
   `A_i × B_i`;
2. at `r = 1`, `Ω` itself is a rectangle;
3. if `Ω = A × B` is a rectangle and `K|_{A × B} = α(a)β(b)`, then
   `rank(K ∘ B) = rank B`.

The entrywise product `K ∘ B` of the source is `K ⊙ B` (`Matrix.hadamard`) in
this development.

Restatement status:

* item 1 is `support_cover_of_low_rank_hadamard`, the P34-1 form already proved
  as `supportCoveredBy_of_hadamard_rank_le` in `SupportCover.lean` (the general
  `rank ≤ r` cover, recorded there as separate from the rank-one `P9.132` row);
* item 2 is `support_rectangle_of_rank_one_restated`, verbatim
  `support_rectangle_of_rank_one` from `Basic.lean` (the formalized core of
  `P9.132`);
* item 3 is `rank_hadamard_eq_rank_of_rectangular_support`. It is not a
  corollary of the other two: it is the "矩形 + `K` 因子化 ⇒ 秩不变" direction.
  The source's proof reads it as a **nonzero** diagonal rescaling
  `diag(α) B diag(β)`; the statement below makes that hypothesis explicit
  (`hu`, `hv`), since a vanishing factor would zero out a whole row or column
  and change the rank. The matrix identity itself only needs the factorization
  on the rectangle, because `B` vanishes outside it.

Not claimed here: the rank-`r` Boolean-rectangle-cover refinement beyond item 1,
minimality or uniqueness of the covering number, any converse of item 3, or the
`P38-3`–`P38-11` statements that consume these lemmas.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped Matrix

noncomputable section

/-! ### P38-1(1): low rank forces a bounded rectangle cover -/

/-- **P38-1(1).** If `K` is nowhere zero and `K ⊙ B` has rank at most `r`, then
the support `Ω = supp B` is covered by at most `r` combinatorial rectangles.

This is exactly `supportCoveredBy_of_hadamard_rank_le` (`SupportCover.lean`),
restated here under the numbering of the P38 source document. -/
theorem support_cover_of_low_rank_hadamard {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (B K : Matrix α β ℂ)
    (hK : ∀ a b, K a b ≠ 0) (r : ℕ) (h : (K ⊙ B).rank ≤ r) :
    SupportCoveredBy B r :=
  supportCoveredBy_of_hadamard_rank_le B K hK r h

/-! ### P38-1(2): rank one makes the support itself a rectangle -/

/-- **P38-1(2).** If `K` is nowhere zero and `K ⊙ B` has rank one, then the
support of `B` is the rectangle `A × C` cut out by the nonzero entries of the
rank-one factorization.

This is verbatim `support_rectangle_of_rank_one` (`Basic.lean`), the formalized
rank-one case of `P9.132`. -/
theorem support_rectangle_of_rank_one_restated {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (B K : Matrix α β ℂ)
    (hK : ∀ a b, K a b ≠ 0) (hrank : (K ⊙ B).rank = 1) :
    ∃ A : Finset α, ∃ C : Finset β,
      ∀ a b, B a b ≠ 0 ↔ a ∈ A ∧ b ∈ C :=
  support_rectangle_of_rank_one B K hK hrank

/-! ### P38-1(3): a factored weight on a rectangular support preserves the rank -/

/-- **P38-1(3).** If the support of `B` is the rectangle `A × C` and the weight
matrix factorizes on that rectangle as `K a b = u a * v b` with nonzero factors,
then `rank(K ⊙ B) = rank B`.

The nonzero hypotheses `hu` and `hv` are the source's "非零对角缩放": on the
rectangle `K ⊙ B` agrees with `diag(u) · B · diag(v)`, and a nonzero diagonal
rescaling does not change the rank. Outside the rectangle `B` vanishes, so no
condition on `u`, `v` is needed there; the proof extends them by `1` to apply
`rank_diag_scale` (`SingleCrossing.lean`). -/
theorem rank_hadamard_eq_rank_of_rectangular_support {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] (B K : Matrix α β ℂ)
    (A : Finset α) (C : Finset β)
    (hsupp : ∀ a b, B a b ≠ 0 ↔ a ∈ A ∧ b ∈ C)
    (u : α → ℂ) (v : β → ℂ) (hu : ∀ a ∈ A, u a ≠ 0) (hv : ∀ b ∈ C, v b ≠ 0)
    (hK : ∀ a b, a ∈ A → b ∈ C → K a b = u a * v b) :
    (K ⊙ B).rank = B.rank := by
  classical
  -- Entrywise identity: on the rectangle the factorization applies, and outside
  -- it `B` vanishes, so the two sides agree for *any* extension of `u`, `v`.
  have hfun : ∀ a b, K a b * B a b = (if a ∈ A then u a else 1) * B a b *
      (if b ∈ C then v b else 1) := by
    intro a b
    by_cases ha : a ∈ A
    · by_cases hb : b ∈ C
      · rw [ite_eq_left ha, ite_eq_left hb, hK a b ha hb]
        ring
      · have h0 : B a b = 0 := by
          by_contra hne
          exact hb ((hsupp a b).mp hne).2
        rw [ite_eq_left ha, ite_eq_right hb, h0]
        ring
    · have h0 : B a b = 0 := by
        by_contra hne
        exact ha ((hsupp a b).mp hne).1
      rw [ite_eq_right ha, h0]
      by_cases hb : b ∈ C <;> simp [hb]
  have hmat : K ⊙ B =
      (fun a b => (if a ∈ A then u a else 1) * B a b *
        (if b ∈ C then v b else 1) : Matrix α β ℂ) := by
    ext a b
    rw [Matrix.hadamard_apply]
    exact hfun a b
  have hu' : ∀ a, (if a ∈ A then u a else 1) ≠ 0 := by
    intro a
    by_cases ha : a ∈ A
    · rw [ite_eq_left ha]
      exact hu a ha
    · rw [ite_eq_right ha]
      norm_num
  have hv' : ∀ b, (if b ∈ C then v b else 1) ≠ 0 := by
    intro b
    by_cases hb : b ∈ C
    · rw [ite_eq_left hb]
      exact hv b hb
    · rw [ite_eq_right hb]
      norm_num
  rw [hmat, rank_diag_scale B (fun a => if a ∈ A then u a else 1)
    (fun b => if b ∈ C then v b else 1) hu' hv']

end

end QuantumComplexityTheory.Shallow2DBoundary
