import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic

/-!

# shallow-2d formalization: the support of a low-rank matrix is a rectangle cover

This file generalizes the rank-one support-rectangle lemma
(`support_rectangle_of_rank_one` in `Basic.lean`, the rank-one case of P34-1) from
rank `1` to rank at most `r`.

* `SupportCoveredBy B r` says that the support of `B` is covered by at most `r`
  combinatorial rectangles `A × C` with `A : Finset α` and `C : Finset β`.
* `exists_sum_vecMulVec_eq_rank` supplies the decomposition that Mathlib v4.35.0
  lacks: every complex matrix is a sum of `M.rank` rank-one matrices
  `Matrix.vecMulVec (u k) (v k)`.
* `supportCoveredBy_of_sum_vecMulVec` covers the support of such a sum by the
  `d` rectangles `{a | u k a ≠ 0} × {b | v k b ≠ 0}`.
* `supportCoveredBy_of_rank_le` proves the general statement
  `M.rank ≤ r → SupportCoveredBy M r` for a complex matrix `M`.
* `supportCoveredBy_of_hadamard_rank_le` is the P34-1 form with the entrywise
  (Hadamard) product: if `K` is nowhere zero and `(K ⊙ B).rank ≤ r`, then the
  support of `B` is covered by `r` rectangles.

The decomposition is extracted from a basis `e_0, …, e_{d-1}` of the column space of
`M` (whose dimension `d` is `M.rank` by definition), by writing every column as
`M.col j = ∑ k, c_{j,k} • e_k` and reading off `M = ∑ k, vecMulVec e_k c_{·,k}`.
Every nonzero entry of such a sum has a nonzero `e_k i` and a nonzero `c_{j,k}` for
some `k`, which is exactly membership in the `k`-th rectangle.

The conclusion is deliberately one-directional: the cover only says that every
nonzero entry of `B` lies inside one of the rectangles, not that every point of a
rectangle is a nonzero entry. The rank-one case in `Basic.lean` is stronger in this
respect: there the support is *exactly* a rectangle `A × C`
(`support_rectangle_of_rank_one`), and `supportCoveredBy_of_rank_one` below records
that this exact rectangle also gives a one-rectangle cover.

Not claimed here: any converse of these statements, a minimality or uniqueness
statement for the covering number, or a refinement of the cover (e.g. disjoint rows
or columns across rectangles).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped Matrix

noncomputable section

variable {α β : Type*}

/-- The support of `B` is covered by at most `r` combinatorial rectangles: there is
a finite family `R` of at most `r` pairs of finsets `(A, C)` such that every nonzero
entry of `B` lies in one of the rectangles `A × C`. -/
def SupportCoveredBy (B : Matrix α β ℂ) (r : ℕ) : Prop :=
  ∃ R : Finset (Finset α × Finset β), R.card ≤ r ∧
    ∀ a b, B a b ≠ 0 → ∃ A C, (A, C) ∈ R ∧ a ∈ A ∧ b ∈ C

/-- A cover by `r` rectangles is also a cover by any larger number of rectangles. -/
theorem SupportCoveredBy.mono {B : Matrix α β ℂ} {r r' : ℕ} (h : r ≤ r')
    (hc : SupportCoveredBy B r) : SupportCoveredBy B r' := by
  obtain ⟨R, hR, hcov⟩ := hc
  exact ⟨R, hR.trans h, hcov⟩

/-- A cover by zero rectangles exists exactly for the zero matrix. -/
theorem supportCoveredBy_zero_iff (B : Matrix α β ℂ) :
    SupportCoveredBy B 0 ↔ ∀ a b, B a b = 0 := by
  constructor
  · rintro ⟨R, hR, hcov⟩ a b
    by_contra hne
    obtain ⟨A, C, hmem, _⟩ := hcov a b hne
    have h0 : R = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hR)
    rw [h0] at hmem
    simp at hmem
  · intro h
    refine ⟨∅, by simp, fun a b hne => ?_⟩
    exact absurd (h a b) hne

/-- **A matrix of rank `d` is a sum of `d` rank-one matrices.**

Mathlib v4.35.0 has no `rank ≤ r → M = ∑ k < r, vecMulVec u_k v_k`, and
`Matrix.exists_rank_normal_form` only covers square matrices. The decomposition is
therefore extracted from a basis of the column space: with `e_0, …, e_{d-1}` such a
basis (`d = M.rank` by definition of `Matrix.rank`), every column is
`M.col j = ∑ k, c_{j,k} • e_k`, hence `M = ∑ k, vecMulVec e_k (c_{·,k})`.

The vectors `u k` are the basis vectors of the column space and `v k` collects the
coefficients of `e_k` across the columns, so `vecMulVec (u k) (v k)` is a genuine
rank-one matrix (possibly zero when a basis vector is never used). -/
theorem exists_sum_vecMulVec_eq_rank {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) :
    ∃ (u : Fin M.rank → α → ℂ) (v : Fin M.rank → β → ℂ),
      M = ∑ k, Matrix.vecMulVec (u k) (v k) := by
  classical
  -- The column space of `M`, whose dimension is `M.rank` by definition.
  let V : Submodule ℂ (α → ℂ) := LinearMap.range M.mulVecLin
  have hdim : Module.finrank ℂ V = M.rank := rfl
  -- A basis of the column space, indexed by `Fin M.rank`.
  let bV : Module.Basis (Fin M.rank) ℂ V := Module.finBasisOfFinrankEq ℂ V hdim
  -- Every column of `M` lies in the column space.
  have hcol : ∀ j : β, M.col j ∈ V := fun j =>
    ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩
  refine ⟨fun k => (bV k : α → ℂ), fun k j => bV.repr ⟨M.col j, hcol j⟩ k, ?_⟩
  ext i j
  have h := congrFun
    (congrArg Subtype.val (bV.sum_repr (⟨M.col j, hcol j⟩ : V))) i
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.col_apply] at h
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **The support of a sum of rank-one matrices is a rectangle cover.** If
`M = ∑ k, vecMulVec (u k) (v k)` with `d` summands and `d ≤ r`, then the support of
`M` is covered by the `d` rectangles `{a | u k a ≠ 0} × {b | v k b ≠ 0}`. -/
theorem supportCoveredBy_of_sum_vecMulVec {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β ℂ) (r : ℕ) {d : ℕ} (hd : d ≤ r)
    {u : Fin d → α → ℂ} {v : Fin d → β → ℂ}
    (hM : M = ∑ k, Matrix.vecMulVec (u k) (v k)) : SupportCoveredBy M r := by
  classical
  refine ⟨(Finset.univ : Finset (Fin d)).image (fun k =>
      (Finset.univ.filter (fun a => u k a ≠ 0),
       Finset.univ.filter (fun b => v k b ≠ 0))), ?_, ?_⟩
  · calc ((Finset.univ : Finset (Fin d)).image _).card
        ≤ Fintype.card (Fin d) := Finset.card_image_le
      _ = d := Fintype.card_fin _
      _ ≤ r := hd
  · intro a b hab
    have hsum : ∑ k, u k a * v k b ≠ 0 := by
      intro h0
      apply hab
      rw [hM, Matrix.sum_apply]
      simpa only [Matrix.vecMulVec_apply] using h0
    -- Some rank-one summand must contribute a nonzero entry at `(a, b)`.
    have hex : ∃ k, u k a ≠ 0 ∧ v k b ≠ 0 := by
      by_contra hc
      apply hsum
      exact Finset.sum_eq_zero fun k _ => by
        by_cases h1 : u k a = 0
        · simp [h1]
        · have h2 : v k b = 0 := by
            by_contra h2
            exact hc ⟨k, h1, h2⟩
          simp [h2]
    obtain ⟨k, h1, h2⟩ := hex
    refine ⟨_, _, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, ?_, ?_⟩
    · simpa using h1
    · simpa using h2

/-- **Low-rank supports are rectangle covers.** A complex matrix of rank at most `r`
has its support covered by at most `r` rectangles: decompose it into `M.rank ≤ r`
rank-one summands (`exists_sum_vecMulVec_eq_rank`) and cover by their supports. -/
theorem supportCoveredBy_of_rank_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β ℂ) (r : ℕ) (h : M.rank ≤ r) :
    SupportCoveredBy M r := by
  obtain ⟨u, v, hM⟩ := exists_sum_vecMulVec_eq_rank M
  exact supportCoveredBy_of_sum_vecMulVec M r h hM

/-- **P34-1, rank at most `r`.** If `K` is nowhere zero and `K ⊙ B` has rank at most
`r`, then the support of `B` is covered by at most `r` rectangles.

The nowhere-zero hypothesis is exactly what makes `K ⊙ B` and `B` have the same
nonzeros, entry by entry. -/
theorem supportCoveredBy_of_hadamard_rank_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (B K : Matrix α β ℂ) (hK : ∀ a b, K a b ≠ 0)
    (r : ℕ) (h : (K ⊙ B).rank ≤ r) : SupportCoveredBy B r := by
  obtain ⟨R, hR, hcov⟩ := supportCoveredBy_of_rank_le (K ⊙ B) r h
  refine ⟨R, hR, fun a b hne => hcov a b ?_⟩
  rw [Matrix.hadamard_apply]
  exact mul_ne_zero (hK a b) hne

/-- The rank-one case of P34-1, as a one-rectangle cover. This is weaker than
`support_rectangle_of_rank_one`, which exhibits the support itself as a rectangle. -/
theorem supportCoveredBy_of_rank_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (B K : Matrix α β ℂ) (hK : ∀ a b, K a b ≠ 0)
    (h : (K ⊙ B).rank = 1) : SupportCoveredBy B 1 :=
  supportCoveredBy_of_hadamard_rank_le B K hK 1 h.le

/-- **Sanity check of the two formulations at rank one.** The exact rectangle
`A × C` of `support_rectangle_of_rank_one` gives a one-rectangle cover. -/
theorem supportCoveredBy_of_support_rectangle {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {B : Matrix α β ℂ} {A : Finset α} {C : Finset β}
    (h : ∀ a b, B a b ≠ 0 ↔ a ∈ A ∧ b ∈ C) : SupportCoveredBy B 1 :=
  ⟨{(A, C)}, by simp, fun a b hab => ⟨A, C, by simp, (h a b).mp hab⟩⟩

/-- The rank-one support-rectangle lemma feeds the cover definition: if `K` is
nowhere zero and `K ⊙ B` has rank one, the support of `B` is covered by one
rectangle. -/
theorem supportCoveredBy_of_support_rectangle_rank_one {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] (B K : Matrix α β ℂ)
    (hK : ∀ a b, K a b ≠ 0) (h : (K ⊙ B).rank = 1) : SupportCoveredBy B 1 := by
  obtain ⟨A, C, hAC⟩ := support_rectangle_of_rank_one B K hK h
  exact supportCoveredBy_of_support_rectangle hAC

end

end QuantumComplexityTheory.Shallow2DBoundary
