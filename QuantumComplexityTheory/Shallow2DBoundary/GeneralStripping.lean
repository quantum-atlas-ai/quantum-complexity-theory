import QuantumComplexityTheory.Shallow2DBoundary.SingleCrossingNonDiagonal

/-!

# P9.135b, the general stripping lemma

Source: the research draft §9.40.2,
proposition P9.135b (P34 §3.2); inventory line `P9.135b`.

The main formula of P9.135 (`SingleCrossingFormula.rank_cutMatrix_applyCZLayer_localProduct`)
computes the cut rank only for a **product input**: the cut matrix entering the crossing
layer is then rank one, with a product support and nonzero amplitudes on it.  This file
formalizes the **general stripping** step of P9.135b at the matrix level:

> let `B` be the cut matrix of the state entering the crossing `CZ` layer, with support
> contained in a rectangle `A × B`; if on every crossing edge `e = (u,v)` the support `A`
> is *pinned* at `u` or the support `B` is *pinned* at `v`, then
> `rank (K_M ∘ B) = rank B`, so the layer can be stripped exactly.

The three ingredients are:

* §1 the pinning predicates `PinnedAt` and `EdgePinned`;
* §2 the **one-edge factorization** `czKernel x y = f x * g y` when `x` (or `y`) is
  pinned, and its **tile version** `exists_factor_tileKernel_of_edgePinned`: every entry
  of the matching kernel factors as `f a * g b` on the support, with both factors
  nowhere zero.  The proof is an induction over the edge set that erases one crossing
  edge at a time (`TileSplit.tileKernel_eq_czKernel_mul_erase`);
* §3 the **Hadamard-product rank theorem** `rank_hadamard_eq_rank_of_edgePinned`:
  deleting the zero rows and columns (`rank_submatrix_of_support`), the surviving block
  is `diag f · B · diag g`, and `rank_diag_scale` removes the nonzero scalings;
* §4 the **P9.135b statement**: the crossing layer acts on the cut matrix by the
  entrywise product with the matching kernel (`cutMatrix_applyCZLayer_eq_hadamard`), so
  pinning every crossing edge leaves the cut rank unchanged
  (`rank_cutMatrix_applyCZLayer_eq_rank_of_edgePinned`).

## What is *not* proved here

* The matching hypothesis appears in the headline statements because the crossing layer
  of P9.135 is a matching `CZ` layer, but the stripping argument itself does not use it:
  the factorization is per edge.  In this sense the result is slightly stronger than the
  hypothesis list of the source.
* The passage from "`rank 1` implies the support is a rectangle" (P9.132, quoted in
  P9.135b) is **not** reproved here: `A` and `B` are given and the rectangle support
  hypothesis is an explicit vanishing condition on `Bmat`, not derived from a rank
  statement.
* Nothing identifies `A`/`B` with the local supports of a specific state, and no
  compensation branch (`K_M ∘ (1/K_M) = 1`, stage 2cc) is re-derived; that example is
  precisely the case in which the pinning hypothesis fails.
* No state-level statement about the `4 + 3` layer circuit: the layers above the
  crossing layer, normalization, and independent evaluation are outside this file.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped Matrix

noncomputable section

variable {n : ℕ}

/-! ## 1. Pinned supports

The support of the cut matrix is a set of assignments on one side of the cut.  "Pinned
at the coordinate `u`" means that all of them agree at `u`; this is the support-level
reading of the source's "the endpoint is fixed in the computational basis". -/

/-- **`A` is pinned at the coordinate `u`**: all assignments of `A` carry the same bit
at `u`. -/
def PinnedAt {n : ℕ} {S : Finset (Fin n)} (A : Finset (↥S → Bool)) (u : ↥S) : Prop :=
  ∃ r : Bool, ∀ a ∈ A, a u = r

/-- **The per-edge pinning condition of P9.135b.**  On every crossing edge either the row
support is pinned at the `S`-endpoint or the column support is pinned at the
`Sᶜ`-endpoint. -/
def EdgePinned {n : ℕ} (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (A : Finset (↥S → Bool)) (B : Finset (ComplIndex S → Bool)) : Prop :=
  ∀ (e : Fin n × Fin n) (he : e ∈ M),
    PinnedAt A ⟨e.1, (hcross e he).1⟩ ∨
      PinnedAt B ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩

/-- A singleton support is pinned at every coordinate. -/
lemma pinnedAt_singleton {S : Finset (Fin n)} (a₀ : ↥S → Bool) (u : ↥S) :
    PinnedAt ({a₀} : Finset (↥S → Bool)) u :=
  ⟨a₀ u, fun a ha => by rw [Finset.mem_singleton.mp ha]⟩

/-- The empty support is pinned at every coordinate (vacuously). -/
lemma pinnedAt_empty {S : Finset (Fin n)} (u : ↥S) :
    PinnedAt (∅ : Finset (↥S → Bool)) u :=
  ⟨false, fun a ha => absurd ha (Finset.notMem_empty a)⟩

/-! ## 2. One-edge factors and the tile factorization

The one-edge kernel is `!![1, 1; 1, -1]`.  If the row bit is pinned to `r`, then

`czKernel x y = (czKernel x r * czKernel r r) * czKernel r y`

and `a ↦ czKernel (a u) r * czKernel r r` is `1` on the pinned support while
`b ↦ czKernel r (b v)` is nowhere zero.  The column-pinned case is symmetric.  Both
factors are products of `±1`, so they are nowhere zero — this is what lets §3 remove them
from the rank. -/

/-- **Row-pinned one-edge factorization.** -/
lemma czKernel_factor_row {x y r : Bool} (h : x = r) :
    czKernel x y = czKernel x r * czKernel r r * czKernel r y := by
  subst h
  rw [czKernel_mul_self, one_mul]

/-- **Column-pinned one-edge factorization.** -/
lemma czKernel_factor_col {x y r : Bool} (h : y = r) :
    czKernel x y = czKernel x r * (czKernel r y * czKernel r r) := by
  subst h
  rw [czKernel_mul_self, mul_one]

/-- **The conclusion of the tile factorization**: `tileKernel` is an outer product
`f a * g b` on the support `A × B`, with both factors nowhere zero. -/
def FactorizesOn {n : ℕ} (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (A : Finset (↥S → Bool)) (B : Finset (ComplIndex S → Bool)) : Prop :=
  ∃ f : (↥S → Bool) → ℂ, ∃ g : (ComplIndex S → Bool) → ℂ,
    (∀ a, f a ≠ 0) ∧ (∀ b, g b ≠ 0) ∧
      ∀ a ∈ A, ∀ b ∈ B, tileKernel S M hcross a b = f a * g b

/-- **P9.135b, tile factorization.**  If every crossing edge has a pinned endpoint, the
matching kernel is an outer product on the support rectangle, with nowhere-zero factors.

The proof erases one crossing edge at a time (`tileKernel_eq_czKernel_mul_erase`) and
multiplies the one-edge factor of the erased edge into the factor of the pinned side. -/
theorem exists_factor_tileKernel_of_edgePinned (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (A : Finset (↥S → Bool)) (B : Finset (ComplIndex S → Bool))
    (hpin : EdgePinned S M hcross A B) : FactorizesOn S M hcross A B := by
  classical
  have main : ∀ k : ℕ, ∀ (M : Finset (Fin n × Fin n)), M.card = k →
      ∀ (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
        (A : Finset (↥S → Bool)) (B : Finset (ComplIndex S → Bool)),
        EdgePinned S M hcross A B → FactorizesOn S M hcross A B := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro M hM hcross A B hpin
      rcases Finset.eq_empty_or_nonempty M with hM0 | ⟨e, he⟩
      · subst hM0
        refine ⟨fun _ => 1, fun _ => 1, fun _ => one_ne_zero, fun _ => one_ne_zero, ?_⟩
        intro a _ b _
        rw [tileKernel_eq_prod, mul_one]
        exact Finset.prod_eq_one (fun i _ => Fin.elim0 i)
      · have hlt : (M.erase e).card < k := by
          rw [← hM]
          exact Finset.card_erase_lt_of_mem he
        have hcrossE : ∀ f ∈ M.erase e, f.1 ∈ S ∧ f.2 ∉ S :=
          crossErase S M hcross e
        have hpinE : EdgePinned S (M.erase e) hcrossE A B :=
          fun f hf => hpin f (Finset.mem_erase.mp hf).2
        obtain ⟨f', g', hf'ne, hg'ne, hfact⟩ :=
          ih (M.erase e).card hlt (M.erase e) rfl hcrossE A B hpinE
        rcases hpin e he with ⟨r, hr⟩ | ⟨r, hr⟩
        · -- the row support is pinned at the `S`-endpoint of `e`
          refine ⟨fun a => czKernel (a ⟨e.1, (hcross e he).1⟩) r * czKernel r r * f' a,
            fun b => czKernel r (b ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩) * g' b,
            ?_, ?_, ?_⟩
          · intro a
            exact mul_ne_zero (mul_ne_zero (czKernel_ne_zero _ _) (czKernel_ne_zero _ _))
              (hf'ne a)
          · intro b
            exact mul_ne_zero (czKernel_ne_zero _ _) (hg'ne b)
          · intro a ha b hb
            rw [tileKernel_eq_czKernel_mul_erase S M hcross e he a b, hfact a ha b hb,
              czKernel_factor_row (hr a ha)]
            ring
        · -- the column support is pinned at the `Sᶜ`-endpoint of `e`
          refine ⟨fun a => czKernel (a ⟨e.1, (hcross e he).1⟩) r * f' a,
            fun b => czKernel r (b ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩) *
              czKernel r r * g' b,
            ?_, ?_, ?_⟩
          · intro a
            exact mul_ne_zero (czKernel_ne_zero _ _) (hf'ne a)
          · intro b
            exact mul_ne_zero (mul_ne_zero (czKernel_ne_zero _ _) (czKernel_ne_zero _ _))
              (hg'ne b)
          · intro a ha b hb
            rw [tileKernel_eq_czKernel_mul_erase S M hcross e he a b, hfact a ha b hb,
              czKernel_factor_col (hr b hb)]
            ring
  exact main M.card M rfl hcross A B hpin

/-! ## 3. The Hadamard product with the tile does not change the rank

Both the rectangle support hypothesis and the factorization of §2 concern only the
support, so deleting the rows and columns outside `A × B` reduces the problem to the
supported block, where the matrix is `diag f · B · diag g`.  The nonzero scalars
`f`, `g` are removed by `rank_diag_scale` (proved in `SingleCrossing.lean` for an
arbitrary matrix over `ℂ`). -/

/-- **Deleting zero rows and columns, stated with Finset supports.**  A wrapper around
`rank_submatrix_of_support` whose index types are the Finset subtypes `↥A`, `↥B`, so that
the statement can be reused without re-elaborating the `Fintype` instance of the
submatrix index type. -/
lemma rank_eq_rank_submatrix_of_finset_support {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℂ) (A : Finset m) (B : Finset n)
    (hrow : ∀ a, a ∉ A → ∀ b, M a b = 0) (hcol : ∀ b, b ∉ B → ∀ a, M a b = 0) :
    M.rank = (M.submatrix (Subtype.val : ↥A → m) (Subtype.val : ↥B → n)).rank := by
  classical
  have h := rank_submatrix_of_support M (fun a => a ∈ A) (fun b => b ∈ B) hrow hcol
  convert h using 2

/-- **P9.135b, matrix-level general stripping.**  If `Bmat` is supported on a rectangle
`A × B` and every crossing edge is pinned, then multiplying `Bmat` entrywise by the
matching kernel does not change the rank. -/
theorem rank_hadamard_eq_rank_of_edgePinned (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (_hmatch : Matching M)
    (A : Finset (↥S → Bool)) (B : Finset (ComplIndex S → Bool))
    (hpin : EdgePinned S M hcross A B)
    (Bmat : Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ)
    (hrow : ∀ a, a ∉ A → ∀ b, Bmat a b = 0)
    (hcol : ∀ b, b ∉ B → ∀ a, Bmat a b = 0) :
    Matrix.rank (fun a b => tileKernel S M hcross a b * Bmat a b :
      Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ) = Bmat.rank := by
  classical
  obtain ⟨f, g, hf, hg, hfact⟩ := exists_factor_tileKernel_of_edgePinned S M hcross A B hpin
  set K : Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ :=
    fun a b => tileKernel S M hcross a b * Bmat a b with hK
  have hKzero : ∀ a, a ∉ A → ∀ b, K a b = 0 := by
    intro a ha b
    rw [hK]
    simp [hrow a ha b]
  have hKcol : ∀ b, b ∉ B → ∀ a, K a b = 0 := by
    intro b hb a
    rw [hK]
    simp [hcol b hb a]
  rw [rank_eq_rank_submatrix_of_finset_support K A B hKzero hKcol,
    rank_eq_rank_submatrix_of_finset_support Bmat A B hrow hcol]
  have hblock : (K.submatrix (Subtype.val : ↥A → (↥S → Bool))
      (Subtype.val : ↥B → (ComplIndex S → Bool))) =
      (fun (a : ↥A) (b : ↥B) =>
        f a.1 * (Bmat.submatrix (Subtype.val : ↥A → (↥S → Bool))
          (Subtype.val : ↥B → (ComplIndex S → Bool))) a b * g b.1) := by
    ext a b
    rw [Matrix.submatrix_apply]
    simp only [hK, Matrix.submatrix_apply]
    rw [hfact a.1 a.2 b.1 b.2]
    ring
  rw [hblock]
  exact rank_diag_scale _ (fun a : ↥A => f a.1) (fun b : ↥B => g b.1)
    (fun a => hf a.1) (fun b => hg b.1)

/-- **Singleton-row corollary**: a matrix whose support is a single row can always be
multiplied by the tile without changing its rank. -/
theorem rank_hadamard_eq_rank_of_singleton_row (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (_hmatch : Matching M) (a₀ : ↥S → Bool)
    (Bmat : Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ)
    (hrow : ∀ a, a ≠ a₀ → ∀ b, Bmat a b = 0) :
    Matrix.rank (fun a b => tileKernel S M hcross a b * Bmat a b :
      Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ) = Bmat.rank := by
  classical
  refine rank_hadamard_eq_rank_of_edgePinned S M hcross _hmatch {a₀} Finset.univ ?_ Bmat
    (fun a ha => ?_) (fun b hb => absurd (Finset.mem_univ b) hb)
  · exact fun e _ => Or.inl (pinnedAt_singleton a₀ _)
  · exact hrow a (by simpa using ha)

/-! ## 4. P9.135b at the level of the cut matrix

The crossing `CZ` layer acts on the cut matrix by the entrywise product with the
matching kernel (`czPhase_glue`), so §3 applies directly. -/

/-- **The crossing layer is the Hadamard product with the tile.**  For any state and any
set `M` of crossing edges, the cut matrix of `applyCZLayer M ψ` is the cut matrix of `ψ`
multiplied entrywise by the matching kernel. -/
lemma cutMatrix_applyCZLayer_eq_hadamard (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (ψ : State n) :
    cutMatrix (applyCZLayer M ψ) S =
      fun a b => tileKernel S M hcross a b * cutMatrix ψ S a b := by
  funext a b
  rw [cutMatrix_apply_eq, cutMatrix_apply_eq]
  show czPhase M (glueBits S a b) * ψ (glueBits S a b) =
    tileKernel S M hcross a b * ψ (glueBits S a b)
  rw [czPhase_glue]

/-- **P9.135b for the cut matrix.**  If the cut matrix of the state entering the crossing
layer is supported on a rectangle `A × B` and every crossing edge has a pinned endpoint,
then the crossing layer does not change the cut rank:

`rank B_S = rank (K_M ∘ B) = rank B`. -/
theorem rank_cutMatrix_applyCZLayer_eq_rank_of_edgePinned (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (hmatch : Matching M) (ψ : State n)
    (A : Finset (↥S → Bool)) (B : Finset (ComplIndex S → Bool))
    (hpin : EdgePinned S M hcross A B)
    (hrow : ∀ a, a ∉ A → ∀ b, cutMatrix ψ S a b = 0)
    (hcol : ∀ b, b ∉ B → ∀ a, cutMatrix ψ S a b = 0) :
    (cutMatrix (applyCZLayer M ψ) S).rank = (cutMatrix ψ S).rank := by
  rw [cutMatrix_applyCZLayer_eq_hadamard S M hcross ψ]
  exact rank_hadamard_eq_rank_of_edgePinned S M hcross hmatch A B hpin
    (cutMatrix ψ S) hrow hcol

/-! ## 5. A concrete instance: the two-edge strip with a single supported row

The rank theorem is exercised end to end on the two-edge strip of `TileKronecker`: the
matrix supported on one row has rank one, and stripping the crossing layer keeps it. -/

/-- **A single-row matrix has rank one.** -/
lemma rank_singleRow {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a₀ : α) (b₀ : β) :
    Matrix.rank (fun (a : α) (_ : β) => if a = a₀ then (1 : ℂ) else 0) = 1 := by
  have hEq : (fun (a : α) (_ : β) => if a = a₀ then (1 : ℂ) else 0) =
      Matrix.vecMulVec (fun a : α => if a = a₀ then (1 : ℂ) else 0)
        (fun _ : β => (1 : ℂ)) := by
    ext a _b
    rw [Matrix.vecMulVec_apply, mul_one]
  rw [hEq, rank_vecMulVec_eq_one]
  · intro h
    have h0 := congrFun h a₀
    simp at h0
  · intro h
    exact one_ne_zero (congrFun h b₀)

/-- The supported row of the two-edge instance. -/
def twoEdgeRow₀ : ↥twoEdgeCut → Bool := fun _ => false

/-- A column assignment of the two-edge strip. -/
def twoEdgeColAssign₀ : ComplIndex twoEdgeCut → Bool := fun _ => false

/-- **Concrete instance of P9.135b**: on the two-edge strip, the matrix supported on the
single row `twoEdgeRow₀` keeps rank `1` after multiplication by the matching kernel. -/
theorem rank_hadamard_twoEdge_singletonRow :
    Matrix.rank (fun a b =>
        tileKernel twoEdgeCut twoEdgeMatching twoEdgeMatching_cross a b *
          (if a = twoEdgeRow₀ then (1 : ℂ) else 0) :
      Matrix (↥twoEdgeCut → Bool) (ComplIndex twoEdgeCut → Bool) ℂ) = 1 := by
  rw [rank_hadamard_eq_rank_of_singleton_row twoEdgeCut twoEdgeMatching
    twoEdgeMatching_cross twoEdgeMatching_matching twoEdgeRow₀
    (fun (a : ↥twoEdgeCut → Bool) (b : ComplIndex twoEdgeCut → Bool) =>
      if a = twoEdgeRow₀ then (1 : ℂ) else 0)
    (fun a ha b => by rw [ite_eq_right ha])]
  exact rank_singleRow twoEdgeRow₀ twoEdgeColAssign₀

end

end QuantumComplexityTheory.Shallow2DBoundary
