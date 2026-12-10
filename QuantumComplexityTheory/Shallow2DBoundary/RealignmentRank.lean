import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.StripRank

/-!

# shallow-2d formalization: the realignment rank criterion (P9.142)

P9.142 (the research draft §9.41.2,
source P35-4) identifies the **operator-Schmidt rank** of a bipartite matrix with the
rank of its **realignment**, and reads `corr` off it:

> `corr(A,B)` holds if and only if the realignment of `ρ_{AB}` has rank at least `2`.

This file supplies the matrix layer of that statement, for arbitrary index types
`α β α' β'` and matrices over `ℂ`:

* `realign M`: the realignment of `M : Matrix (α × β) (α' × β')`, a matrix
  `Matrix (α × α') (β × β')` with entries `realign M (a, a') (b, b') = M (a, b) (a', b')`.
  The row index of `M` is read as `α × β` and its column index as `α' × β'`, so the
  realignment swaps the second row block `β` with the first column block `α'`;
* `realign_realign`: the same reshuffling read in the other orientation recovers `M`
  (the realignment is an involution between the two index shapes);
* `Matrix.rank_le_one_iff_exists_vecMulVec`: a matrix has rank at most one iff it is an
  outer product `vecMulVec u v` (the "rank-one matrices are outer products" step);
* `Matrix.one_le_rank_iff_ne_zero`: a matrix has positive rank iff it is nonzero;
* `Matrix.rank_vecMulVec_eq_one`: over nonempty index types a product of two nonzero
  vectors has rank exactly one;
* `realign_kron`: `realign (kron X Y)` is the outer product of the vectorisations of
  `X` and `Y`. Consequently `rank_realign_kron_le` (`≤ 1`) and
  `rank_realign_kron_eq_one` (`= 1` for nonzero `X`, `Y`);
* `rank_realign_le_one_iff_exists_kron`:
  `(realign M).rank ≤ 1 ↔ ∃ X Y, M = kron X Y`;
* `rank_realign_eq_one_iff`, `two_le_rank_realign_iff_not_kron`, the predicate `Corr`
  ("not a single Kronecker product") and `corr_iff_two_le_rank_realign`.

## Why the realignment of a Kronecker product has rank one

`realign (kron X Y)` is the **outer product of the vectorisations** of `X` and `Y`, so it
has rank at most one **regardless of the ranks of `X` and `Y`**; for `X = Y = 1` on
`Fin 2` the matrices `kron X Y` and `realign (kron X Y)` have ranks `4` and `1`. This is
the expected behaviour of the operator-Schmidt picture: `X ⊗ Y` is a product of *two*
Schmidt factors, so its Schmidt rank is `1`, and `realign` reads exactly that number.
The product formula `rank (X ⊗ Y) = rank X * rank Y` (`StripRank.rank_kron`) concerns
the **block** tensor product, i.e. the same matrix before the reshuffling; it is not the
rank of the realignment. What replaces it here is
`rank_realign_le_one_iff_exists_kron`: rank one of the realignment means a single
Kronecker product, and rank at least two means at least two Schmidt factors.

## Not claimed

Only the matrix layer is formalized. The identification of the entries of `ρ_{AB}` with
a density matrix of a pure state (trace `1`, positive semidefinite), the equivalence of
`Corr` with "the reduced states are not a product", and any statement about `t_×` or the
witness families of P35 are not part of this file; see the README of the
`Shallow2DBoundary` directory.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### Realignment -/

/-- **The realignment** of `M : Matrix (α × β) (α' × β')`: the matrix with rows indexed
by `α × α'` and columns by `β × β'`, whose entry at `((a, a'), (b, b'))` is
`M (a, b) (a', b')`. -/
def realign {α α' β β' : Type*} (M : Matrix (α × β) (α' × β') ℂ) :
    Matrix (α × α') (β × β') ℂ :=
  fun a b => M (a.1, b.1) (a.2, b.2)

@[simp]
lemma realign_apply {α α' β β' : Type*} (M : Matrix (α × β) (α' × β') ℂ)
    (a : α × α') (b : β × β') :
    realign M a b = M (a.1, b.1) (a.2, b.2) :=
  rfl

/-- The realignment read in the other orientation recovers the matrix: the same
reshuffling of the four index blocks is an involution. -/
@[simp]
lemma realign_realign {α α' β β' : Type*} (M : Matrix (α × β) (α' × β') ℂ) :
    realign (realign M) = M := by
  funext a b
  rfl

/-- The zero matrix realigns to itself. -/
@[simp]
lemma realign_zero {α α' β β' : Type*} :
    realign (0 : Matrix (α × β) (α' × β') ℂ) = 0 :=
  rfl

/-- A Kronecker product with a zero left factor vanishes. -/
@[simp]
lemma kron_zero_left {α α' β β' : Type*} (Y : Matrix β β' ℂ) :
    kron (0 : Matrix α α' ℂ) Y = 0 := by
  funext a b
  show (0 : ℂ) * Y a.2 b.2 = 0
  exact zero_mul _

/-- A Kronecker product with a zero right factor vanishes. -/
@[simp]
lemma kron_zero_right {α α' β β' : Type*} (X : Matrix α α' ℂ) :
    kron X (0 : Matrix β β' ℂ) = 0 := by
  funext a b
  show X a.1 b.1 * (0 : ℂ) = 0
  exact mul_zero _

/-! ### Vectorisation -/

/-- The vectorisation of a matrix: the vector indexed by `α × α'` of its entries. -/
def vecOf {α α' : Type*} (X : Matrix α α' ℂ) : α × α' → ℂ :=
  fun p => X p.1 p.2

/-! ### The realignment of a Kronecker product

The realignment of the Kronecker product `X ⊗ Y` is the outer product of the
vectorisations of `X` and `Y`: the block structure of the Kronecker product is destroyed
by the reshuffling, and only a single non-zero outer product remains. -/

/-- **The realignment of a Kronecker product is an outer product.** -/
theorem realign_kron {p q r s : Type*} (X : Matrix p q ℂ) (Y : Matrix r s ℂ) :
    realign (kron X Y) = Matrix.vecMulVec (vecOf X) (vecOf Y) := by
  funext a b
  rfl

/-- **The realignment of a Kronecker product has rank at most one.** -/
theorem rank_realign_kron_le {α α' β β' : Type*} [Fintype β] [Fintype β']
    (X : Matrix α α' ℂ) (Y : Matrix β β' ℂ) :
    (realign (kron X Y)).rank ≤ 1 := by
  rw [realign_kron]
  exact Matrix.rank_vecMulVec_le _ _

/-! ### Rank at most one is an outer product

The three auxiliary lemmas below are the standard "rank-one matrices are outer products"
step, proved over an arbitrary field. -/

/-- **A matrix has positive rank iff it is nonzero.** -/
lemma Matrix.one_le_rank_iff_ne_zero {K : Type*} [Field K] {m n : Type*}
    [Fintype m] [Fintype n] {A : Matrix m n K} :
    1 ≤ A.rank ↔ A ≠ 0 := by
  constructor
  · intro h hA
    rw [hA, Matrix.rank_zero] at h
    exact absurd h (by norm_num)
  · intro hA
    by_contra h
    rw [not_le, Nat.lt_one_iff] at h
    apply hA
    have : Module.Finite K (Submodule.span K (Set.range A.row)) :=
      Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective
    have hbot : Submodule.span K (Set.range A.row) = ⊥ := by
      rw [← Submodule.finrank_eq_zero, ← Matrix.rank_eq_finrank_span_row A]
      exact h
    ext i j
    have hrow : A.row i ∈ Submodule.span K (Set.range A.row) :=
      Submodule.subset_span ⟨i, rfl⟩
    rw [hbot, Submodule.mem_bot] at hrow
    simpa using congrFun hrow j

/-- **Rank at most one matrices are outer products.** -/
lemma Matrix.rank_le_one_iff_exists_vecMulVec {K : Type*} [Field K] {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n K) :
    A.rank ≤ 1 ↔ ∃ u : m → K, ∃ v : n → K, A = Matrix.vecMulVec u v := by
  classical
  constructor
  · intro h
    set W : Submodule K (n → K) := Submodule.span K (Set.range A.row) with hW
    have hfin : Module.finrank K W ≤ 1 := by
      have hrank : A.rank = Module.finrank K W := Matrix.rank_eq_finrank_span_row A
      omega
    have : Module.Finite K W :=
      Module.Finite.of_injective (Submodule.subtype W) Subtype.val_injective
    obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hfin
    have hrow : ∀ i : m, ∃ c : K, c • (v : n → K) = A.row i := fun i => by
      obtain ⟨c, hc⟩ := hv ⟨A.row i, Submodule.subset_span ⟨i, rfl⟩⟩
      exact ⟨c, by simpa using congrArg Subtype.val hc⟩
    choose u hu using hrow
    refine ⟨u, (v : n → K), ?_⟩
    ext i j
    have hij := congrFun (hu i) j
    simpa [Matrix.vecMulVec_apply] using hij.symm
  · rintro ⟨u, v, rfl⟩
    exact Matrix.rank_vecMulVec_le u v

/-- **A product of two nonzero vectors has rank one**, over nonempty index types. -/
lemma Matrix.rank_vecMulVec_eq_one {K : Type*} [Field K] {m n : Type*}
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    {u : m → K} {v : n → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    (Matrix.vecMulVec u v).rank = 1 := by
  classical
  refine le_antisymm (Matrix.rank_vecMulVec_le u v) ?_
  rw [Matrix.one_le_rank_iff_ne_zero]
  intro hzero
  have hmem : ∀ i j, u i * v j = 0 := by
    intro i j
    have := congrFun (congrFun hzero i) j
    simpa [Matrix.vecMulVec_apply] using this
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    apply hu
    funext i
    by_contra hne
    exact h ⟨i, hne⟩
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    apply hv
    funext j
    by_contra hne
    exact h ⟨j, hne⟩
  exact mul_ne_zero hi hj (hmem i j)

/-- **The realignment of a Kronecker product of nonzero matrices has rank one.** -/
theorem rank_realign_kron_eq_one {α α' β β' : Type*} [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] [Nonempty α] [Nonempty α'] [Nonempty β] [Nonempty β']
    {X : Matrix α α' ℂ} {Y : Matrix β β' ℂ} (hX : X ≠ 0) (hY : Y ≠ 0) :
    (realign (kron X Y)).rank = 1 := by
  have hvecX : vecOf X ≠ 0 := by
    intro h
    apply hX
    funext a a'
    have := congrFun h (a, a')
    simpa [vecOf] using this
  have hvecY : vecOf Y ≠ 0 := by
    intro h
    apply hY
    funext b b'
    have := congrFun h (b, b')
    simpa [vecOf] using this
  rw [realign_kron]
  exact Matrix.rank_vecMulVec_eq_one hvecX hvecY

/-! ### The realignment rank criterion -/

/-- **Rank at most one of the realignment means a single Kronecker product.** -/
theorem rank_realign_le_one_iff_exists_kron {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    {M : Matrix (α × β) (α' × β') ℂ} :
    (realign M).rank ≤ 1 ↔ ∃ X : Matrix α α' ℂ, ∃ Y : Matrix β β' ℂ, M = kron X Y := by
  classical
  constructor
  · intro h
    obtain ⟨u, v, huv⟩ := (Matrix.rank_le_one_iff_exists_vecMulVec (realign M)).mp h
    refine ⟨Matrix.of (fun a a' => u (a, a')), Matrix.of (fun b b' => v (b, b')), ?_⟩
    funext p q
    obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := q
    have h1 : realign M (a, a') (b, b') = u (a, a') * v (b, b') := by
      rw [huv, Matrix.vecMulVec_apply]
    rw [kron_apply]
    simpa using h1
  · rintro ⟨X, Y, rfl⟩
    exact rank_realign_kron_le X Y

/-- **Rank one of the realignment means a single Kronecker product of nonzero
matrices.** The two nonzero factors are needed to exclude `M = 0`, whose realignment has
rank `0`. -/
theorem rank_realign_eq_one_iff {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    [Nonempty α] [Nonempty α'] [Nonempty β] [Nonempty β']
    {M : Matrix (α × β) (α' × β') ℂ} :
    (realign M).rank = 1 ↔
      ∃ X : Matrix α α' ℂ, ∃ Y : Matrix β β' ℂ, X ≠ 0 ∧ Y ≠ 0 ∧ M = kron X Y := by
  constructor
  · intro h
    obtain ⟨X, Y, hM⟩ := rank_realign_le_one_iff_exists_kron.mp (le_of_eq h)
    have hMne : M ≠ 0 := by
      intro hM0
      have hz : realign M = 0 := by rw [hM0]; exact realign_zero
      rw [hz, Matrix.rank_zero] at h
      exact absurd h (by norm_num)
    refine ⟨X, Y, ?_, ?_, hM⟩
    · intro hX
      exact hMne (by rw [hM, hX, kron_zero_left])
    · intro hY
      exact hMne (by rw [hM, hY, kron_zero_right])
  · rintro ⟨X, Y, hX, hY, rfl⟩
    exact rank_realign_kron_eq_one hX hY

/-- **The realignment has rank at least two iff the matrix is not a single Kronecker
product.** This is the matrix form of P9.142. -/
theorem two_le_rank_realign_iff_not_kron {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    {M : Matrix (α × β) (α' × β') ℂ} :
    2 ≤ (realign M).rank ↔ ¬ ∃ X : Matrix α α' ℂ, ∃ Y : Matrix β β' ℂ, M = kron X Y := by
  rw [show 2 ≤ (realign M).rank ↔ ¬ ((realign M).rank ≤ 1) by omega]
  rw [rank_realign_le_one_iff_exists_kron]

/-- **`corr`** for matrices: `ρ` is *not* a single Kronecker product, i.e. it has at
least two operator-Schmidt factors. For a density matrix this is the algebraic form of
"the reduced states are not a product"; the state-level bridge is not part of this
file. -/
def Corr {α α' β β' : Type*} (ρ : Matrix (α × β) (α' × β') ℂ) : Prop :=
  ¬ ∃ X : Matrix α α' ℂ, ∃ Y : Matrix β β' ℂ, ρ = kron X Y

/-- **The matrix form of P9.142**: `corr` holds iff the realignment has rank at least
two. -/
theorem corr_iff_two_le_rank_realign {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    (ρ : Matrix (α × β) (α' × β') ℂ) :
    Corr ρ ↔ 2 ≤ (realign ρ).rank :=
  (two_le_rank_realign_iff_not_kron).symm

/-- **A single Kronecker product is never `Corr`**: its own two factors witness the
existential. This is the easy direction of the criterion, as a standalone statement. -/
lemma not_corr_kron {α α' β β' : Type*} (X : Matrix α α' ℂ) (Y : Matrix β β' ℂ) :
    ¬ Corr (kron X Y) :=
  fun h => h ⟨X, Y, rfl⟩

/-- **The realignment of a single Kronecker product never has rank at least two**, the
contrapositive form of `rank_realign_kron_le` through the criterion. -/
theorem not_two_le_rank_realign_kron {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    (X : Matrix α α' ℂ) (Y : Matrix β β' ℂ) :
    ¬ 2 ≤ (realign (kron X Y)).rank := by
  intro h
  exact not_corr_kron X Y ((corr_iff_two_le_rank_realign (kron X Y)).mpr h)

end

end QuantumComplexityTheory.Shallow2DBoundary
