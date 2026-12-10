import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.FamilyProduct
import QuantumComplexityTheory.Shallow2DBoundary.Rank
import QuantumComplexityTheory.Shallow2DBoundary.StripRank
import QuantumComplexityTheory.Shallow2DBoundary.Density
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactor
import QuantumComplexityTheory.Shallow2DBoundary.RealignmentRank

set_option autoImplicit false

/-!

# shallow-2d formalization: the two-block witness step (P9.139, second step)

`TwoBlockRankProduct.lean` proved the first linear-algebra step of P9.139: for a state
that is a product of a factor on `R1` and a factor on `R2`, the cut rank at `S` is the
product of the two local cut ranks, so a cut rank `≥ 2` forces one local cut rank
`≥ 2`. This file supplies the **block-level** step that turns a local cut rank `≥ 2`
into a non-product reduced state:

> if the local cut matrix `cutMatrixOn R1 φ1 (S ∩ R1)` of the block state `φ1` on `R1`
> has rank at least two, then the reduced state of `|φ1⟩⟨φ1|` on the block `R1`,
> **split along the local cut** `A = S ∩ R1 | B = R1 \ A`, is **not** a single
> Kronecker product.

This is the block counterpart of `RealignmentRank.Corr` (P9.142): `corr(A, B)` at the
level of the block state, i.e. the local half of the P9.139 witness.

## Contents

* `assignRelSplit`: assignments on a block `C` split bijectively into a pair of
  assignments on `T` and on `relCompl C T`; inverse map `joinAssign`;
* `relCompl_inter_self`: `relCompl C (S ∩ C) = C \ S`, the bridge to the P9.139
  notation `A = S ∩ R1`, `B = R1 \ S`;
* `rhoOnSplit`: the block reduced state `|φ1⟩⟨φ1| = rhoOn C σ C`, reindexed so that
  rows and columns are indexed by pairs of assignments on `T` and on `C \ T`; it is
  the block analogue of `TensorWitness.rhoUnionSplit`;
* `rhoOn_self_apply`: `rhoOn C σ C a b = σ a * conj (σ b)`, i.e. `|σ⟩⟨σ|`;
* `rhoOnSplit_apply`: entry form of `rhoOnSplit`;
* `realign_rhoOnSplit`: **the realignment is a Kronecker product**,
  `realign (rhoOnSplit C σ T) = kron (cutMatrixOn C σ T) ((cutMatrixOn C σ T)ᴴᵀ)`;
* `rank_realign_rhoOnSplit`: its rank is the square of the local cut rank;
* `corr_rhoOnSplit_iff_two_le_rank`: **the block criterion**,
  `Corr (rhoOnSplit C σ T) ↔ 2 ≤ (cutMatrixOn C σ T).rank`;
* `rank_rhoOn_eq_rank_cutMatrixOn`: the reduced state on `T` and the cut matrix at `T`
  have the same rank (`rank (M * Mᴴ) = rank M`);
* `corr_rhoOn_of_block_rank_two` / `corr_rhoOn_of_block_rank_two'`: the main
  statements, in terms of `cutMatrixOn` and of `rhoOn` respectively.

## The statement of the task, and why it is reindexed here

The task asks for `¬ ∃ X Y, rhoOn R1 φ1 R1 = kron X Y`. Read literally that is false:
`rhoOn R1 φ1 R1 = |φ1⟩⟨φ1|` is a rank-one matrix, so it *is* `kron (rhoOn …) 1` for
the `1 × 1` identity `1`. The Kronecker product only makes sense after the block `R1`
is split into the two index sets `A = S ∩ R1` and `B = R1 \ A`; the honest statement
is therefore about `(rhoOn R1 φ1 R1)` **reindexed by `assignRelSplit R1 A`**, which is
`rhoOnSplit R1 φ1 A`. This file proves that form, which is the one the P9.139 argument
consumes.

Normalisation of `φ1` is *not* needed: the statements below hold for every amplitude
function `φ1 : (↥R1 → Bool) → ℂ`, and the file proves that strictly stronger form.

## Not claimed

Nothing here mentions a global state `ψ`, the normalisation transfer from a global
factor to a block factor, the tensor witness `t_×`, witness sizes, circuits, or the
P9.139 conclusion `t_×(S) ≤ |R_j|`. The local rank criterion proved here is one step;
assembling the two-block witness needs the global-to-local bookkeeping that is still
open (see the README of this directory for the current list).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped ComplexConjugate

noncomputable section

/-! ### Splitting an assignment on a block along a local cut -/

/-- **Assignments on a block split along a local cut.** For `T ⊆ C`, an assignment on
`C` is a pair of assignments on `T` and on `relCompl C T`; the inverse map is
`joinAssign C T`. -/
def assignRelSplit {n : ℕ} (C T : Finset (Fin n)) (hT : T ⊆ C) :
    (↥C → Bool) ≃ ((↥T → Bool) × (↥(relCompl C T) → Bool)) where
  toFun y := (fun q => y ⟨q.1, hT q.2⟩, fun q => y ⟨q.1, (mem_relCompl.mp q.2).1⟩)
  invFun p := joinAssign C T p.1 p.2
  left_inv y := (eq_joinAssign hT y).symm
  right_inv p := Prod.ext (joinAssign_restrict_left hT p.1 p.2)
    (joinAssign_restrict_right p.1 p.2)

@[simp]
lemma assignRelSplit_apply_fst {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C)
    (y : ↥C → Bool) :
    (assignRelSplit C T hT y).1 = fun q : ↥T => y ⟨q.1, hT q.2⟩ :=
  rfl

@[simp]
lemma assignRelSplit_apply_snd {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C)
    (y : ↥C → Bool) :
    (assignRelSplit C T hT y).2 =
      fun q : ↥(relCompl C T) => y ⟨q.1, (mem_relCompl.mp q.2).1⟩ :=
  rfl

@[simp]
lemma assignRelSplit_symm_apply {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C)
    (p : (↥T → Bool) × (↥(relCompl C T) → Bool)) :
    (assignRelSplit C T hT).symm p = joinAssign C T p.1 p.2 :=
  rfl

/-- **The local cut `S ∩ C` of a block `C` has complement `C \ S`.** This is the
dictionary between `relCompl` (used by `cutMatrixOn`) and the P9.139 notation
`B = R1 \ S`. -/
lemma relCompl_inter_self {n : ℕ} (C S : Finset (Fin n)) :
    relCompl C (S ∩ C) = C \ S := by
  ext q
  rw [mem_relCompl, Finset.mem_sdiff]
  constructor
  · rintro ⟨hqC, hqS⟩
    exact ⟨hqC, fun hq => hqS (Finset.mem_inter.mpr ⟨hq, hqC⟩)⟩
  · rintro ⟨hqC, hqS⟩
    exact ⟨hqC, fun hq => hqS (Finset.mem_inter.mp hq).1⟩

/-! ### The block reduced state split along a local cut -/

/-- **The block reduced state traced over nothing is `|σ⟩⟨σ|`.** With `T = C` the
partial trace of `rhoOn` runs over the empty complement, so the reduced state on `C`
is the rank-one matrix `σ a * conj (σ b)`. -/
theorem rhoOn_self_apply {n : ℕ} (C : Finset (Fin n)) (σ : (↥C → Bool) → ℂ)
    (a b : ↥C → Bool) : rhoOn C σ C a b = σ a * star (σ b) := by
  have hisEmpty : IsEmpty ↥(relCompl C C) :=
    ⟨fun x => (mem_relCompl.mp x.2).2 (mem_relCompl.mp x.2).1⟩
  have huniq : Unique (↥(relCompl C C) → Bool) := Pi.uniqueOfIsEmpty _
  rw [rhoOn_apply, Fintype.sum_subsingleton _ (default : ↥(relCompl C C) → Bool),
    joinAssign_self, joinAssign_self]

/-- **The block reduced state `|σ⟩⟨σ|`, split along the local cut `T | C \ T`.**
Rows and columns are indexed by pairs of assignments on `T` and on `relCompl C T`; this
is the block analogue of `TensorWitness.rhoUnionSplit`. -/
def rhoOnSplit {n : ℕ} (C : Finset (Fin n)) (σ : (↥C → Bool) → ℂ)
    (T : Finset (Fin n)) (hT : T ⊆ C) :
    Matrix ((↥T → Bool) × (↥(relCompl C T) → Bool))
      ((↥T → Bool) × (↥(relCompl C T) → Bool)) ℂ :=
  (rhoOn C σ C).submatrix (assignRelSplit C T hT).symm (assignRelSplit C T hT).symm

/-- `rhoOnSplit` is the reindexed block reduced state: definitionally. -/
lemma rhoOnSplit_eq_submatrix {n : ℕ} (C : Finset (Fin n)) (σ : (↥C → Bool) → ℂ)
    (T : Finset (Fin n)) (hT : T ⊆ C) :
    rhoOnSplit C σ T hT =
      (rhoOn C σ C).submatrix (assignRelSplit C T hT).symm (assignRelSplit C T hT).symm :=
  rfl

/-- **Entry form of the split block reduced state.** -/
theorem rhoOnSplit_apply {n : ℕ} (C : Finset (Fin n)) (σ : (↥C → Bool) → ℂ)
    (T : Finset (Fin n)) (hT : T ⊆ C)
    (p q : (↥T → Bool) × (↥(relCompl C T) → Bool)) :
    rhoOnSplit C σ T hT p q =
      cutMatrixOn C σ T p.1 p.2 * star (cutMatrixOn C σ T q.1 q.2) := by
  rw [rhoOnSplit_eq_submatrix, Matrix.submatrix_apply, assignRelSplit_symm_apply,
    assignRelSplit_symm_apply, rhoOn_self_apply, cutMatrixOn, cutMatrixOn]

/-! ### The realignment of the split block reduced state -/

/-- **The realignment of the split block reduced state is a Kronecker product.** The
second factor is the entrywise conjugate of the local cut matrix, written as
`Matrix.transpose (Matrix.conjTranspose M)` with `M = cutMatrixOn C σ T`, so that its
rank is available directly from `Matrix.rank_transpose` and `Matrix.rank_conjTranspose`. -/
theorem realign_rhoOnSplit {n : ℕ} (C : Finset (Fin n)) (σ : (↥C → Bool) → ℂ)
    (T : Finset (Fin n)) (hT : T ⊆ C) :
    realign (rhoOnSplit C σ T hT) =
      kron (cutMatrixOn C σ T)
        (Matrix.transpose (Matrix.conjTranspose (cutMatrixOn C σ T))) := by
  funext p q
  obtain ⟨a₁, a₂⟩ := p
  obtain ⟨b₁, b₂⟩ := q
  rw [realign_apply, rhoOnSplit_apply, kron_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply]

section ComplexOrderRank

open scoped ComplexOrder

/-- **The realignment of the split block reduced state has rank the square of the local
cut rank.** -/
theorem rank_realign_rhoOnSplit {n : ℕ} (C : Finset (Fin n)) (σ : (↥C → Bool) → ℂ)
    (T : Finset (Fin n)) (hT : T ⊆ C) :
    (realign (rhoOnSplit C σ T hT)).rank =
      (cutMatrixOn C σ T).rank * (cutMatrixOn C σ T).rank := by
  rw [realign_rhoOnSplit, rank_kron]
  rw [Matrix.rank_transpose, Matrix.rank_conjTranspose]

/-- **A local cut rank of at least two makes the realignment rank at least two.** -/
theorem two_le_rank_realign_rhoOnSplit {n : ℕ} (C : Finset (Fin n))
    (σ : (↥C → Bool) → ℂ) (T : Finset (Fin n)) (hT : T ⊆ C)
    (h : 2 ≤ (cutMatrixOn C σ T).rank) :
    2 ≤ (realign (rhoOnSplit C σ T hT)).rank := by
  rw [rank_realign_rhoOnSplit]
  have h4 : 2 * 2 ≤ (cutMatrixOn C σ T).rank * (cutMatrixOn C σ T).rank :=
    Nat.mul_le_mul h h
  omega

/-! ### The block corr criterion -/

/-- **The block `corr` criterion.** The split block reduced state is not a single
Kronecker product exactly when the local cut rank is at least two. This is the block
form of P9.142 (`RealignmentRank.corr_iff_two_le_rank_realign`) for a pure block state
`|σ⟩⟨σ|`. -/
theorem corr_rhoOnSplit_iff_two_le_rank {n : ℕ} (C : Finset (Fin n))
    (σ : (↥C → Bool) → ℂ) (T : Finset (Fin n)) (hT : T ⊆ C) :
    Corr (rhoOnSplit C σ T hT) ↔ 2 ≤ (cutMatrixOn C σ T).rank := by
  rw [corr_iff_two_le_rank_realign]
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have h1 : (cutMatrixOn C σ T).rank ≤ 1 := by omega
    have hle : (cutMatrixOn C σ T).rank * (cutMatrixOn C σ T).rank ≤ 1 := by
      calc (cutMatrixOn C σ T).rank * (cutMatrixOn C σ T).rank ≤ 1 * 1 :=
            Nat.mul_le_mul h1 h1
        _ = 1 := by norm_num
    rw [rank_realign_rhoOnSplit] at h
    omega
  · exact two_le_rank_realign_rhoOnSplit C σ T hT

/-- **The reduced state on `T` has the same rank as the cut matrix at `T`.** This is
`rank (M * Mᴴ) = rank M` (Mathlib's `Matrix.rank_self_mul_conjTranspose`) applied to
the block cut matrix. -/
theorem rank_rhoOn_eq_rank_cutMatrixOn {n : ℕ} (C : Finset (Fin n))
    (σ : (↥C → Bool) → ℂ) (T : Finset (Fin n)) :
    (rhoOn C σ T).rank = (cutMatrixOn C σ T).rank := by
  rw [rhoOn_eq_mul_conjTranspose, Matrix.rank_self_mul_conjTranspose]

/-! ### The main statements -/

/-- **P9.139, second step (block form).** If the local cut matrix of the block state
`φ1` on `R1` at `A = S ∩ R1` has rank at least two, then the reduced state
`|φ1⟩⟨φ1| = rhoOn R1 φ1 R1`, split along `A | R1 \ A` by `assignRelSplit`, is not a
single Kronecker product. -/
theorem corr_rhoOn_of_block_rank_two {n : ℕ} {R1 : Finset (Fin n)}
    (φ1 : (↥R1 → Bool) → ℂ) (S : Finset (Fin n))
    (h : 2 ≤ (cutMatrixOn R1 φ1 (S ∩ R1)).rank) :
    ¬ ∃ X : Matrix (↥(S ∩ R1) → Bool) (↥(S ∩ R1) → Bool) ℂ,
      ∃ Y : Matrix (↥(relCompl R1 (S ∩ R1)) → Bool)
          (↥(relCompl R1 (S ∩ R1)) → Bool) ℂ,
        (rhoOn R1 φ1 R1).submatrix
            (assignRelSplit R1 (S ∩ R1) (Finset.inter_subset_right)).symm
            (assignRelSplit R1 (S ∩ R1) (Finset.inter_subset_right)).symm = kron X Y := by
  intro hkron
  exact ((corr_rhoOnSplit_iff_two_le_rank R1 φ1 (S ∩ R1)
    (Finset.inter_subset_right)).mpr h) hkron

/-- **P9.139, second step (block form, through the reduced state's rank).** The same
statement with the hypothesis on the reduced state `rhoOn R1 φ1 (S ∩ R1)` instead of on
the cut matrix; the two ranks agree by `rank_rhoOn_eq_rank_cutMatrixOn`. -/
theorem corr_rhoOn_of_block_rhoRank_two {n : ℕ} {R1 : Finset (Fin n)}
    (φ1 : (↥R1 → Bool) → ℂ) (S : Finset (Fin n))
    (h : 2 ≤ (rhoOn R1 φ1 (S ∩ R1)).rank) :
    ¬ ∃ X : Matrix (↥(S ∩ R1) → Bool) (↥(S ∩ R1) → Bool) ℂ,
      ∃ Y : Matrix (↥(relCompl R1 (S ∩ R1)) → Bool)
          (↥(relCompl R1 (S ∩ R1)) → Bool) ℂ,
        (rhoOn R1 φ1 R1).submatrix
            (assignRelSplit R1 (S ∩ R1) (Finset.inter_subset_right)).symm
            (assignRelSplit R1 (S ∩ R1) (Finset.inter_subset_right)).symm = kron X Y := by
  refine corr_rhoOn_of_block_rank_two φ1 S ?_
  rw [← rank_rhoOn_eq_rank_cutMatrixOn R1 φ1 (S ∩ R1)]
  exact h

/-- **The block corr criterion in `rhoOn` form**, the two-sided version of
`corr_rhoOn_of_block_rank_two`: `Corr` holds for the split block reduced state of `R1`
at `S ∩ R1` exactly when the local cut rank is at least two. -/
theorem corr_rhoOn_iff_two_le_rank {n : ℕ} {R1 : Finset (Fin n)}
    (φ1 : (↥R1 → Bool) → ℂ) (S : Finset (Fin n)) :
    Corr ((rhoOn R1 φ1 R1).submatrix
        (assignRelSplit R1 (S ∩ R1) (Finset.inter_subset_right)).symm
        (assignRelSplit R1 (S ∩ R1) (Finset.inter_subset_right)).symm) ↔
      2 ≤ (cutMatrixOn R1 φ1 (S ∩ R1)).rank :=
  corr_rhoOnSplit_iff_two_le_rank R1 φ1 (S ∩ R1) Finset.inter_subset_right

end ComplexOrderRank

end

end QuantumComplexityTheory.Shallow2DBoundary
