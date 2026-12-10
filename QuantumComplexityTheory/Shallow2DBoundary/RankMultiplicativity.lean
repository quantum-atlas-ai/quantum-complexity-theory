import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.StripRank

/-!

# shallow-2d formalization: rank multiplicativity for a finite Kronecker family (P9.67)

Source: P23-8, inventory row `P9.67`:

> rank multiplicativity: when the cut splits over pairwise disconnected components,
> `rank = ∏ rank_j`.

`StripRank.lean` proves the two-factor statement

`Matrix.rank (kron A B) = Matrix.rank A * Matrix.rank B`

(`StripRank.rank_kron`) and its cut-matrix consequences. This file iterates the
two-factor statement over an arbitrary finite family of local matrices whose
index types are assembled into a nested product of `Fin d` factors.

## Contents

* `NestedType d n`: the nested index type of a family of `n` factors with local
  dimension `d`, defined by `NestedType d 0 = PUnit` and
  `NestedType d (n+1) = NestedType d n × Fin d`. It carries computable `Fintype`
  and `DecidableEq` instances (`NestedType.fintype`, `NestedType.decEq`) and has
  cardinality `d ^ n` (`NestedType.card`).
* `kronFamily d n f`: the iterated Kronecker product, `1` for `n = 0` and
  `kron (kronFamily d n (f ∘ Fin.castSucc)) (f (Fin.last n))` for `n + 1`.
* `rank_kronFamily` (**the general rank product**):
  `(kronFamily d n f).rank = ∏ i : Fin n, (f i).rank`, by induction on `n`
  using `rank_kron` and `Fin.prod_univ_castSucc`.
* Corollaries
  * `rank_kron_two` and `rank_kron_three`: the two- and three-factor versions on
    explicit product index types (`rank (kron A B) = rank A * rank B`,
    `rank (kron (kron A B) C) = rank A * rank B * rank C`);
  * `rank_kronFamily_two`, `rank_kronFamily_three`: the family theorem read at
    `n = 2` and `n = 3`;
  * `rank_eq_prod_of_submatrix_eq_kronFamily`: if a matrix, after reindexing by
    a `NestedType d n` equivalence, equals the Kronecker family, then its rank is
    the product of the local ranks;
  * `cutRank_eq_prod_of_submatrix_eq_kronFamily`: the same statement for the cut
    matrix `cutMatrix ψ S` of `Basic.lean`, i.e. **if the cut matrix is, up to
    reindexing, the Kronecker product of the local matrices, then the cut rank
    is the product of their ranks**.

## What is *not* proved here

This file is purely the linear-algebra core of P9.67. In particular it does not

* construct the reindexing from the Boolean assignment types `↥S → Bool` and
  `↥Sᶜ → Bool` to a `NestedType d n` (the `NestedType d n ≃ (↥S → Bool)` maps
  in the cut-rank corollary are hypotheses, not constructions);
* identify the local matrices `f i` with the cut matrices of the strip-local
  factors of a circuit (that identification is the content of
  `StripRank.cutMatrix_twoStrip_reindex` and
  `StripRank.cutRank_familyProductState_general`, which use Boolean-indexed
  local matrices rather than `Fin d`);
* prove any statement about the source document beyond the rank product:
  Schmidt-rank bounds, simulation costs and the decomposition of a circuit into
  strip-local factors are outside this file.

The general family theorem is complete; no statement here is hedged or partial.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. The nested index type of a family of local factors -/

/-- **Nested index type** for a family of `n` local factors of dimension `d`:
`NestedType d 0 = PUnit` and `NestedType d (n+1) = NestedType d n × Fin d`. -/
def NestedType (d : ℕ) : ℕ → Type
  | 0 => PUnit
  | n + 1 => NestedType d n × Fin d

/-- The nested index type is finite. The `n + 1` case is the product instance, so
that it agrees definitionally with the `Fintype` instance of the unfolded
product type. -/
@[instance_reducible]
def NestedType.fintype (d : ℕ) : (n : ℕ) → Fintype (NestedType d n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => by
      haveI := NestedType.fintype d n
      exact inferInstanceAs (Fintype (NestedType d n × Fin d))

/-- The nested index type has decidable equality. -/
@[instance_reducible]
def NestedType.decEq (d : ℕ) : (n : ℕ) → DecidableEq (NestedType d n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n + 1 => by
      haveI := NestedType.decEq d n
      exact inferInstanceAs (DecidableEq (NestedType d n × Fin d))

instance (d n : ℕ) : Fintype (NestedType d n) := NestedType.fintype d n

instance (d n : ℕ) : DecidableEq (NestedType d n) := NestedType.decEq d n

/-- **The nested index type has cardinality `d ^ n`.** -/
theorem NestedType.card (d n : ℕ) : Fintype.card (NestedType d n) = d ^ n := by
  induction n with
  | zero =>
      show Fintype.card PUnit = 1
      exact Fintype.card_punit
  | succ n ih =>
      have h : Fintype.card (NestedType d (n + 1)) =
          Fintype.card (NestedType d n × Fin d) := rfl
      rw [h, Fintype.card_prod, ih, Fintype.card_fin, pow_succ]

/-! ## 2. The iterated Kronecker product -/

/-- **The Kronecker family** of `f : Fin n → Matrix (Fin d) (Fin d) ℂ`: the
1×1 unit matrix for `n = 0`, and
`kron (kronFamily d n (f ∘ Fin.castSucc)) (f (Fin.last n))` for `n + 1`. -/
def kronFamily (d : ℕ) : (n : ℕ) → (Fin n → Matrix (Fin d) (Fin d) ℂ) →
    Matrix (NestedType d n) (NestedType d n) ℂ
  | 0, _ => 1
  | n + 1, f => kron (kronFamily d n (fun i => f (Fin.castSucc i))) (f (Fin.last n))

@[simp]
theorem kronFamily_zero (d : ℕ) (f : Fin 0 → Matrix (Fin d) (Fin d) ℂ) :
    kronFamily d 0 f = 1 :=
  rfl

/-- The recursive step of `kronFamily`, exposed as a rewriting rule. -/
@[simp]
theorem kronFamily_succ (d n : ℕ) (f : Fin (n + 1) → Matrix (Fin d) (Fin d) ℂ) :
    kronFamily d (n + 1) f =
      kron (kronFamily d n (fun i => f (Fin.castSucc i))) (f (Fin.last n)) :=
  rfl

/-- The recursive step of `kronFamily` in `rank` form: the index-type unfolding
`NestedType d (n+1) = NestedType d n × Fin d` is absorbed here, so that later
rewrites only see matrices over product index types. -/
theorem rank_kronFamily_succ (d n : ℕ) (f : Fin (n + 1) → Matrix (Fin d) (Fin d) ℂ) :
    (kronFamily d (n + 1) f).rank =
      (kron (kronFamily d n (fun i => f (Fin.castSucc i))) (f (Fin.last n))).rank :=
  rfl

/-! ## 3. The rank product over the family -/

/-- **P9.67, general finite family.** The rank of the iterated Kronecker product
is the product of the ranks of the local matrices. -/
theorem rank_kronFamily (d n : ℕ) (f : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    (kronFamily d n f).rank = ∏ i : Fin n, (f i).rank := by
  revert f
  induction n with
  | zero =>
      intro f
      rw [kronFamily_zero, Matrix.rank_one]
      show Fintype.card PUnit = ∏ i : Fin 0, (f i).rank
      simp
  | succ n ih =>
      intro f
      rw [rank_kronFamily_succ, rank_kron, ih (fun i => f (Fin.castSucc i)),
        Fin.prod_univ_castSucc]

/-! ## 4. Consequents: two and three factors -/

/-- **Two factors.** `Matrix.rank (kron A B) = rank A * rank B`, on the explicit
product index types `α × γ` and `β × δ` (a restatement of `StripRank.rank_kron`). -/
theorem rank_kron_two {K : Type*} [Field K] {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (A : Matrix α β K) (B : Matrix γ δ K) :
    (kron A B).rank = A.rank * B.rank :=
  rank_kron A B

/-- **Three factors.** `rank ((A ⊗ B) ⊗ C) = rank A * rank B * rank C`, on the
explicit product index types `(α × γ) × ε`. -/
theorem rank_kron_three {K : Type*} [Field K] {α β γ δ ε ζ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    [DecidableEq ε] [DecidableEq ζ]
    (A : Matrix α β K) (B : Matrix γ δ K) (C : Matrix ε ζ K) :
    (kron (kron A B) C).rank = A.rank * B.rank * C.rank := by
  rw [rank_kron, rank_kron]

/-- The family theorem at `n = 2`. -/
theorem rank_kronFamily_two (d : ℕ) (f : Fin 2 → Matrix (Fin d) (Fin d) ℂ) :
    (kronFamily d 2 f).rank = (f 0).rank * (f 1).rank := by
  rw [rank_kronFamily, Fin.prod_univ_two]

/-- The family theorem at `n = 3`. -/
theorem rank_kronFamily_three (d : ℕ) (f : Fin 3 → Matrix (Fin d) (Fin d) ℂ) :
    (kronFamily d 3 f).rank = (f 0).rank * (f 1).rank * (f 2).rank := by
  rw [rank_kronFamily, Fin.prod_univ_three]

/-! ## 5. If the (cut) matrix is a Kronecker family, its rank is the product

This is the form in which P9.67 is applied: the cut matrix at `S` is compared to
the Kronecker product of the local matrices after reindexing its two sides. The
reindexings are data of the statement (`≃` equivalences), not constructed here;
see the module docstring for the gap to the Boolean assignment index types. -/

/-- **Rank product from a Kronecker-family presentation.** If a matrix `M`,
reindexed by equivalences from the nested index type, equals the Kronecker
family, then `M.rank` is the product of the local ranks. -/
theorem rank_eq_prod_of_submatrix_eq_kronFamily {d m : ℕ} {P Q : Type*}
    [Fintype P] [Fintype Q]
    (M : Matrix P Q ℂ) (e : NestedType d m ≃ P) (e' : NestedType d m ≃ Q)
    (f : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (h : M.submatrix e e' = kronFamily d m f) :
    M.rank = ∏ i : Fin m, (f i).rank := by
  rw [← Matrix.rank_submatrix M e e', h, rank_kronFamily]

/-- **P9.67 for the cut matrix.** If the cut matrix `cutMatrix ψ S` is, after
reindexing its two sides by the nested index type, the Kronecker product of the
local matrices `f i`, then the cut rank is the product of their ranks. -/
theorem cutRank_eq_prod_of_submatrix_eq_kronFamily {n d m : ℕ} (ψ : State n)
    (S : Finset (Fin n))
    (e : NestedType d m ≃ (↥S → Bool))
    (e' : NestedType d m ≃ (↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool))
    (f : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (h : (cutMatrix ψ S).submatrix e e' = kronFamily d m f) :
    cutRank ψ S = ∏ i : Fin m, (f i).rank :=
  rank_eq_prod_of_submatrix_eq_kronFamily (cutMatrix ψ S) e e' f h

end

end QuantumComplexityTheory.Shallow2DBoundary
