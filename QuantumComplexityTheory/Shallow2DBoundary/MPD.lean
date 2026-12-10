import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic

/-!

# shallow-2d formalization: matrix product distributions and the bond-`D` rank bound

Source: the research draft §1.4 and §2.1
(lemma P25-1′). The classical output distribution of a shallow 2D circuit is an
exact *matrix product distribution* (MPD): a bond dimension `D` together with
`D × D` matrices `M i b` at every site `i` and bit `b`, and boundary vectors
`l`, `r`, such that

`p(x) = l ⬝ᵥ (M 0 (x 0) * M 1 (x 1) * ⋯ * M (n-1) (x (n-1))) *ᵥ r`.

The product is the *ordered matrix product* of the site matrices (its entries are
not the entrywise products), which is the form used in `DELTA2D-P25.md` §1.4:
`p(x) = ℓ^T A_0(x_0)⋯A_{W-1}(x_{W-1}) r`.

Main results:

* `mpd` — the MPD amplitude;
* `mpd_nonneg` — a nonnegative MPD is nonnegative;
* `mpd_slice_eq_sum` — **splitting the MPD at a cut**: for every cut, the
  amplitude factorizes as `∑ s, leftSlot s * rightSlot s`, with `leftSlot`
  depending only on the left half of `x` and `rightSlot` only on the right half;
* `mpdSlice_rank_le` — consequently the cut matrix `(u, v) ↦ p(u ++ v)` has rank
  at most `D` (lemma P25-1′ before reindexing);
* `condMatrix_rank_le` — **the conditional matrix of P25-1′**: fixing the sites of
  `B` on both sides of the cut and summing over all remaining sites, the matrix
  `(a, c) ↦ p(a, c | b)` has rank at most `D`;
* `mpd_sum_eq` / `mpd_sum_one` — the total mass of an MPD is the transfer-matrix
  contraction, so a normalized contraction makes the MPD a probability
  distribution;
* `mpd_one` — at bond dimension one the MPD is a product distribution, and
  `mpdEntrywise` records the *entrywise* reading of the chain formula together
  with `mpd_one_eq_entrywise`; the two readings agree only for `D = 1`.

The MPD is deliberately defined through the **matrix product**: the entrywise
reading `∏ i, M i (x i) a b` of the same formula is a different distribution, and
at a cut it factorizes into `D` right indices **and** `D` left indices, i.e. only
a `D * D` rank bound. The source (`DELTA2D-P25.md` §1.4) writes the amplitude as
`ℓ^T A_0(x_0)⋯A_{W-1}(x_{W-1}) r`, whose entries are the matrix-product entries,
so the matrix-product reading is the one whose rank bound is `≤ D`.

Not claimed here: the entropy consequence `I(A : C | B) ≤ log D` (the
Riazanov–Vyalyi bound, not formalized in this repository), the identification of
the unnormalized conditional matrix with the normalized one as an equality of
rank (only a scalar multiple), and any bridge to `DeltaStar.productProb`; see the
README for the precise list.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped Matrix

noncomputable section

/-! ### The ordered matrix product -/

/-- The ordered product of the site matrices of a chain, in the order of `Fin n`.
This is the matrix product (not the entrywise product). -/
def chain {D n : ℕ} (A : Fin n → Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  (List.ofFn A).prod

@[simp]
lemma chain_zero {D : ℕ} (A : Fin 0 → Matrix (Fin D) (Fin D) ℝ) : chain A = 1 := rfl

/-- Splitting a chain at a cut multiplies the two halves. -/
lemma chain_append {D m n : ℕ} (a : Fin m → Matrix (Fin D) (Fin D) ℝ)
    (b : Fin n → Matrix (Fin D) (Fin D) ℝ) :
    chain (Fin.append a b) = chain a * chain b := by
  simp [chain, List.ofFn_fin_append, List.prod_append]

/-- Splitting off the last site of a chain. -/
lemma chain_succ_eq {D n : ℕ} (A : Fin (n + 1) → Matrix (Fin D) (Fin D) ℝ) :
    chain A = chain (fun i : Fin n => A (Fin.castSucc i)) * A (Fin.last n) := by
  show (List.ofFn A).prod =
    (List.ofFn fun i : Fin n => A (Fin.castSucc i)).prod * A (Fin.last n)
  rw [List.ofFn_succ', List.prod_concat]

/-- For bond dimension one the chain product is the product of the scalar
entries. -/
lemma chain_one_apply : ∀ {n : ℕ} (A : Fin n → Matrix (Fin 1) (Fin 1) ℝ) (a b : Fin 1),
    chain A a b = ∏ i, A i a b
  | 0, A, a, b => by
    rw [chain_zero A, Fin.prod_univ_zero, Matrix.one_apply,
      ite_eq_left (Subsingleton.elim a b)]
  | n + 1, A, a, b => by
    rw [chain_succ_eq, Matrix.mul_apply, Fin.sum_univ_one]
    have h0 : (0 : Fin 1) = b := Subsingleton.elim _ _
    rw [h0, chain_one_apply (fun i => A (Fin.castSucc i)) a b, Fin.prod_univ_castSucc,
      show b = a from Subsingleton.elim b a]

/-! ### The matrix product distribution -/

variable {D : ℕ}

/-- **The matrix product distribution.** `mpd l r M x` is the amplitude
`l ⬝ᵥ (M 0 (x 0) * ⋯ * M (n-1) (x (n-1))) *ᵥ r`. -/
def mpd (l r : Fin D → ℝ) {n : ℕ} (M : Fin n → Bool → Matrix (Fin D) (Fin D) ℝ)
    (x : BitString n) : ℝ :=
  l ⬝ᵥ (chain (fun i => M i (x i)) *ᵥ r)

@[simp]
lemma mpd_apply (l r : Fin D → ℝ) {n : ℕ}
    (M : Fin n → Bool → Matrix (Fin D) (Fin D) ℝ) (x : BitString n) :
    mpd l r M x = ∑ a, l a * ∑ b, chain (fun i => M i (x i)) a b * r b := rfl

/-! ### Nonnegativity -/

/-- The ordered matrix product of entrywise nonnegative matrices is entrywise
nonnegative. -/
lemma list_prod_nonneg {L : List (Matrix (Fin D) (Fin D) ℝ)} :
    (∀ A ∈ L, ∀ a b, 0 ≤ A a b) → ∀ a b, 0 ≤ L.prod a b := by
  induction L with
  | nil =>
    intro _ a b
    rw [List.prod_nil, Matrix.one_apply]
    split <;> norm_num
  | cons A L ih =>
    intro h a b
    rw [List.prod_cons, Matrix.mul_apply]
    refine Finset.sum_nonneg fun c _ => mul_nonneg (h A (by simp) a c) ?_
    exact ih (fun B hB => h B (by simp [hB])) c b

/-- **A nonnegative MPD is nonnegative.** -/
theorem mpd_nonneg {n : ℕ} {l r : Fin D → ℝ}
    {M : Fin n → Bool → Matrix (Fin D) (Fin D) ℝ} (x : BitString n)
    (hl : ∀ a, 0 ≤ l a) (hr : ∀ b, 0 ≤ r b) (hM : ∀ i b a c, 0 ≤ M i b a c) :
    0 ≤ mpd l r M x := by
  rw [mpd_apply]
  refine Finset.sum_nonneg fun a _ => mul_nonneg (hl a) ?_
  refine Finset.sum_nonneg fun b _ => mul_nonneg ?_ (hr b)
  refine list_prod_nonneg ?_ a b
  intro A hA
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hA
  rw [← hi]
  exact hM i (x i)

/-! ### Splitting the MPD at a cut -/

/-- The site matrices of the left half of a cut. -/
def leftChain {m n : ℕ} (M : Fin (m + n) → Bool → Matrix (Fin D) (Fin D) ℝ)
    (u : BitString m) : Fin m → Matrix (Fin D) (Fin D) ℝ :=
  fun i => M (Fin.castAdd n i) (u i)

/-- The site matrices of the right half of a cut. -/
def rightChain {m n : ℕ} (M : Fin (m + n) → Bool → Matrix (Fin D) (Fin D) ℝ)
    (v : BitString n) : Fin n → Matrix (Fin D) (Fin D) ℝ :=
  fun i => M (Fin.natAdd m i) (v i)

/-- The left slot of the MPD at a cut: the row vector `l` contracted with the
left half of the chain. -/
def leftSlot {m n : ℕ} (l : Fin D → ℝ)
    (M : Fin (m + n) → Bool → Matrix (Fin D) (Fin D) ℝ) (u : BitString m) :
    Fin D → ℝ :=
  fun s => ∑ a, l a * chain (leftChain M u) a s

/-- The right slot of the MPD at a cut: the right half of the chain contracted
with the column vector `r`. -/
def rightSlot {m n : ℕ} (r : Fin D → ℝ)
    (M : Fin (m + n) → Bool → Matrix (Fin D) (Fin D) ℝ) (v : BitString n) :
    Fin D → ℝ :=
  fun s => ∑ b, chain (rightChain M v) s b * r b

lemma chain_append_eq {m n : ℕ} (M : Fin (m + n) → Bool → Matrix (Fin D) (Fin D) ℝ)
    (u : BitString m) (v : BitString n) :
    chain (fun i => M i (Fin.append u v i)) = chain (leftChain M u) * chain (rightChain M v) := by
  have hfun : (fun i : Fin (m + n) => M i (Fin.append u v i)) =
      Fin.append (leftChain M u) (rightChain M v) := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i <;>
      simp [leftChain, rightChain]
  rw [hfun, chain_append]

/-- Associativity of the contraction `l ⬝ᵥ (A * B *ᵥ r)` into the sum of the
products of the two slot vectors. -/
lemma dotProduct_mul_mulVec (l : Fin D → ℝ) (A B : Matrix (Fin D) (Fin D) ℝ)
    (r : Fin D → ℝ) :
    l ⬝ᵥ ((A * B) *ᵥ r) = ∑ s, (∑ a, l a * A a s) * (∑ c, B s c * r c) := by
  have h₁ : l ⬝ᵥ ((A * B) *ᵥ r) =
      ∑ a, ∑ c, ∑ s, (l a * A a s) * (B s c * r c) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun s _ => ?_
    ring
  have h₂ : ∑ s, (∑ a, l a * A a s) * (∑ c, B s c * r c) =
      ∑ a, ∑ c, ∑ s, (l a * A a s) * (B s c * r c) := by
    calc ∑ s, (∑ a, l a * A a s) * (∑ c, B s c * r c)
        = ∑ s, ∑ a, ∑ c, (l a * A a s) * (B s c * r c) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          exact Finset.sum_mul_sum _ _ _ _
      _ = ∑ a, ∑ c, ∑ s, (l a * A a s) * (B s c * r c) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [h₁, h₂]

/-- **The MPD splits at a cut into a `D`-term sum of products.** -/
theorem mpd_slice_eq_sum {m n : ℕ} (l r : Fin D → ℝ)
    (M : Fin (m + n) → Bool → Matrix (Fin D) (Fin D) ℝ)
    (u : BitString m) (v : BitString n) :
    mpd l r M (Fin.append u v) = ∑ s, leftSlot l M u s * rightSlot r M v s := by
  rw [mpd, chain_append_eq, dotProduct_mul_mulVec]
  rfl

/-! ### Summing the MPD over all bit strings

The sum of the chain products over all bit strings factorizes into the ordered
product of the one-site sums `T i = ∑ b, M i b`: this is the transfer-matrix
identity behind the normalization of an MPD. -/

/-- The split of a bit string into two bit strings, as an equivalence. -/
def bitAppendEquiv (α : Type*) (m n : ℕ) :
    ((Fin m → α) × (Fin n → α)) ≃ (Fin (m + n) → α) where
  toFun p := Fin.append p.1 p.2
  invFun x := (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j))
  left_inv p := by
    obtain ⟨u, v⟩ := p
    simp
  right_inv x := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i <;> simp

/-- Summing the chain products over a split factorizes into the product of the
two half-sums. -/
lemma sum_chain_append {m n : ℕ}
    (M : Fin (m + n) → Bool → Matrix (Fin D) (Fin D) ℝ) :
    (∑ x : BitString (m + n), chain (fun i => M i (x i))) =
      (∑ u : BitString m, chain (leftChain M u)) *
        (∑ v : BitString n, chain (rightChain M v)) := by
  rw [← Equiv.sum_comp (bitAppendEquiv Bool m n)
    (fun x : BitString (m + n) => chain (fun i => M i (x i)))]
  rw [Fintype.sum_prod_type]
  simp only [bitAppendEquiv, Equiv.coe_fn_mk]
  simp_rw [chain_append_eq]
  rw [Fintype.sum_mul_sum]

/-- **The sum of the chain products is the chain product of the one-site sums.** -/
theorem sum_chain_eq {D : ℕ} : ∀ {n : ℕ} (M : Fin n → Bool → Matrix (Fin D) (Fin D) ℝ),
    (∑ x : BitString n, chain (fun i => M i (x i))) = chain (fun i => ∑ b, M i b)
  | 0, M => by simp [chain]
  | n + 1, M => by
    rw [sum_chain_append (M := M) (m := n) (n := 1)]
    have hL : (∑ u : BitString n, chain (leftChain M u)) =
        chain (fun i : Fin n => ∑ b, M (Fin.castAdd 1 i) b) :=
      sum_chain_eq (fun i : Fin n => M (Fin.castAdd 1 i))
    have hR : (∑ v : BitString 1, chain (rightChain M v)) = ∑ b, M (Fin.last n) b := by
      have hidx : Fin.natAdd n (0 : Fin 1) = Fin.last n :=
        Fin.ext (by simp [Fin.natAdd, Fin.last])
      have hconst : ∀ v : BitString 1, chain (rightChain M v) = M (Fin.last n) (v 0) := by
        intro v
        simp [chain, rightChain, hidx]
      simp only [hconst]
      rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm
        (fun v : BitString 1 => M (Fin.last n) (v 0))]
      simp
    rw [hL, hR, chain_succ_eq]
    congr 1

/-- `mulVec` is additive in the matrix, in the form needed to pull the sum over
bit strings inside the contraction. -/
lemma sum_mulVec_eq {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin D) (Fin D) ℝ) (v : Fin D → ℝ) :
    (∑ x, A x) *ᵥ v = ∑ x, A x *ᵥ v := by
  ext i
  simp only [Matrix.mulVec, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul, dotProduct]
  rw [Finset.sum_comm]

/-- **The total mass of an MPD is the transfer-matrix contraction.** -/
theorem mpd_sum_eq {n : ℕ} (l r : Fin D → ℝ)
    (M : Fin n → Bool → Matrix (Fin D) (Fin D) ℝ) :
    (∑ x : BitString n, mpd l r M x) =
      l ⬝ᵥ (chain (fun i => ∑ b, M i b) *ᵥ r) := by
  have hsum : (∑ x : BitString n, chain (fun i => M i (x i))) =
      chain (fun i => ∑ b, M i b) := sum_chain_eq M
  calc (∑ x : BitString n, mpd l r M x)
      = ∑ x : BitString n, l ⬝ᵥ (chain (fun i => M i (x i)) *ᵥ r) := rfl
    _ = l ⬝ᵥ (∑ x : BitString n, chain (fun i => M i (x i)) *ᵥ r) :=
        (dotProduct_sum l Finset.univ
          (fun x : BitString n => chain (fun i => M i (x i)) *ᵥ r)).symm
    _ = l ⬝ᵥ ((∑ x : BitString n, chain (fun i => M i (x i))) *ᵥ r) := by
        rw [sum_mulVec_eq]
    _ = l ⬝ᵥ (chain (fun i => ∑ b, M i b) *ᵥ r) := by rw [hsum]

/-- **Normalization of an MPD**, in the conditional form used in practice: if the
transfer-matrix contraction is `1`, the MPD is a probability distribution. -/
theorem mpd_sum_one {n : ℕ} (l r : Fin D → ℝ)
    (M : Fin n → Bool → Matrix (Fin D) (Fin D) ℝ)
    (h : l ⬝ᵥ (chain (fun i => ∑ b, M i b) *ᵥ r) = 1) :
    (∑ x : BitString n, mpd l r M x) = 1 := by
  rw [mpd_sum_eq, h]

/-! ### Bond dimension one: the product distribution

For `D = 1` the ordered matrix product is the product of the scalar entries, so
the MPD is a product distribution times the boundary scalar `l 0 * r 0`. -/
/-- **The MPD at bond dimension one is a product distribution.** -/
theorem mpd_one {n : ℕ} (l r : Fin 1 → ℝ)
    (M : Fin n → Bool → Matrix (Fin 1) (Fin 1) ℝ) (x : BitString n) :
    mpd l r M x = (∏ i, M i (x i) 0 0) * (l 0 * r 0) := by
  rw [mpd_apply, Fin.sum_univ_one, Fin.sum_univ_one, chain_one_apply]
  ring

/-- **The entrywise reading of the chain formula**: the product
`∏ i, M i (x i) a b` of the `(a, b)` entries rather than the `(a, b)` entry of the
matrix product. This is *not* the MPD of `mpd` for `D ≥ 2`; it is recorded for
comparison, and `mpd_one_eq_entrywise` shows that the two readings agree at bond
dimension one. -/
def mpdEntrywise (l r : Fin D → ℝ) {n : ℕ}
    (M : Fin n → Bool → Matrix (Fin D) (Fin D) ℝ) (x : BitString n) : ℝ :=
  ∑ a, l a * (∑ b, (∏ i, M i (x i) a b) * r b)

/-- **At bond dimension one the two readings of the chain formula agree.** -/
theorem mpd_one_eq_entrywise {n : ℕ} (l r : Fin 1 → ℝ)
    (M : Fin n → Bool → Matrix (Fin 1) (Fin 1) ℝ) (x : BitString n) :
    mpd l r M x = mpdEntrywise l r M x := by
  rw [mpd_one, mpdEntrywise, Fin.sum_univ_one, Fin.sum_univ_one]
  ring

/-! ### The cut matrix and its rank -/

/-- **The cut matrix of an MPD.** Rows are the assignments on the first `m`
sites, columns the assignments on the remaining `n` sites. -/
def mpdSlice {m n : ℕ} (l r : Fin D → ℝ)
    (M : Fin (m + n) → Bool → Matrix (Fin D) (Fin D) ℝ) :
    Matrix (BitString m) (BitString n) ℝ :=
  fun u v => mpd l r M (Fin.append u v)

lemma mpdSlice_apply {m n : ℕ} (l r : Fin D → ℝ)
    (M : Fin (m + n) → Bool → Matrix (Fin D) (Fin D) ℝ) (u : BitString m)
    (v : BitString n) : mpdSlice l r M u v = mpd l r M (Fin.append u v) := rfl

/-- **The cut matrix of an MPD is a product of two slot matrices**, hence has
rank at most the bond dimension `D` (lemma P25-1′). -/
theorem mpdSlice_rank_le {m n : ℕ} (l r : Fin D → ℝ)
    (M : Fin (m + n) → Bool → Matrix (Fin D) (Fin D) ℝ) :
    (mpdSlice l r M).rank ≤ D := by
  have hfac : mpdSlice l r M =
      (Matrix.of (fun (u : BitString m) (s : Fin D) => leftSlot l M u s)) *
        (Matrix.of (fun (v : BitString n) (s : Fin D) => rightSlot r M v s))ᵀ := by
    ext u v
    rw [mpdSlice_apply, mpd_slice_eq_sum, Matrix.mul_apply]
    rfl
  rw [hfac]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  refine (Matrix.rank_le_card_width _).trans ?_
  simp

/-! ### Fixing a partial assignment: the conditional matrix -/

/-- The `0`/`1` indicator of "`x` agrees with the partial assignment `s` on the
sites in `S`". -/
def agree {N : ℕ} (S : Finset (Fin N)) (s : ↥S → Bool) (x : BitString N) : ℝ :=
  if ∀ i : ↥S, x i.1 = s i then 1 else 0

@[simp]
lemma agree_of_forall {N : ℕ} {S : Finset (Fin N)} {s : ↥S → Bool} {x : BitString N}
    (h : ∀ i : ↥S, x i.1 = s i) : agree S s x = 1 := by
  simp [agree, h]

@[simp]
lemma agree_of_exists {N : ℕ} {S : Finset (Fin N)} {s : ↥S → Bool} {x : BitString N}
    (h : ∃ i : ↥S, x i.1 ≠ s i) : agree S s x = 0 := by
  obtain ⟨i, hi⟩ := h
  rw [agree, ite_eq_right]
  intro hall
  exact hi (hall i)

/-- The left marginalization matrix: row `a` selects the left halves that agree
with `a` on `A` and with `bL` on `BL`. -/
def margLeft {m : ℕ} (A BL : Finset (Fin m)) (bL : ↥BL → Bool) :
    Matrix (↥A → Bool) (BitString m) ℝ :=
  fun a u => agree A a u * agree BL bL u

/-- The right marginalization matrix: column `c` selects the right halves that
agree with `c` on `C` and with `bR` on `BR`. -/
def margRight {n : ℕ} (C BR : Finset (Fin n)) (bR : ↥BR → Bool) :
    Matrix (BitString n) (↥C → Bool) ℝ :=
  fun v c => agree BR bR v * agree C c v

/-- **The (unnormalized) conditional matrix of an MPD.** The rows are the
assignments on `A ⊆` the left half, the columns the assignments on `C ⊆` the
right half; the sites in `BL` and `BR` are fixed to `bL` and `bR`, and all
remaining sites are summed over. Thus the entry `(a, c)` is
`∑_{rest} p(a, bL, c, bR, rest)`, i.e. `p(a, c | b)` up to the normalizing
scalar `p(b)`. -/
def condMatrix {m n : ℕ} (l r : Fin D → ℝ)
    (M : Fin (m + n) → Bool → Matrix (Fin D) (Fin D) ℝ)
    (A BL : Finset (Fin m)) (C BR : Finset (Fin n))
    (bL : ↥BL → Bool) (bR : ↥BR → Bool) : Matrix (↥A → Bool) (↥C → Bool) ℝ :=
  fun a c => ∑ u : BitString m, ∑ v : BitString n,
    (agree A a u * agree BL bL u) *
      ((agree BR bR v * agree C c v) * mpd l r M (Fin.append u v))

/-- **The conditional matrix factors through the cut matrix.** The row factor
fixes the left sites and the column factor the right sites, so the whole matrix
is a product of three thin matrices, the middle one being the cut matrix. -/
lemma condMatrix_eq_mul {m n : ℕ} (l r : Fin D → ℝ)
    (M : Fin (m + n) → Bool → Matrix (Fin D) (Fin D) ℝ)
    (A BL : Finset (Fin m)) (C BR : Finset (Fin n))
    (bL : ↥BL → Bool) (bR : ↥BR → Bool) :
    condMatrix l r M A BL C BR bL bR =
      margLeft A BL bL * mpdSlice l r M * margRight C BR bR := by
  ext a c
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, margLeft, margRight, condMatrix, mpdSlice_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

/-- **Lemma P25-1′ (rank form).** For an MPD of bond dimension `D`, the
unnormalized conditional matrix obtained by fixing the sites `BL` (left of the
cut) and `BR` (right of the cut) to `bL`, `bR` and varying only `A` and `C` has
rank at most `D`. -/
theorem condMatrix_rank_le {m n : ℕ} (l r : Fin D → ℝ)
    (M : Fin (m + n) → Bool → Matrix (Fin D) (Fin D) ℝ)
    (A BL : Finset (Fin m)) (C BR : Finset (Fin n))
    (bL : ↥BL → Bool) (bR : ↥BR → Bool) :
    (condMatrix l r M A BL C BR bL bR).rank ≤ D := by
  rw [condMatrix_eq_mul]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (mpdSlice_rank_le l r M))

end

end QuantumComplexityTheory.Shallow2DBoundary
