import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Block
import QuantumComplexityTheory.Shallow2DBoundary.ThreeBlock

/-!

# shallow-2d formalization: multi-block tensor factorization (P30-1(3))

`ThreeBlock.lean` proves the three-block form of the tensor decomposition of
P30-1(3): a state that is a product across two cuts on three disjoint blocks is a
product of one factor per block. This file generalizes the statement to an
arbitrary finite family of blocks.

Given a finite family `P : Finset (Finset (Fin n))` of blocks that are pairwise
disjoint and cover the register, and a local state `φ A : (↥A → Bool) → ℂ` for each
block, the **family product state** `familyProductState P φ` has amplitude

`x ↦ ∏ A ∈ P, φ A (x|A)`.

The main theorem `exists_familyProductState_of_rankOne` says that if every block
of such a family is a rank-one cut of `ψ`, then `ψ` is a family product state for
some local factors. This is the `ψ = ⨂_j ψ_{A_j}` half of P30-1(3) for an
arbitrary number of blocks. Its corollary `exists_blocksFamilyProductState`
applies it to the canonical block family `blocks ψ`: a nonzero state on a
nonempty register factors along its own blocks.

The proof is an induction on the block family. Splitting off one block `A` uses
the two-block factor form of a rank-one cut (`isRankOneCut_iff_exists_productState`),
`ψ = u(x_A) · v(x_{Aᶜ})`. The obstruction to applying the induction hypothesis to
`v` is that `v` lives on the block `Aᶜ`, not on the whole register. The key lemma
`isRankOneCutOn_relCompl_of_product` handles exactly this: a rank-one cut of `ψ`
at a block `B ⊆ Aᶜ` is a rank-one cut of `v` as well. Its proof is the amplitude
decomposition of the two factorizations, with a reference assignment fixed on `A`;
no partial trace or matrix rank estimate is needed.

Not claimed here: the uniqueness of the block decomposition of P30-1(3), the
identification of the blocks of the family with the atoms of the cut family, and
the cardinality statement `|F| = 2^b`. Those are developed in `Block.lean`. This
file only supplies the tensor decomposition along a given finite family of cuts,
and along the state's own blocks in `exists_blocksFamilyProductState`; it does
not claim that the local factors are unique and does not formalize the
partial-trace route of the source document.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### The finite-family product state

The local factors are indexed by the blocks themselves, so the family of local
states is a dependent function `(A : Finset (Fin n)) → (↥A → Bool) → ℂ`. -/

/-- **The family product state**: the amplitude of a bit string is the product,
over the blocks of `P`, of the value of the local factor at the restriction of the
string to that block. -/
def familyProductState {n : ℕ} (P : Finset (Finset (Fin n)))
    (φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ) : State n :=
  fun x => ∏ A ∈ P, φ A (restrictBits A x)

/-- `familyProductState` evaluated on a bit string. -/
lemma familyProductState_apply {n : ℕ} (P : Finset (Finset (Fin n)))
    (φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ) (x : BitString n) :
    familyProductState P φ x = ∏ A ∈ P, φ A (restrictBits A x) :=
  rfl

/-! ### Assignments on a block and on its complement inside a block

The induction has to speak about a state on a block `C` of the register and about
the two pieces `T` and `C \ T` of a cut inside `C`. The definitions below are the
index bookkeeping for that; they do not mention states. -/

/-- The positions of `C` that lie outside the block `T`. For `C = univ` this is
the complement finset `complFinset T`. -/
def relCompl {n : ℕ} (C T : Finset (Fin n)) : Finset (Fin n) :=
  C.filter (fun q => q ∉ T)

@[simp] lemma mem_relCompl {n : ℕ} {C T : Finset (Fin n)} {q : Fin n} :
    q ∈ relCompl C T ↔ q ∈ C ∧ q ∉ T := by
  simp [relCompl]

lemma relCompl_subset {n : ℕ} (C T : Finset (Fin n)) : relCompl C T ⊆ C :=
  Finset.filter_subset _ _

/-- Extend an assignment on a block `C` to a bit string by setting the positions
outside `C` to `false`. -/
def fillCover {n : ℕ} (C : Finset (Fin n)) (y : ↥C → Bool) : BitString n :=
  fun q => if h : q ∈ C then y ⟨q, h⟩ else false

/-- Restricting `fillCover C y` to a sub-block `A ⊆ C` gives the restriction of
`y` to `A`. -/
lemma restrictBits_fillCover {n : ℕ} {A C : Finset (Fin n)} (hA : A ⊆ C)
    (y : ↥C → Bool) :
    restrictBits A (fillCover C y) = fun q : ↥A => y ⟨q.1, hA q.2⟩ := by
  funext q
  show (if h : (q : Fin n) ∈ C then y ⟨q.1, h⟩ else false) = y ⟨q.1, hA q.2⟩
  rw [dite_eq_left (hA q.2)]

/-- The extension of a restriction is the original assignment on every
sub-block: for `B ⊆ D ⊆ C`, restricting `fillCover D (y|D)` and `fillCover C y`
to `B` gives the same assignment. -/
lemma restrictBits_fillCover_restrict {n : ℕ} {B D C : Finset (Fin n)}
    (hBD : B ⊆ D) (hDC : D ⊆ C) (y : ↥C → Bool) :
    restrictBits B (fillCover D (fun q : ↥D => y ⟨q.1, hDC q.2⟩)) =
      restrictBits B (fillCover C y) := by
  funext q
  have hqD : (q : Fin n) ∈ D := hBD q.2
  have hqC : (q : Fin n) ∈ C := hDC hqD
  show (if h : (q : Fin n) ∈ D then
      (fun q' : ↥D => y ⟨q'.1, hDC q'.2⟩) ⟨q.1, h⟩ else false) =
    (if h : (q : Fin n) ∈ C then y ⟨q.1, h⟩ else false)
  rw [dite_eq_left hqD, dite_eq_left hqC]

/-- The assignment on `C` obtained by putting an assignment on `T` and one on
`relCompl C T` together. -/
def joinAssign {n : ℕ} (C T : Finset (Fin n)) (a : ↥T → Bool)
    (b : ↥(relCompl C T) → Bool) : ↥C → Bool :=
  fun q => if h : (q : Fin n) ∈ T then a ⟨q.1, h⟩
    else b ⟨q.1, mem_relCompl.mpr ⟨q.2, h⟩⟩

/-- Joining an assignment on `C` with one on `C \ C` recovers the assignment on `C`. -/
lemma joinAssign_self {n : ℕ} (C : Finset (Fin n)) (a : ↥C → Bool)
    (b : ↥(relCompl C C) → Bool) : joinAssign C C a b = a := by
  funext q
  rw [joinAssign, dite_eq_left q.2]

lemma joinAssign_restrict_left {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C)
    (a : ↥T → Bool) (b : ↥(relCompl C T) → Bool) :
    (fun q : ↥T => joinAssign C T a b ⟨q.1, hT q.2⟩) = a := by
  funext q
  show (if h : (q : Fin n) ∈ T then a ⟨q.1, h⟩
    else b ⟨q.1, mem_relCompl.mpr ⟨hT q.2, h⟩⟩) = a q
  rw [dite_eq_left q.2]

lemma joinAssign_restrict_right {n : ℕ} {C T : Finset (Fin n)}
    (a : ↥T → Bool) (b : ↥(relCompl C T) → Bool) :
    (fun q : ↥(relCompl C T) => joinAssign C T a b
      ⟨q.1, (mem_relCompl.mp q.2).1⟩) = b := by
  funext q
  have hqT : (q : Fin n) ∉ T := (mem_relCompl.mp q.2).2
  show (if h : (q : Fin n) ∈ T then a ⟨q.1, h⟩
    else b ⟨q.1, mem_relCompl.mpr ⟨(mem_relCompl.mp q.2).1, h⟩⟩) = b q
  rw [dite_eq_right hqT]

/-- Every assignment on `C` is the join of its restrictions to `T` and to
`relCompl C T`. -/
lemma eq_joinAssign {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C) (y : ↥C → Bool) :
    y = joinAssign C T (fun q : ↥T => y ⟨q.1, hT q.2⟩)
      (fun q : ↥(relCompl C T) => y ⟨q.1, (mem_relCompl.mp q.2).1⟩) := by
  funext q
  by_cases h : (q : Fin n) ∈ T
  · show y q = (if h' : (q : Fin n) ∈ T then
      (fun q' : ↥T => y ⟨q'.1, hT q'.2⟩) ⟨q.1, h'⟩
      else (fun q' : ↥(relCompl C T) => y ⟨q'.1, (mem_relCompl.mp q'.2).1⟩)
        ⟨q.1, mem_relCompl.mpr ⟨q.2, h'⟩⟩)
    rw [dite_eq_left h]
  · show y q = (if h' : (q : Fin n) ∈ T then
      (fun q' : ↥T => y ⟨q'.1, hT q'.2⟩) ⟨q.1, h'⟩
      else (fun q' : ↥(relCompl C T) => y ⟨q'.1, (mem_relCompl.mp q'.2).1⟩)
        ⟨q.1, mem_relCompl.mpr ⟨q.2, h'⟩⟩)
    rw [dite_eq_right h]

/-! ### Cut matrices relative to a block

`cutMatrix ψ T` is defined for a full state `ψ : State n`. For the induction we
need the same construction for a state on a block `C`, with `T ⊆ C`. -/

/-- The cut matrix of the state `σ` on `C`, at the cut `T | C \ T`. -/
def cutMatrixOn {n : ℕ} (C : Finset (Fin n)) (σ : (↥C → Bool) → ℂ)
    (T : Finset (Fin n)) :
    Matrix (↥T → Bool) (↥(relCompl C T) → Bool) ℂ :=
  fun a b => σ (joinAssign C T a b)

/-- The rank of the cut matrix of a state on `C`. -/
def cutRankOn {n : ℕ} (C : Finset (Fin n)) (σ : (↥C → Bool) → ℂ)
    (T : Finset (Fin n)) : ℕ :=
  (cutMatrixOn C σ T).rank

/-- `σ` has a rank-one cut at `T` inside `C`. -/
def IsRankOneCutOn {n : ℕ} (C : Finset (Fin n)) (σ : (↥C → Bool) → ℂ)
    (T : Finset (Fin n)) : Prop :=
  cutRankOn C σ T = 1

/-- **The product form of a rank-one cut on a block.** A rank-one cut of the
state `σ` on `C` at `T` exhibits `σ` as a product of a factor on `T` and a factor
on `C \ T`, both nonzero. -/
lemma exists_factors_of_cutRankOn_eq_one {n : ℕ} {C : Finset (Fin n)}
    {σ : (↥C → Bool) → ℂ} {T : Finset (Fin n)} (hT : T ⊆ C)
    (h : IsRankOneCutOn C σ T) :
    ∃ (u : (↥T → Bool) → ℂ) (v : (↥(relCompl C T) → Bool) → ℂ),
      u ≠ 0 ∧ v ≠ 0 ∧
        ∀ y : ↥C → Bool,
          σ y = u (fun q => y ⟨q.1, hT q.2⟩) *
            v (fun q => y ⟨q.1, (mem_relCompl.mp q.2).1⟩) := by
  classical
  unfold IsRankOneCutOn cutRankOn at h
  obtain ⟨u, v, huv⟩ := exists_vecMulVec_of_rank_eq_one (cutMatrixOn C σ T) h
  have hMne : Matrix.vecMulVec u v ≠ 0 := by
    rw [← huv]
    intro h0
    rw [h0, Matrix.rank_zero] at h
    exact Nat.zero_ne_one h
  refine ⟨u, v, ?_, ?_, ?_⟩
  · intro hu
    apply hMne
    rw [hu]
    ext a b
    simp [Matrix.vecMulVec_apply]
  · intro hv
    apply hMne
    rw [hv]
    ext a b
    simp [Matrix.vecMulVec_apply]
  · intro y
    have hkey := congrFun (congrFun huv (fun q : ↥T => y ⟨q.1, hT q.2⟩))
      (fun q : ↥(relCompl C T) => y ⟨q.1, (mem_relCompl.mp q.2).1⟩)
    rw [Matrix.vecMulVec_apply] at hkey
    change σ (joinAssign C T (fun q : ↥T => y ⟨q.1, hT q.2⟩)
      (fun q : ↥(relCompl C T) => y ⟨q.1, (mem_relCompl.mp q.2).1⟩)) = _ at hkey
    rw [← eq_joinAssign hT y] at hkey
    exact hkey

/-- **The product form gives a rank-one cut.** The converse of
`exists_factors_of_cutRankOn_eq_one`. -/
lemma isRankOneCutOn_of_factors {n : ℕ} {C : Finset (Fin n)}
    {σ : (↥C → Bool) → ℂ} {T : Finset (Fin n)} (hT : T ⊆ C)
    {u : (↥T → Bool) → ℂ} {v : (↥(relCompl C T) → Bool) → ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ y : ↥C → Bool,
      σ y = u (fun q => y ⟨q.1, hT q.2⟩) *
        v (fun q => y ⟨q.1, (mem_relCompl.mp q.2).1⟩)) :
    IsRankOneCutOn C σ T := by
  classical
  unfold IsRankOneCutOn cutRankOn
  have hM : cutMatrixOn C σ T = Matrix.vecMulVec u v := by
    funext a b
    rw [Matrix.vecMulVec_apply]
    change σ (joinAssign C T a b) = u a * v b
    have hkey := h (joinAssign C T a b)
    rw [joinAssign_restrict_left hT a b, joinAssign_restrict_right a b] at hkey
    exact hkey
  rw [hM]
  exact rank_vecMulVec_eq_one u v hu hv

/-! ### The key transfer lemma

If `ψ = u(x_A) · v(x_{Aᶜ})` and `B ⊆ Aᶜ` is a rank-one cut of `ψ`, then `B` is a
rank-one cut of the reduced state `v`. The proof fixes a reference assignment
`a0` of `A` with `u a0 ≠ 0` and evaluates the two factorizations at the string
that agrees with `a0` on `A` and with the given assignment elsewhere. -/

/-- **Transfer of a rank-one cut to the complementary factor.** -/
lemma isRankOneCutOn_relCompl_of_product {n : ℕ} {C A : Finset (Fin n)}
    (hAC : A ⊆ C) {σ : (↥C → Bool) → ℂ} {u : (↥A → Bool) → ℂ}
    {v : (↥(relCompl C A) → Bool) → ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hσ : ∀ y : ↥C → Bool,
      σ y = u (fun q => y ⟨q.1, hAC q.2⟩) *
        v (fun q => y ⟨q.1, (mem_relCompl.mp q.2).1⟩))
    {B : Finset (Fin n)} (hB : B ⊆ relCompl C A)
    (hBrank : IsRankOneCutOn C σ B) :
    IsRankOneCutOn (relCompl C A) v B := by
  classical
  -- `B` is a cut of the whole block `C`
  have hBC : B ⊆ C := fun q hq => (mem_relCompl.mp (hB hq)).1
  -- the two-block factorization at `B`
  obtain ⟨p, q, _hp, _hq, hpq⟩ := exists_factors_of_cutRankOn_eq_one hBC hBrank
  -- a reference assignment of `A` at which `u` does not vanish
  obtain ⟨a0, ha0⟩ : ∃ a0 : ↥A → Bool, u a0 ≠ 0 := by
    by_contra h
    exact hu (funext fun a => not_not.mp (not_exists.mp h a))
  -- the extension of an assignment on `C \ A` by `a0` on `A`
  let extendA : (↥(relCompl C A) → Bool) → ↥C → Bool := fun y r =>
    if h : (r : Fin n) ∈ A then a0 ⟨r.1, h⟩
    else y ⟨r.1, mem_relCompl.mpr ⟨r.2, h⟩⟩
  have hAext : ∀ y : ↥(relCompl C A) → Bool,
      (fun r : ↥A => extendA y ⟨r.1, hAC r.2⟩) = a0 := by
    intro y
    funext r
    show (if h : (r : Fin n) ∈ A then a0 ⟨r.1, h⟩
      else y ⟨r.1, mem_relCompl.mpr ⟨hAC r.2, h⟩⟩) = a0 r
    rw [dite_eq_left r.2]
  have hCext : ∀ y : ↥(relCompl C A) → Bool,
      (fun r : ↥(relCompl C A) => extendA y ⟨r.1, (mem_relCompl.mp r.2).1⟩) = y := by
    intro y
    funext r
    have hrA : (r : Fin n) ∉ A := (mem_relCompl.mp r.2).2
    show (if h : (r : Fin n) ∈ A then a0 ⟨r.1, h⟩
      else y ⟨r.1, mem_relCompl.mpr ⟨(mem_relCompl.mp r.2).1, h⟩⟩) = y r
    rw [dite_eq_right hrA]
  -- the restriction of the extension to `B`
  have hBext : ∀ y : ↥(relCompl C A) → Bool,
      (fun r : ↥B => extendA y ⟨r.1, hBC r.2⟩) =
        fun r : ↥B => y ⟨r.1, hB r.2⟩ := by
    intro y
    funext r
    have hrA : (r : Fin n) ∉ A := (mem_relCompl.mp (hB r.2)).2
    show (if h : (r : Fin n) ∈ A then a0 ⟨r.1, h⟩
      else y ⟨r.1, mem_relCompl.mpr ⟨hBC r.2, h⟩⟩) =
        y ⟨r.1, hB r.2⟩
    rw [dite_eq_right hrA]
  -- the complementary part of the extension
  have hCBeq : ∀ y : ↥(relCompl C A) → Bool,
      (fun r : ↥(relCompl C B) => extendA y ⟨r.1, (mem_relCompl.mp r.2).1⟩) =
        fun r : ↥(relCompl C B) =>
          if h : (r : Fin n) ∈ A then a0 ⟨r.1, h⟩
          else (fun c : ↥(relCompl (relCompl C A) B) =>
              y ⟨c.1, (mem_relCompl.mp c.2).1⟩)
            ⟨r.1, mem_relCompl.mpr
              ⟨mem_relCompl.mpr ⟨(mem_relCompl.mp r.2).1, h⟩,
                (mem_relCompl.mp r.2).2⟩⟩ := by
    intro y
    funext r
    by_cases hrA : (r : Fin n) ∈ A
    · simp only [extendA, dite_eq_left hrA]
    · simp only [extendA, dite_eq_right hrA]
  -- the factors on `B` and on `(C \ A) \ B`
  let p' : (↥B → Bool) → ℂ := fun b => p b / u a0
  let q' : (↥(relCompl (relCompl C A) B) → Bool) → ℂ := fun c =>
    q (fun r : ↥(relCompl C B) =>
      if h : (r : Fin n) ∈ A then a0 ⟨r.1, h⟩
      else c ⟨r.1, mem_relCompl.mpr
        ⟨mem_relCompl.mpr ⟨(mem_relCompl.mp r.2).1, h⟩,
          (mem_relCompl.mp r.2).2⟩⟩)
  refine isRankOneCutOn_of_factors (u := p') (v := q') hB ?_ ?_ ?_
  · -- `p' ≠ 0`
    intro h0
    apply _hp
    funext b
    have hb : p b / u a0 = 0 := congrFun h0 b
    exact (div_eq_zero_iff.mp hb).resolve_right ha0
  · -- `q' ≠ 0`
    intro h0
    apply hv
    funext y
    have h1 : σ (extendA y) = u a0 * v y := by
      rw [hσ (extendA y), hAext y, hCext y]
    have h2 : σ (extendA y) = p (fun r : ↥B => y ⟨r.1, hB r.2⟩) *
        q (fun r : ↥(relCompl C B) =>
          if h : (r : Fin n) ∈ A then a0 ⟨r.1, h⟩
          else (fun c : ↥(relCompl (relCompl C A) B) =>
              y ⟨c.1, (mem_relCompl.mp c.2).1⟩)
            ⟨r.1, mem_relCompl.mpr
              ⟨mem_relCompl.mpr ⟨(mem_relCompl.mp r.2).1, h⟩,
                (mem_relCompl.mp r.2).2⟩⟩) := by
      rw [hpq (extendA y), hBext y, hCBeq y]
    have hq0 : q (fun r : ↥(relCompl C B) =>
          if h : (r : Fin n) ∈ A then a0 ⟨r.1, h⟩
          else (fun c : ↥(relCompl (relCompl C A) B) =>
              y ⟨c.1, (mem_relCompl.mp c.2).1⟩)
            ⟨r.1, mem_relCompl.mpr
              ⟨mem_relCompl.mpr ⟨(mem_relCompl.mp r.2).1, h⟩,
                (mem_relCompl.mp r.2).2⟩⟩) = 0 := by
      have := congrFun h0 (fun c : ↥(relCompl (relCompl C A) B) =>
        y ⟨c.1, (mem_relCompl.mp c.2).1⟩)
      simpa only [q', Pi.zero_apply] using this
    rw [hq0, mul_zero] at h2
    -- `u a0 * v y = 0` and `u a0 ≠ 0`
    exact (mul_eq_zero.mp (h1.symm.trans h2)).resolve_left ha0
  · -- the product form of `v`
    intro y
    have h1 : σ (extendA y) = u a0 * v y := by
      rw [hσ (extendA y), hAext y, hCext y]
    have h2 : σ (extendA y) = p (fun r : ↥B => y ⟨r.1, hB r.2⟩) *
        q' (fun c : ↥(relCompl (relCompl C A) B) => y ⟨c.1, (mem_relCompl.mp c.2).1⟩) := by
      rw [hpq (extendA y), hBext y, hCBeq y]
    have hmul : u a0 * v y = p (fun r : ↥B => y ⟨r.1, hB r.2⟩) *
        q' (fun c : ↥(relCompl (relCompl C A) B) => y ⟨c.1, (mem_relCompl.mp c.2).1⟩) := by
      rw [← h1, h2]
    calc v y = (u a0 * v y) / u a0 := by field_simp
      _ = (p (fun r : ↥B => y ⟨r.1, hB r.2⟩) *
            q' (fun c : ↥(relCompl (relCompl C A) B) => y ⟨c.1, (mem_relCompl.mp c.2).1⟩)) /
            u a0 := by rw [hmul]
      _ = p' (fun r : ↥B => y ⟨r.1, hB r.2⟩) *
            q' (fun c : ↥(relCompl (relCompl C A) B) => y ⟨c.1, (mem_relCompl.mp c.2).1⟩) := by
          simp only [p']
          field_simp

/-! ### The induction over the block family -/

/-- **Family product on a covered block.** If `P` is a pairwise disjoint family of
rank-one cuts of the state `σ` on `C`, and the union of `P` is `C`, then `σ` is a
product of one local factor per block. -/
theorem exists_familyProductState_of_rankOne_cover {n : ℕ} :
    ∀ P : Finset (Finset (Fin n)), P.Nonempty →
      ∀ (C : Finset (Fin n)) (σ : (↥C → Bool) → ℂ),
        (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) →
        P.biUnion id = C →
        (∀ A ∈ P, IsRankOneCutOn C σ A) →
        ∃ φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ,
          ∀ y : ↥C → Bool,
            σ y = ∏ A ∈ P, φ A (restrictBits A (fillCover C y)) := by
  intro P
  induction P using Finset.induction with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert A Q hAQ ih =>
      intro _ C σ hdisj hcover hrank
      rcases Q.eq_empty_or_nonempty with hQ | hQne
      · -- the family is the singleton `{A}`, so `A = C`
        subst hQ
        have hAC : A = C := by simpa using hcover
        subst hAC
        refine ⟨fun B a => if h : B = A then
          σ (fun q : ↥A => a ⟨q.1, by rw [h]; exact q.2⟩) else 0, ?_⟩
        intro y
        rw [Finset.prod_insert hAQ, Finset.prod_empty, mul_one]
        simp only [dite_eq_left trivial]
        rw [restrictBits_fillCover (Finset.Subset.refl A)]
      · -- the general step: split off the block `A`
        have hAC : A ⊆ C := by
          intro q hq
          rw [← hcover]
          exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_insert_self A Q, hq⟩
        have hQcover : Q.biUnion id = relCompl C A := by
          ext q
          constructor
          · intro hq
            obtain ⟨B, hB, hqB⟩ := Finset.mem_biUnion.mp hq
            have hqC : q ∈ C := by
              rw [← hcover]
              exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_insert_of_mem hB, hqB⟩
            have hqA : q ∉ A := by
              obtain ⟨B, hB, hqB⟩ := Finset.mem_biUnion.mp hq
              intro hqA
              exact Finset.disjoint_left.mp
                (hdisj A (Finset.mem_insert_self A Q) B
                  (Finset.mem_insert_of_mem hB)
                  (fun h => hAQ (h ▸ hB))) hqA hqB
            exact mem_relCompl.mpr ⟨hqC, hqA⟩
          · intro hq
            obtain ⟨hqC, hqA⟩ := mem_relCompl.mp hq
            have hq' : q ∈ (insert A Q).biUnion id := by
              rw [hcover]; exact hqC
            obtain ⟨B, hB, hqB⟩ := Finset.mem_biUnion.mp hq'
            rcases Finset.mem_insert.mp hB with hBA | hBQ
            · exact absurd (hBA ▸ hqB) hqA
            · exact Finset.mem_biUnion.mpr ⟨B, hBQ, hqB⟩
        have hdisj' : ∀ B ∈ Q, ∀ B' ∈ Q, B ≠ B' → Disjoint B B' :=
          fun B hB B' hB' hne =>
            hdisj B (Finset.mem_insert_of_mem hB) B' (Finset.mem_insert_of_mem hB') hne
        obtain ⟨u, v, hu, hv, hσ⟩ :=
          exists_factors_of_cutRankOn_eq_one hAC
            (hrank A (Finset.mem_insert_self A Q))
        have hBrank : ∀ B ∈ Q, IsRankOneCutOn (relCompl C A) v B := by
          intro B hB
          have hBD : B ⊆ relCompl C A := by
            intro q hq
            rw [← hQcover]
            exact Finset.mem_biUnion.mpr ⟨B, hB, hq⟩
          exact isRankOneCutOn_relCompl_of_product hAC hu hv hσ hBD
            (hrank B (Finset.mem_insert_of_mem hB))
        obtain ⟨φ, hφ⟩ := ih hQne (relCompl C A) v hdisj' hQcover hBrank
        let Φ : (B : Finset (Fin n)) → (↥B → Bool) → ℂ := fun B =>
          if h : B = A then fun a =>
            u (fun q : ↥A => a ⟨q.1, by rw [h]; exact q.2⟩) else φ B
        refine ⟨Φ, ?_⟩
        intro y
        have hΦA : Φ A (restrictBits A (fillCover C y)) =
            u (fun q : ↥A => y ⟨q.1, hAC q.2⟩) := by
          simp only [Φ, dite_eq_left rfl]
          rw [restrictBits_fillCover hAC]
        have hΦB : ∀ B ∈ Q,
            Φ B (restrictBits B (fillCover C y)) =
              φ B (restrictBits B (fillCover (relCompl C A)
                (fun q : ↥(relCompl C A) => y ⟨q.1, (mem_relCompl.mp q.2).1⟩))) := by
          intro B hB
          have hBA : B ≠ A := fun h => hAQ (h ▸ hB)
          have hBD : B ⊆ relCompl C A := by
            intro q hq
            rw [← hQcover]
            exact Finset.mem_biUnion.mpr ⟨B, hB, hq⟩
          simp only [Φ, dite_eq_right hBA]
          congr 1
          rw [restrictBits_fillCover_restrict hBD (relCompl_subset C A) y]
        rw [Finset.prod_insert hAQ, hΦA, hσ y]
        have hprod : (∏ B ∈ Q, Φ B (restrictBits B (fillCover C y))) =
            ∏ B ∈ Q, φ B (restrictBits B (fillCover (relCompl C A)
              (fun q : ↥(relCompl C A) => y ⟨q.1, (mem_relCompl.mp q.2).1⟩))) :=
          Finset.prod_congr rfl (fun B hB => hΦB B hB)
        rw [hprod, hφ (fun q : ↥(relCompl C A) => y ⟨q.1, (mem_relCompl.mp q.2).1⟩)]

/-! ### The main theorem: multi-block factorization

For the whole register, `C = univ` and `relCompl univ T = complFinset T`, so the
cut matrices agree with the global ones. -/

/-- On the full register, a cut matrix relative to `univ` is the usual cut
matrix. -/
lemma cutMatrixOn_univ_eq_cutMatrix {n : ℕ} (ψ : State n) (T : Finset (Fin n)) :
    cutMatrixOn Finset.univ
      (fun y : ↥(Finset.univ : Finset (Fin n)) → Bool =>
        ψ (fun q => y ⟨q, Finset.mem_univ q⟩)) T =
      cutMatrix ψ T := by
  funext a b
  show (fun y : ↥(Finset.univ : Finset (Fin n)) → Bool =>
      ψ (fun q => y ⟨q, Finset.mem_univ q⟩))
      (joinAssign Finset.univ T a b) =
    ψ (fun q : Fin n => if h : q ∈ T then a ⟨q, h⟩ else
      b ⟨q, by simp [h]⟩)
  have hjoin : joinAssign Finset.univ T a b =
      fun q : ↥(Finset.univ : Finset (Fin n)) =>
        if h : (q : Fin n) ∈ T then a ⟨q.1, h⟩ else
          b ⟨q.1, mem_relCompl.mpr ⟨q.2, h⟩⟩ := rfl
  rw [hjoin]

/-- A rank-one cut of `ψ` is a rank-one cut on the full register in the relative
form. -/
lemma isRankOneCutOn_univ_of_isRankOneCut {n : ℕ} {ψ : State n}
    {T : Finset (Fin n)} (h : IsRankOneCut ψ T) :
    IsRankOneCutOn Finset.univ
      (fun y : ↥(Finset.univ : Finset (Fin n)) → Bool =>
        ψ (fun q => y ⟨q, Finset.mem_univ q⟩)) T := by
  unfold IsRankOneCutOn cutRankOn
  rw [cutMatrixOn_univ_eq_cutMatrix]
  exact h

/-- Restricting `fillCover univ (x|univ)` to a block gives the restriction of
`x`. -/
lemma restrictBits_fillCover_univ_restrict {n : ℕ} (A : Finset (Fin n))
    (x : BitString n) :
    restrictBits A (fillCover Finset.univ
      (fun q : ↥(Finset.univ : Finset (Fin n)) => x q.1)) = restrictBits A x := by
  funext q
  show (if h : (q : Fin n) ∈ Finset.univ then
      (fun q' : ↥(Finset.univ : Finset (Fin n)) => x q'.1) ⟨q.1, h⟩ else false) = x q.1
  rw [dite_eq_left (Finset.mem_univ q.1)]

/-- **P30-1(3), multi-block factorization.** Let `P` be a nonempty family of
pairwise disjoint blocks covering the register. If every block of `P` is a
rank-one cut of `ψ`, then `ψ` is a product of one local factor per block.

The nonemptiness of `P` is necessary: for `P = ∅` the product state is the
constant `1`, which an arbitrary state on the empty register need not be. -/
theorem exists_familyProductState_of_rankOne {n : ℕ}
    {P : Finset (Finset (Fin n))} {ψ : State n}
    (hne : P.Nonempty)
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (hrank : ∀ A ∈ P, IsRankOneCut ψ A) :
    ∃ φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ,
      ψ = familyProductState P φ := by
  classical
  obtain ⟨φ, hφ⟩ := exists_familyProductState_of_rankOne_cover P hne Finset.univ
    (fun y : ↥(Finset.univ : Finset (Fin n)) → Bool =>
      ψ (fun q => y ⟨q, Finset.mem_univ q⟩))
    hdisj hcover (fun A hA => isRankOneCutOn_univ_of_isRankOneCut (hrank A hA))
  refine ⟨φ, funext fun x => ?_⟩
  have key := hφ (fun q : ↥(Finset.univ : Finset (Fin n)) => x q.1)
  have harg : (fun q : Fin n =>
      (fun q' : ↥(Finset.univ : Finset (Fin n)) => x q'.1) ⟨q, Finset.mem_univ q⟩) = x := by
    funext q
    rfl
  rw [harg] at key
  rw [key, familyProductState_apply]
  apply Finset.prod_congr rfl
  intro A _
  rw [restrictBits_fillCover_univ_restrict A x]

/-! ### The block product form of a state

The canonical block family `blocks ψ` supplies the hypotheses of the multi-block
factorization: it is nonempty when the register is, its members are pairwise
disjoint and cover the register, and each member is a rank-one cut. Applying
`exists_familyProductState_of_rankOne` to this family gives the block product
form of P30-1(3) for the state's own blocks.

This is a decomposition statement only. The local factors are not asserted to
be unique or to be recovered by a partial trace; the uniqueness of the block
decomposition as a tensor-product partition, and the partial-trace route of the
source document, are not formalized here. -/

/-- **P30-1(3): the block product form.** A nonzero state on a nonempty register
is the product of one local factor per block of its own cut family. -/
theorem exists_blocksFamilyProductState {n : ℕ} {ψ : State n}
    (hψ : ψ ≠ 0) (hn : 0 < n) :
    ∃ φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ,
      ψ = familyProductState (blocks ψ) φ := by
  classical
  -- the register is nonempty, so `blocks ψ` is a nonempty family
  have hne : (blocks ψ).Nonempty :=
    ⟨blockOf ψ ⟨0, hn⟩, mem_blocks.mpr ⟨⟨0, hn⟩, rfl⟩⟩
  -- distinct blocks are disjoint
  have hdisj : ∀ A ∈ blocks ψ, ∀ B ∈ blocks ψ, A ≠ B → Disjoint A B := by
    intro A hA B hB hAB
    rcases eq_or_disjoint_of_mem_blocks hψ hA hB with h | hd
    · exact absurd h hAB
    · exact hd
  -- every block is a rank-one cut of `ψ`
  have hrank : ∀ A ∈ blocks ψ, IsRankOneCut ψ A := by
    intro A hA
    obtain ⟨x, rfl⟩ := mem_blocks.mp hA
    exact blockOf_mem_cutFamily hψ x
  exact exists_familyProductState_of_rankOne (P := blocks ψ) hne hdisj
    (blocks_biUnion_id ψ) hrank

end

end QuantumComplexityTheory.Shallow2DBoundary
