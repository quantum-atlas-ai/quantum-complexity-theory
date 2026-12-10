import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.Rank
import QuantumComplexityTheory.Shallow2DBoundary.FamilyProduct
import QuantumComplexityTheory.Shallow2DBoundary.StripFactor

/-!

# shallow-2d formalization: rank multiplicativity under the Kronecker product (T9.7)

T9.7 decomposes a state prepared by a strip-local circuit along the strips and
predicts the **product formula for the cut rank**

`cutRank ψ S = ∏_j cutRank (ψ restricted to the strip R_j) (S ∩ R_j)`.

The last open ingredient on the linear-algebra side is the multiplicativity of the
matrix rank under the Kronecker (tensor) product of matrices. `StripFactor.lean`
records this as the missing step; this file supplies it.

## Contents

* `kron A B`: the Kronecker product of `A : Matrix α β R` and `B : Matrix γ δ R`,
  indexed by `α × γ` and `β × δ` (an alias of `Matrix.kroneckerMap (· * ·)`);
* `tensorProduct_map_injective`: over a field the tensor product of
  two injective linear maps is injective (via a left inverse of each factor);
* `finrank_range_tensorProduct_map`: the dimension of the image of `f ⊗ g` is the
  product of the dimensions of the images of `f` and `g`; this is where
  `Module.finrank_tensorProduct` (the `finrank` companion of `rank_tensorProduct`
  in `Mathlib/LinearAlgebra/Dimension/Constructions.lean`) is used;
* `rank_kron`: `Matrix.rank (kron A B) = Matrix.rank A * Matrix.rank B`, by
  transporting `A ⊗ₖ B` to `TensorProduct.map` along the bases
  `Pi.basisFun ⊗ Pi.basisFun` (`Matrix.toLin_kronecker`).

The file then specializes to the two-strip case of `StripFactor.lean`: a state that
is a product of two strip-local factors has a cut matrix that is, up to the
reindexing induced by the strip partition, the Kronecker product of the two local
cut matrices, whence the two-strip cut-rank product formula.

The second half iterates this formula over an arbitrary finite family of blocks:

* `rank_submatrix_of_surjective`: precomposing the two index sets with surjective
  maps leaves the rank unchanged (repeated rows and columns span the same spaces);
* `cutRankOn_inflate`: padding a block `C` to a block `C' ⊇ C` with coordinates on
  which the local state does not depend leaves the relative cut rank unchanged;
* `cutRank_twoStrip_general`: the two-block cut-rank product needs only
  `Disjoint R1 R2`, not the covering hypothesis of `cutRank_twoStrip`;
* `cutRank_familyProductState_general` and `cutRank_familyProductState`: for a
  pairwise disjoint finite family `P` of blocks,
  `cutRank (familyProductState P φ) S = ∏ A ∈ P, cutRankOn A (φ A) (S ∩ A)`, by
  `Finset.induction`: splitting off a block `A` writes the state as
  `twoStripState A (Q.biUnion id) (φ A) ψ`, and the remaining factor `ψ` is
  transported to the full register with `cutRankOn_inflate`;
* `cutRank_stripProduct`: the strip form
  `cutRank (blockProduct (stripFamily n) σ) S = ∏ A, cutRankOn A (σ A) (S ∩ A)`, and
  `exists_cutRank_stripProduct_of_circuit`, which applies it to a circuit all of
  whose gates stay inside one strip.

The gate set is then closed under **arbitrary-angle controlled phases**:
`exists_cutRank_stripProduct_applyCPhase` states that one `CPhase i j θ` with both
qubits in a strip preserves the strip product form and the rank product, and
`exists_cutRank_stripProduct_of_cphaseCircuit` does the same for the explicit
two-gate circuit `H` then `CPhase i j θ`. Both use only `StripFactor.gateWithin_CPhase`:
the angle `θ` never enters the support bookkeeping.

Nothing here claims T9.7 as a whole. The rank product is proved for a block family
**given as local factors**: the identification of those factors with the states
prepared by the individual strip sub-circuits, the Schmidt-rank bounds, and the
simulation/sampling cost of the source document are not formalized.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped TensorProduct

/-! ### The Kronecker product of matrices -/

/-- **The Kronecker product** of `A : Matrix α β R` and `B : Matrix γ δ R`: the
matrix indexed by `α × γ` and `β × δ` with entries `A i₁ j₁ * B i₂ j₂`. -/
def kron {R : Type*} [Mul R] {α β γ δ : Type*}
    (A : Matrix α β R) (B : Matrix γ δ R) : Matrix (α × γ) (β × δ) R :=
  Matrix.kroneckerMap (· * ·) A B

@[simp]
lemma kron_apply {R : Type*} [Mul R] {α β γ δ : Type*}
    (A : Matrix α β R) (B : Matrix γ δ R) (i₁ i₂ j₁ j₂) :
    kron A B (i₁, i₂) (j₁, j₂) = A i₁ j₁ * B i₂ j₂ :=
  rfl

/-- The Kronecker product is `Matrix.kronecker`, i.e. the notation `⊗ₖ`. -/
lemma kron_eq_kronecker {R : Type*} [Mul R] {α β γ δ : Type*}
    (A : Matrix α β R) (B : Matrix γ δ R) :
    kron A B = Matrix.kronecker A B :=
  rfl

/-! ### Injectivity and the range of `TensorProduct.map`

Both statements are proved for a field: there every linear map whose kernel is
trivial has a left inverse, which makes the tensor product of two injective maps
injective without any flatness bookkeeping. -/

section TensorMap

variable {K : Type*} [Field K]
variable {M N P Q : Type*}
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
variable [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]

/-- **The tensor product of two injective linear maps is injective.** -/
theorem tensorProduct_map_injective {f : M →ₗ[K] P} {g : N →ₗ[K] Q}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  obtain ⟨f', hf'⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨g', hg'⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  have hcomp : TensorProduct.map f' g' ∘ₗ TensorProduct.map f g = LinearMap.id := by
    rw [← TensorProduct.map_comp, hf', hg', TensorProduct.map_id]
  have hleft : ∀ x : M ⊗[K] N, TensorProduct.map f' g' (TensorProduct.map f g x) = x :=
    fun x => congrArg (fun L : (M ⊗[K] N) →ₗ[K] (M ⊗[K] N) => L x) hcomp
  intro x y hxy
  rw [← hleft x, ← hleft y, hxy]

/-- The inclusion of submodules is injective, in the tensor product form. -/
theorem tensorProduct_mapIncl_injective (p : Submodule K P) (q : Submodule K Q) :
    Function.Injective (TensorProduct.mapIncl p q) :=
  tensorProduct_map_injective p.subtype_injective q.subtype_injective

/-- **The image of `f ⊗ g` has the product of the dimensions of the images of `f`
and `g`.** This is the linear-map form of `rank (M ⊗ N) = rank M * rank N`. -/
theorem finrank_range_tensorProduct_map (f : M →ₗ[K] P) (g : N →ₗ[K] Q) :
    Module.finrank K (LinearMap.range (TensorProduct.map f g)) =
      Module.finrank K (LinearMap.range f) * Module.finrank K (LinearMap.range g) := by
  have hrange : LinearMap.range (TensorProduct.map f g) =
      LinearMap.range (TensorProduct.mapIncl (LinearMap.range f) (LinearMap.range g)) := by
    rw [TensorProduct.range_map, ← TensorProduct.range_mapIncl]
  rw [hrange, LinearMap.finrank_range_of_inj
    (tensorProduct_mapIncl_injective (LinearMap.range f) (LinearMap.range g))]
  exact Module.finrank_tensorProduct

end TensorMap

/-! ### Rank multiplicativity for the Kronecker product

`Matrix.rank A` is `Module.finrank K (range A.mulVecLin)`. Transporting along the bases
`Pi.basisFun K α ⊗ Pi.basisFun K γ` of `(α → K) ⊗ (γ → K)` turns `kron A B` into
`TensorProduct.map A.toLin B.toLin` (`Matrix.toLin_kronecker`), so the previous
section gives the product formula.
-/

/-- **The rank of a Kronecker product is the product of the ranks.** -/
theorem rank_kron {K : Type*} [Field K] {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (A : Matrix α β K) (B : Matrix γ δ K) :
    Matrix.rank (kron A B) = Matrix.rank A * Matrix.rank B := by
  classical
  -- the two bases of the tensor product coming from the standard bases
  set bα := Pi.basisFun K α with hbα
  set bβ := Pi.basisFun K β with hbβ
  set bγ := Pi.basisFun K γ with hbγ
  set bδ := Pi.basisFun K δ with hbδ
  -- transport the Kronecker product to `TensorProduct.map`
  have htoLin : (Matrix.toLin (bβ.tensorProduct bδ) (bα.tensorProduct bγ)
      (kron A B)) =
      TensorProduct.map (Matrix.toLin bβ bα A) (Matrix.toLin bδ bγ B) := by
    rw [← Matrix.toLin_kronecker (bM := bβ) (bN := bδ) (bM' := bα) (bN' := bγ)]
    rfl
  have hkron : Matrix.rank (kron A B) =
      Module.finrank K (LinearMap.range (TensorProduct.map (Matrix.toLin bβ bα A)
        (Matrix.toLin bδ bγ B))) := by
    rw [Matrix.rank_eq_finrank_range_toLin (kron A B) (bα.tensorProduct bγ)
      (bβ.tensorProduct bδ), htoLin]
  have hA : Matrix.rank A = Module.finrank K (LinearMap.range (Matrix.toLin bβ bα A)) :=
    Matrix.rank_eq_finrank_range_toLin A bα bβ
  have hB : Matrix.rank B = Module.finrank K (LinearMap.range (Matrix.toLin bδ bγ B)) :=
    Matrix.rank_eq_finrank_range_toLin B bγ bδ
  rw [hkron, finrank_range_tensorProduct_map, hA, hB]

/-! ### The two-strip product state and its cut matrix

Let `R1`, `R2` be disjoint blocks covering the register and let `ψ` be the product
of the two local factors `φ1`, `φ2`. The cut at `S` splits the two index sets of
`cutMatrix ψ S`:

* assignments on `S` split into assignments on `S ∩ R1` and on `S ∩ R2`;
* assignments on `Sᶜ` split into assignments on `R1 \ S` and on `R2 \ S`.

Along these reindexings the cut matrix becomes the Kronecker product of the two
local cut matrices `cutMatrixOn R1 φ1 (S ∩ R1)` and `cutMatrixOn R2 φ2 (S ∩ R2)`,
so `rank_kron` turns the cut rank into the product of the two local cut ranks.
-/

/-- Membership in the complement index type of `cutMatrix`: this is `complFinset S`
written as the filter that `cutMatrix` uses, so that the two types match syntactically. -/
lemma mem_complFilter {n : ℕ} {S : Finset (Fin n)} {q : Fin n} :
    q ∈ Finset.univ.filter (fun q : Fin n => q ∉ S) ↔ q ∉ S := by
  simp

/-- The state that is the product of one local factor on `R1` and one on `R2`. -/
def twoStripState {n : ℕ} (R1 R2 : Finset (Fin n))
    (φ1 : (↥R1 → Bool) → ℂ) (φ2 : (↥R2 → Bool) → ℂ) : State n :=
  fun x => φ1 (restrictBits R1 x) * φ2 (restrictBits R2 x)

/-- `twoStripState` is the family product state of the two-element family `{R1, R2}`,
i.e. the product state produced by `StripFactor.exists_stripProductState_of_circuit`
for a two-strip register. -/
lemma familyProductState_pair {n : ℕ} {R1 R2 : Finset (Fin n)} (h : R1 ≠ R2)
    (φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ) :
    familyProductState ({R1, R2} : Finset (Finset (Fin n))) φ =
      twoStripState R1 R2 (φ R1) (φ R2) := by
  funext x
  rw [twoStripState, familyProductState_apply, Finset.prod_insert (by simpa using h),
    Finset.prod_singleton]

/-- Membership in a cover of the register by two blocks. -/
lemma mem_or_of_union_eq_univ {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hcover : R1 ∪ R2 = Finset.univ) (q : Fin n) : q ∈ R1 ∨ q ∈ R2 := by
  have h : q ∈ R1 ∪ R2 := by rw [hcover]; exact Finset.mem_univ q
  exact Finset.mem_union.mp h

/-- **The assignments on `S` split over the two blocks.** -/
def assignSplit {n : ℕ} {R1 R2 : Finset (Fin n)} (hcover : R1 ∪ R2 = Finset.univ)
    (hdisj : Disjoint R1 R2) (S : Finset (Fin n)) :
    (↥S → Bool) ≃ (↥(S ∩ R1) → Bool) × (↥(S ∩ R2) → Bool) where
  toFun a :=
    (fun q => a ⟨q.1, (Finset.mem_inter.mp q.2).1⟩,
     fun q => a ⟨q.1, (Finset.mem_inter.mp q.2).1⟩)
  invFun p q :=
    if h : (q : Fin n) ∈ R1 then
      p.1 ⟨q.1, Finset.mem_inter.mpr ⟨q.2, h⟩⟩
    else
      p.2 ⟨q.1, Finset.mem_inter.mpr
        ⟨q.2, Or.resolve_left (mem_or_of_union_eq_univ hcover q.1) h⟩⟩
  left_inv a := by
    funext q
    by_cases h : (q : Fin n) ∈ R1
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext q
      simp only [dite_eq_left (Finset.mem_inter.mp q.2).2]
    · funext q
      have hq2 : (q : Fin n) ∈ R2 := (Finset.mem_inter.mp q.2).2
      have hq1 : (q : Fin n) ∉ R1 := fun h => Finset.disjoint_left.mp hdisj h hq2
      simp only [dite_eq_right hq1]

/-- The value of `assignSplit.symm`. -/
@[simp]
lemma assignSplit_symm_apply {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hcover : R1 ∪ R2 = Finset.univ) (hdisj : Disjoint R1 R2)
    (S : Finset (Fin n)) (p : (↥(S ∩ R1) → Bool) × (↥(S ∩ R2) → Bool)) (q : ↥S) :
    (assignSplit hcover hdisj S).symm p q =
      if h : (q : Fin n) ∈ R1 then p.1 ⟨q.1, Finset.mem_inter.mpr ⟨q.2, h⟩⟩
      else p.2 ⟨q.1, Finset.mem_inter.mpr
        ⟨q.2, Or.resolve_left (mem_or_of_union_eq_univ hcover q.1) h⟩⟩ :=
  rfl

/-- The first component of `assignSplit.symm` restricts to the first factor. -/
lemma assignSplit_symm_fst {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hcover : R1 ∪ R2 = Finset.univ) (hdisj : Disjoint R1 R2)
    (S : Finset (Fin n)) (p : (↥(S ∩ R1) → Bool) × (↥(S ∩ R2) → Bool)) :
    (fun q : ↥(S ∩ R1) =>
        (assignSplit hcover hdisj S).symm p ⟨q.1, (Finset.mem_inter.mp q.2).1⟩) = p.1 := by
  funext q
  rw [assignSplit_symm_apply, dite_eq_left (Finset.mem_inter.mp q.2).2]

/-- The second component of `assignSplit.symm` restricts to the second factor. -/
lemma assignSplit_symm_snd {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hcover : R1 ∪ R2 = Finset.univ) (hdisj : Disjoint R1 R2)
    (S : Finset (Fin n)) (p : (↥(S ∩ R1) → Bool) × (↥(S ∩ R2) → Bool)) :
    (fun q : ↥(S ∩ R2) =>
        (assignSplit hcover hdisj S).symm p ⟨q.1, (Finset.mem_inter.mp q.2).1⟩) = p.2 := by
  funext q
  have hq1 : (q : Fin n) ∉ R1 :=
    fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_inter.mp q.2).2
  rw [assignSplit_symm_apply, dite_eq_right hq1]

/-- **The assignments on the complement of `S` split over the two blocks.** -/
def assignSplitCompl {n : ℕ} {R1 R2 : Finset (Fin n)} (hcover : R1 ∪ R2 = Finset.univ)
    (hdisj : Disjoint R1 R2) (S : Finset (Fin n)) :
    (↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) ≃
      (↥(relCompl R1 (S ∩ R1)) → Bool) × (↥(relCompl R2 (S ∩ R2)) → Bool) where
  toFun b :=
    (fun q => b ⟨q.1, mem_complFilter.mpr (fun hqS =>
        (mem_relCompl.mp q.2).2 (Finset.mem_inter.mpr ⟨hqS, (mem_relCompl.mp q.2).1⟩))⟩,
     fun q => b ⟨q.1, mem_complFilter.mpr (fun hqS =>
        (mem_relCompl.mp q.2).2 (Finset.mem_inter.mpr ⟨hqS, (mem_relCompl.mp q.2).1⟩))⟩)
  invFun p q :=
    if h : (q : Fin n) ∈ R1 then
      p.1 ⟨q.1, mem_relCompl.mpr
        ⟨h, fun hq => (mem_complFilter.mp q.2) (Finset.mem_inter.mp hq).1⟩⟩
    else
      p.2 ⟨q.1, mem_relCompl.mpr
        ⟨Or.resolve_left (mem_or_of_union_eq_univ hcover q.1) h,
          fun hq => (mem_complFilter.mp q.2) (Finset.mem_inter.mp hq).1⟩⟩
  left_inv b := by
    funext q
    by_cases h : (q : Fin n) ∈ R1
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext q
      simp only [dite_eq_left (mem_relCompl.mp q.2).1]
    · funext q
      have hq2 : (q : Fin n) ∈ R2 := (mem_relCompl.mp q.2).1
      have hq1 : (q : Fin n) ∉ R1 := fun h => Finset.disjoint_left.mp hdisj h hq2
      simp only [dite_eq_right hq1]

/-- The value of `assignSplitCompl.symm`. -/
@[simp]
lemma assignSplitCompl_symm_apply {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hcover : R1 ∪ R2 = Finset.univ) (hdisj : Disjoint R1 R2)
    (S : Finset (Fin n))
    (p : (↥(relCompl R1 (S ∩ R1)) → Bool) × (↥(relCompl R2 (S ∩ R2)) → Bool))
    (q : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S))) :
    (assignSplitCompl hcover hdisj S).symm p q =
      if h : (q : Fin n) ∈ R1 then
        p.1 ⟨q.1, mem_relCompl.mpr
          ⟨h, fun hq => (mem_complFilter.mp q.2) (Finset.mem_inter.mp hq).1⟩⟩
      else
        p.2 ⟨q.1, mem_relCompl.mpr
          ⟨Or.resolve_left (mem_or_of_union_eq_univ hcover q.1) h,
            fun hq => (mem_complFilter.mp q.2) (Finset.mem_inter.mp hq).1⟩⟩ :=
  rfl

/-- The first component of `assignSplitCompl.symm` restricts to the first factor. -/
lemma assignSplitCompl_symm_fst {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hcover : R1 ∪ R2 = Finset.univ) (hdisj : Disjoint R1 R2)
    (S : Finset (Fin n))
    (p : (↥(relCompl R1 (S ∩ R1)) → Bool) × (↥(relCompl R2 (S ∩ R2)) → Bool)) :
    (fun q : ↥(relCompl R1 (S ∩ R1)) =>
        (assignSplitCompl hcover hdisj S).symm p
          ⟨q.1, mem_complFilter.mpr (fun hqS =>
            (mem_relCompl.mp q.2).2
              (Finset.mem_inter.mpr ⟨hqS, (mem_relCompl.mp q.2).1⟩))⟩) = p.1 := by
  funext q
  rw [assignSplitCompl_symm_apply, dite_eq_left (mem_relCompl.mp q.2).1]

/-- The second component of `assignSplitCompl.symm` restricts to the second factor. -/
lemma assignSplitCompl_symm_snd {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hcover : R1 ∪ R2 = Finset.univ) (hdisj : Disjoint R1 R2)
    (S : Finset (Fin n))
    (p : (↥(relCompl R1 (S ∩ R1)) → Bool) × (↥(relCompl R2 (S ∩ R2)) → Bool)) :
    (fun q : ↥(relCompl R2 (S ∩ R2)) =>
        (assignSplitCompl hcover hdisj S).symm p
          ⟨q.1, mem_complFilter.mpr (fun hqS =>
            (mem_relCompl.mp q.2).2
              (Finset.mem_inter.mpr ⟨hqS, (mem_relCompl.mp q.2).1⟩))⟩) = p.2 := by
  funext q
  have hq1 : (q : Fin n) ∉ R1 :=
    fun h => Finset.disjoint_left.mp hdisj h (mem_relCompl.mp q.2).1
  rw [assignSplitCompl_symm_apply, dite_eq_right hq1]

/-! ### Gluing a bit string from the two sides of the cut -/

/-- The bit string glued from an assignment on `S` and one on its complement. -/
def glueBits {n : ℕ} (S : Finset (Fin n)) (a : ↥S → Bool)
    (b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) : BitString n :=
  fun q => if h : q ∈ S then a ⟨q, h⟩ else b ⟨q, mem_complFilter.mpr h⟩

/-- The cut matrix is the state evaluated at the glued bit string. -/
lemma cutMatrix_apply_eq {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    (a : ↥S → Bool) (b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) :
    cutMatrix ψ S a b = ψ (glueBits S a b) :=
  rfl

/-- Restricting the glued bit string to a block `R` gives the join of the two
restrictions, i.e. the assignment used by the local cut matrix `cutMatrixOn R`. -/
lemma restrictBits_glueBits {n : ℕ} {R : Finset (Fin n)} (S : Finset (Fin n))
    (a : ↥S → Bool) (b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) :
    restrictBits R (glueBits S a b) =
      joinAssign R (S ∩ R)
        (fun q : ↥(S ∩ R) => a ⟨q.1, (Finset.mem_inter.mp q.2).1⟩)
        (fun q : ↥(relCompl R (S ∩ R)) => b ⟨q.1, mem_complFilter.mpr (fun hqS =>
          (mem_relCompl.mp q.2).2
            (Finset.mem_inter.mpr ⟨hqS, (mem_relCompl.mp q.2).1⟩))⟩) := by
  funext q
  show (if h : (q : Fin n) ∈ S then a ⟨q.1, h⟩ else b ⟨q.1, mem_complFilter.mpr h⟩) =
    (if h : (q : Fin n) ∈ S ∩ R then
      (fun q' : ↥(S ∩ R) => a ⟨q'.1, (Finset.mem_inter.mp q'.2).1⟩) ⟨q.1, h⟩
    else (fun q' : ↥(relCompl R (S ∩ R)) => b ⟨q'.1, mem_complFilter.mpr (fun hqS =>
        (mem_relCompl.mp q'.2).2
          (Finset.mem_inter.mpr ⟨hqS, (mem_relCompl.mp q'.2).1⟩))⟩)
      ⟨q.1, mem_relCompl.mpr ⟨q.2, h⟩⟩)
  by_cases hq : (q : Fin n) ∈ S
  · rw [dite_eq_left hq, dite_eq_left (Finset.mem_inter.mpr ⟨hq, q.2⟩)]
  · rw [dite_eq_right hq, dite_eq_right (fun h => hq (Finset.mem_inter.mp h).1)]

/-! ### The cut matrix of a two-strip product state is a Kronecker product -/

/-- **T9.7, two-block cut matrix.** For a state that is the product of a factor on
`R1` and a factor on `R2`, the cut matrix at `S` is, after the reindexing induced by
the partition `S = (S ∩ R1) ⊔ (S ∩ R2)`, the Kronecker product of the two local cut
matrices. -/
theorem cutMatrix_twoStrip_reindex {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hdisj : Disjoint R1 R2) (hcover : R1 ∪ R2 = Finset.univ)
    (φ1 : (↥R1 → Bool) → ℂ) (φ2 : (↥R2 → Bool) → ℂ) (S : Finset (Fin n)) :
    (cutMatrix (twoStripState R1 R2 φ1 φ2) S).submatrix
        (assignSplit hcover hdisj S).symm (assignSplitCompl hcover hdisj S).symm =
      kron (cutMatrixOn R1 φ1 (S ∩ R1)) (cutMatrixOn R2 φ2 (S ∩ R2)) := by
  funext p q
  rw [Matrix.submatrix_apply, kron_apply]
  rw [cutMatrix_apply_eq (twoStripState R1 R2 φ1 φ2) S]
  rw [twoStripState, restrictBits_glueBits (R := R1), restrictBits_glueBits (R := R2),
    assignSplit_symm_fst hcover hdisj S p, assignSplit_symm_snd hcover hdisj S p,
    assignSplitCompl_symm_fst hcover hdisj S q, assignSplitCompl_symm_snd hcover hdisj S q]
  rfl

/-- **T9.7, two-block cut rank.** The cut rank of a two-block product state is the
product of the two local cut ranks. -/
theorem cutRank_twoStrip {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hdisj : Disjoint R1 R2) (hcover : R1 ∪ R2 = Finset.univ)
    (φ1 : (↥R1 → Bool) → ℂ) (φ2 : (↥R2 → Bool) → ℂ) (S : Finset (Fin n)) :
    cutRank (twoStripState R1 R2 φ1 φ2) S =
      cutRankOn R1 φ1 (S ∩ R1) * cutRankOn R2 φ2 (S ∩ R2) := by
  have hre : ((cutMatrix (twoStripState R1 R2 φ1 φ2) S).submatrix
      (assignSplit hcover hdisj S).symm (assignSplitCompl hcover hdisj S).symm).rank =
      (cutMatrix (twoStripState R1 R2 φ1 φ2) S).rank :=
    Matrix.rank_submatrix _ _ _
  unfold cutRank cutRankOn
  rw [← hre, cutMatrix_twoStrip_reindex hdisj hcover φ1 φ2 S,
    rank_kron (cutMatrixOn R1 φ1 (S ∩ R1)) (cutMatrixOn R2 φ2 (S ∩ R2))]

/-- **T9.7, two-strip cut rank.** The strip form: for the two strips `stripRows n 0`
and `stripRows n 1` covering the register, the cut rank of a two-strip product state
is the product of the local cut ranks of the strips. -/
theorem cutRank_stripRows_twoStrip {n : ℕ}
    (hdisj : Disjoint (stripRows n 0) (stripRows n 1))
    (hcover : stripRows n 0 ∪ stripRows n 1 = Finset.univ)
    (φ1 : (↥(stripRows n 0) → Bool) → ℂ) (φ2 : (↥(stripRows n 1) → Bool) → ℂ)
    (S : Finset (Fin n)) :
    cutRank (twoStripState (stripRows n 0) (stripRows n 1) φ1 φ2) S =
      cutRankOn (stripRows n 0) φ1 (S ∩ stripRows n 0) *
        cutRankOn (stripRows n 1) φ2 (S ∩ stripRows n 1) :=
  cutRank_twoStrip hdisj hcover φ1 φ2 S

/-- The two strips cover a three-qubit register. -/
lemma stripRows_three_cover :
    stripRows 3 0 ∪ stripRows 3 1 = (Finset.univ : Finset (Fin 3)) := by
  decide

/-- The two strips are disjoint on a three-qubit register. -/
lemma stripRows_three_disjoint : Disjoint (stripRows 3 0) (stripRows 3 1) := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  rw [mem_stripRows] at hq hq'
  omega

/-- The two strips cover a four-qubit register. -/
lemma stripRows_four_cover :
    stripRows 4 0 ∪ stripRows 4 1 = (Finset.univ : Finset (Fin 4)) := by
  decide

/-- The two strips are disjoint on a four-qubit register. -/
lemma stripRows_four_disjoint : Disjoint (stripRows 4 0) (stripRows 4 1) := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  rw [mem_stripRows] at hq hq'
  omega

/-- **T9.7, two-strip cut rank on three qubits**, with the partition hypotheses
discharged. -/
theorem cutRank_stripRows_three
    (φ1 : (↥(stripRows 3 0) → Bool) → ℂ) (φ2 : (↥(stripRows 3 1) → Bool) → ℂ)
    (S : Finset (Fin 3)) :
    cutRank (twoStripState (stripRows 3 0) (stripRows 3 1) φ1 φ2) S =
      cutRankOn (stripRows 3 0) φ1 (S ∩ stripRows 3 0) *
        cutRankOn (stripRows 3 1) φ2 (S ∩ stripRows 3 1) :=
  cutRank_stripRows_twoStrip stripRows_three_disjoint stripRows_three_cover φ1 φ2 S

/-- **T9.7, two-strip cut rank on four qubits**, with the partition hypotheses
discharged. -/
theorem cutRank_stripRows_four
    (φ1 : (↥(stripRows 4 0) → Bool) → ℂ) (φ2 : (↥(stripRows 4 1) → Bool) → ℂ)
    (S : Finset (Fin 4)) :
    cutRank (twoStripState (stripRows 4 0) (stripRows 4 1) φ1 φ2) S =
      cutRankOn (stripRows 4 0) φ1 (S ∩ stripRows 4 0) *
        cutRankOn (stripRows 4 1) φ2 (S ∩ stripRows 4 1) :=
  cutRank_stripRows_twoStrip stripRows_four_disjoint stripRows_four_cover φ1 φ2 S

/-! ### Iterating the rank product over a finite family of blocks

The rest of the file removes the two-block restriction of the preceding section.
Two auxiliary facts make the induction go through: repeated rows and columns do not
change a rank (`rank_submatrix_of_surjective`), and a block can be padded with
coordinates that the local state ignores (`cutRankOn_inflate`). With those, a family
product state splits off one block at a time and the rank product follows by
`Finset.induction` over the family. -/

/-! ### Rank invariance under surjective reindexing -/

/-- Restricting the index sets of a matrix along surjective maps does not change
its rank: repeated rows and columns span the same row and column spaces. -/
theorem rank_submatrix_of_surjective {K : Type*} [Field K] {m n m₀ n₀ : Type*}
    [Fintype n] [Fintype n₀] (A : Matrix m n K) (r : m₀ → m) (c : n₀ → n)
    (hr : Function.Surjective r) (hc : Function.Surjective c) :
    (A.submatrix r c).rank = A.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le (R := K) A r c) ?_
  choose r' hr' using hr
  choose c' hc' using hc
  have hA : A = (A.submatrix r c).submatrix r' c' := by
    ext i j
    simp only [Matrix.submatrix_apply, hr' i, hc' j]
  rw [congrArg Matrix.rank hA]
  exact Matrix.rank_submatrix_le (R := K) _ r' c'

/-- **Restriction maps between assignment spaces are surjective.** -/
theorem restrictBits_surjective {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    Function.Surjective (fun f : (↥B → Bool) => fun q : ↥A => f ⟨q.1, hAB q.2⟩) := by
  intro g
  refine ⟨fun q : ↥B => if h : (q : Fin n) ∈ A then g ⟨q.1, h⟩ else false, ?_⟩
  funext q
  show (if h : ((q : Fin n) ∈ A) then g ⟨q.1, h⟩ else false) = g q
  rw [dite_eq_left q.2]

/-! ### Restricting a joined assignment to a smaller block -/

/-- The restriction of `joinAssign C' T a b` to a sub-block `C ⊆ C'` is the join of
the restricted pieces. -/
lemma joinAssign_restrict_subset {n : ℕ} {C C' T : Finset (Fin n)} (hCC' : C ⊆ C')
    (hsubC : relCompl C (T ∩ C) ⊆ relCompl C' T)
    (a : ↥T → Bool) (b : ↥(relCompl C' T) → Bool) :
    (fun q : ↥C => joinAssign C' T a b ⟨q.1, hCC' q.2⟩) =
      joinAssign C (T ∩ C)
        (fun q : ↥(T ∩ C) => a ⟨q.1, (Finset.mem_inter.mp q.2).1⟩)
        (fun q : ↥(relCompl C (T ∩ C)) => b ⟨q.1, hsubC q.2⟩) := by
  funext q
  by_cases hq : (q : Fin n) ∈ T
  · have hq' : (q : Fin n) ∈ T ∩ C := Finset.mem_inter.mpr ⟨hq, q.2⟩
    show (if h : (q : Fin n) ∈ T then a ⟨q.1, h⟩
        else b ⟨q.1, mem_relCompl.mpr ⟨hCC' q.2, h⟩⟩) =
      (if h : (q : Fin n) ∈ T ∩ C then a ⟨q.1, (Finset.mem_inter.mp h).1⟩
        else b ⟨q.1, hsubC (mem_relCompl.mpr ⟨q.2, h⟩)⟩)
    rw [dite_eq_left hq, dite_eq_left hq']
  · have hq' : (q : Fin n) ∉ T ∩ C := fun h => hq (Finset.mem_inter.mp h).1
    show (if h : (q : Fin n) ∈ T then a ⟨q.1, h⟩
        else b ⟨q.1, mem_relCompl.mpr ⟨hCC' q.2, h⟩⟩) =
      (if h : (q : Fin n) ∈ T ∩ C then a ⟨q.1, (Finset.mem_inter.mp h).1⟩
        else b ⟨q.1, hsubC (mem_relCompl.mpr ⟨q.2, h⟩)⟩)
    rw [dite_eq_right hq, dite_eq_right hq']

/-! ### Junk coordinates do not change the cut rank

`cutMatrixOn C σ T` only sees the coordinates of `C`. Enlarging the block to `C' ⊇ C`
and the state to one that ignores the added coordinates leaves the cut rank
unchanged; this is the bookkeeping that lets a family product state be iterated
without carrying a covering hypothesis. -/

/-- **Enlarging a block by junk coordinates does not change the cut rank.** -/
theorem cutRankOn_inflate {n : ℕ} {C C' : Finset (Fin n)} (hCC' : C ⊆ C')
    (φ : (↥C → Bool) → ℂ) (φ' : (↥C' → Bool) → ℂ)
    (hφ' : ∀ y : ↥C' → Bool, φ' y = φ (fun q : ↥C => y ⟨q.1, hCC' q.2⟩))
    (T : Finset (Fin n)) :
    cutRankOn C' φ' T = cutRankOn C φ (T ∩ C) := by
  classical
  have hsubR : T ∩ C ⊆ T := fun q hq => (Finset.mem_inter.mp hq).1
  have hsubC : relCompl C (T ∩ C) ⊆ relCompl C' T := fun q hq =>
    mem_relCompl.mpr ⟨hCC' (mem_relCompl.mp hq).1,
      fun hqT => (mem_relCompl.mp hq).2
        (Finset.mem_inter.mpr ⟨hqT, (mem_relCompl.mp hq).1⟩)⟩
  -- the two reindexing maps: forget the junk coordinates of `T` resp. of `C' \ T`
  set ρr : (↥T → Bool) → (↥(T ∩ C) → Bool) :=
    fun a q => a ⟨q.1, hsubR q.2⟩ with hρr
  set ρc : (↥(relCompl C' T) → Bool) → (↥(relCompl C (T ∩ C)) → Bool) :=
    fun b q => b ⟨q.1, hsubC q.2⟩ with hρc
  have hmat : cutMatrixOn C' φ' T = (cutMatrixOn C φ (T ∩ C)).submatrix ρr ρc := by
    funext a b
    show φ' (joinAssign C' T a b) = φ (joinAssign C (T ∩ C) (ρr a) (ρc b))
    rw [hφ', joinAssign_restrict_subset hCC' hsubC a b]
  have hsurjR : Function.Surjective ρr := restrictBits_surjective hsubR
  have hsurjC : Function.Surjective ρc := restrictBits_surjective hsubC
  unfold cutRankOn
  rw [hmat, rank_submatrix_of_surjective _ ρr ρc hsurjR hsurjC]

/-! ### Two blocks that do not cover the register -/

/-- **T9.7, two-block cut rank without a covering hypothesis.** Two disjoint blocks
suffice: the coordinates outside both blocks only repeat rows and columns of the cut
matrix, and `cutRankOn_inflate` turns the enlarged block back into `R1`. -/
theorem cutRank_twoStrip_general {n : ℕ} {R1 R2 : Finset (Fin n)}
    (hdisj : Disjoint R1 R2)
    (φ1 : (↥R1 → Bool) → ℂ) (φ2 : (↥R2 → Bool) → ℂ) (S : Finset (Fin n)) :
    cutRank (twoStripState R1 R2 φ1 φ2) S =
      cutRankOn R1 φ1 (S ∩ R1) * cutRankOn R2 φ2 (S ∩ R2) := by
  classical
  set Z : Finset (Fin n) := Finset.univ \ (R1 ∪ R2) with hZ
  set hsub : R1 ⊆ R1 ∪ Z := fun q hq => Finset.mem_union_left Z hq
  have hdisjZ : Disjoint (R1 ∪ Z) R2 := by
    rw [Finset.disjoint_left]
    intro q hq hq2
    rcases Finset.mem_union.mp hq with hq1 | hqZ
    · exact Finset.disjoint_left.mp hdisj hq1 hq2
    · rw [hZ, Finset.mem_sdiff] at hqZ
      exact hqZ.2 (Finset.mem_union_right R1 hq2)
  have hcoverZ : (R1 ∪ Z) ∪ R2 = Finset.univ := by
    ext q
    constructor
    · intro _; exact Finset.mem_univ q
    · intro _
      by_cases h : q ∈ R1 ∪ R2
      · rcases Finset.mem_union.mp h with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left Z h1)
        · exact Finset.mem_union_right _ h2
      · exact Finset.mem_union_left _ (Finset.mem_union_right R1
          (by rw [hZ]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, h⟩))
  have hstate : twoStripState (R1 ∪ Z) R2
      (fun a : (↥(R1 ∪ Z) → Bool) => φ1 (fun q : ↥R1 => a ⟨q.1, hsub q.2⟩)) φ2 =
      twoStripState R1 R2 φ1 φ2 := by
    funext x
    rfl
  rw [← hstate, cutRank_twoStrip hdisjZ hcoverZ _ φ2 S]
  congr 1
  rw [cutRankOn_inflate hsub φ1 _ (fun y => rfl) (S ∩ (R1 ∪ Z))]
  congr 1
  rw [Finset.inter_assoc, Finset.union_inter_cancel_left]

/-- **T9.7, two strips of the register, for every `n`.** The strips `stripRows n 0`
and `stripRows n 1` are always disjoint, so `cutRank_twoStrip_general` gives the
two-strip rank product without the covering hypothesis used by
`cutRank_stripRows_twoStrip` (which only holds when the register has exactly two
strips, i.e. `n ≤ 4`). -/
theorem cutRank_stripRows_twoStrip_general {n : ℕ}
    (φ1 : (↥(stripRows n 0) → Bool) → ℂ) (φ2 : (↥(stripRows n 1) → Bool) → ℂ)
    (S : Finset (Fin n)) :
    cutRank (twoStripState (stripRows n 0) (stripRows n 1) φ1 φ2) S =
      cutRankOn (stripRows n 0) φ1 (S ∩ stripRows n 0) *
        cutRankOn (stripRows n 1) φ2 (S ∩ stripRows n 1) :=
  cutRank_twoStrip_general (stripRows_disjoint (by norm_num)) φ1 φ2 S



/-! ### The rank product over a finite block family -/

/-- A constant amplitude `1` is the product state with both factors `1`, so its cut
rank is one. -/
lemma cutRank_const_one {n : ℕ} (S : Finset (Fin n)) :
    cutRank (fun _ : BitString n => (1 : ℂ)) S = 1 := by
  have h : (fun _ : BitString n => (1 : ℂ)) = productState S (fun _ => 1) (fun _ => 1) := by
    funext x
    simp [productState]
  rw [h]
  refine cutRank_productState S _ _ (fun h0 => ?_) (fun h0 => ?_)
  · simpa using congrFun h0 (fun _ => false)
  · simpa using congrFun h0 (fun _ => false)

/-- Restricting a bit string that was extended from a block back to a sub-block. -/
lemma restrictBits_fillCover_restrictBits {n : ℕ} {B C : Finset (Fin n)} (hBC : B ⊆ C)
    (x : BitString n) :
    restrictBits B (fillCover C (restrictBits C x)) = restrictBits B x := by
  funext q
  have hqC : (q : Fin n) ∈ C := hBC q.2
  show (if h : (q : Fin n) ∈ C then (restrictBits C x) ⟨q.1, h⟩ else false) = x q.1
  rw [dite_eq_left hqC]
  rfl

/-- Restricting an assignment on the full register, extended from a block, back to a
sub-block gives the restriction of the assignment. -/
lemma restrictBits_fillCover_univ_assign {n : ℕ} {B C : Finset (Fin n)} (hBC : B ⊆ C)
    (y : ↥(Finset.univ : Finset (Fin n)) → Bool) :
    restrictBits B (fillCover C (fun q : ↥C => y ⟨q.1, Finset.mem_univ q.1⟩)) =
      fun q : ↥B => y ⟨q.1, Finset.mem_univ q.1⟩ := by
  funext q
  have hqC : (q : Fin n) ∈ C := hBC q.2
  show (if h : (q : Fin n) ∈ C then y ⟨q.1, Finset.mem_univ q.1⟩ else false) =
    y ⟨q.1, Finset.mem_univ q.1⟩
  rw [dite_eq_left hqC]

/-- **T9.7: the cut rank of a finite family product state is the product of the
local cut ranks.** Only pairwise disjointness of the family is needed; a covering
hypothesis is not used (coordinates outside the union of the family only repeat rows
and columns of the cut matrix). -/
theorem cutRank_familyProductState_general {n : ℕ} :
    ∀ P : Finset (Finset (Fin n)),
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) →
      ∀ (φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ) (S : Finset (Fin n)),
        cutRank (familyProductState P φ) S = ∏ A ∈ P, cutRankOn A (φ A) (S ∩ A) := by
  intro P
  induction P using Finset.induction with
  | empty =>
      intro _ φ S
      have h : familyProductState (∅ : Finset (Finset (Fin n))) φ
          = fun _ : BitString n => (1 : ℂ) := by
        funext x
        rw [familyProductState_apply, Finset.prod_empty]
      rw [h, cutRank_const_one, Finset.prod_empty]
  | insert A Q hAQ ih =>
      intro hdisj φ S
      have hdisjQ : ∀ B ∈ Q, ∀ B' ∈ Q, B ≠ B' → Disjoint B B' :=
        fun B hB B' hB' hne =>
          hdisj B (Finset.mem_insert_of_mem hB) B' (Finset.mem_insert_of_mem hB') hne
      have hdisjAC : Disjoint A (Q.biUnion id) := by
        rw [Finset.disjoint_left]
        intro q hqA hqQ
        obtain ⟨B, hB, hqB⟩ := Finset.mem_biUnion.mp hqQ
        exact Finset.disjoint_left.mp
          (hdisj A (Finset.mem_insert_self A Q) B (Finset.mem_insert_of_mem hB)
            (fun h => hAQ (h ▸ hB))) hqA hqB
      -- the local factor of the remaining family, as a state on `Q.biUnion id`
      set ψC : (↥(Q.biUnion id) → Bool) → ℂ :=
        fun b => ∏ B ∈ Q, φ B (restrictBits B (fillCover (Q.biUnion id) b)) with hψC
      have hstate : familyProductState (insert A Q) φ
          = twoStripState A (Q.biUnion id) (φ A) ψC := by
        funext x
        rw [familyProductState_apply, Finset.prod_insert hAQ]
        show φ A (restrictBits A x) * ∏ B ∈ Q, φ B (restrictBits B x)
          = φ A (restrictBits A x) * ψC (restrictBits (Q.biUnion id) x)
        rw [hψC]
        congr 1
        refine Finset.prod_congr rfl (fun B hB => ?_)
        have hBC : B ⊆ Q.biUnion id := fun q hq => Finset.mem_biUnion.mpr ⟨B, hB, hq⟩
        exact congrArg (φ B) (restrictBits_fillCover_restrictBits hBC x).symm
      -- the recursive factor, transported to the full register
      have hstep : cutRankOn (Q.biUnion id) ψC (S ∩ Q.biUnion id)
          = ∏ B ∈ Q, cutRankOn B (φ B) (S ∩ B) := by
        have hinfl := cutRankOn_inflate (C := Q.biUnion id) (C' := Finset.univ)
          (Finset.subset_univ _) ψC
          (fun y : ↥(Finset.univ : Finset (Fin n)) → Bool =>
            familyProductState Q φ (fun q : Fin n => y ⟨q, Finset.mem_univ q⟩))
          (fun y => by
            rw [familyProductState_apply, hψC]
            refine Finset.prod_congr rfl (fun B hB => ?_)
            have hBC : B ⊆ Q.biUnion id := fun q hq => Finset.mem_biUnion.mpr ⟨B, hB, hq⟩
            exact congrArg (φ B) (restrictBits_fillCover_univ_assign hBC y).symm) S
        rw [← hinfl]
        have huniv : cutRankOn (Finset.univ : Finset (Fin n))
            (fun y : ↥(Finset.univ : Finset (Fin n)) → Bool =>
              familyProductState Q φ (fun q : Fin n => y ⟨q, Finset.mem_univ q⟩)) S
            = cutRank (familyProductState Q φ) S := by
          unfold cutRankOn cutRank
          exact congrArg Matrix.rank
            (cutMatrixOn_univ_eq_cutMatrix (familyProductState Q φ) S)
        rw [huniv, ih hdisjQ φ S]
      rw [hstate, cutRank_twoStrip_general hdisjAC (φ A) ψC S, hstep,
        Finset.prod_insert hAQ]

/-- **T9.7: multi-strip rank product** (the statement with a covering hypothesis). -/
theorem cutRank_familyProductState {n : ℕ} {P : Finset (Finset (Fin n))}
    {φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (_hcover : P.biUnion id = Finset.univ) (S : Finset (Fin n)) :
    cutRank (familyProductState P φ) S = ∏ A ∈ P, cutRankOn A (φ A) (S ∩ A) :=
  cutRank_familyProductState_general P hdisj φ S

/-- **T9.7: strip product form.** For the strip family of the register, the cut rank
of a strip product state is the product of the cut ranks of its strip factors. -/
theorem cutRank_stripProduct {n : ℕ}
    (σ : (A : ↥(stripFamily n)) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (S : Finset (Fin n)) :
    cutRank (blockProduct (stripFamily n) σ) S =
      ∏ A : ↥(stripFamily n),
        cutRankOn (A : Finset (Fin n)) (σ A) (S ∩ (A : Finset (Fin n))) := by
  rw [← familyProductState_dite_eq_blockProduct]
  rw [cutRank_familyProductState_general (stripFamily n) stripFamily_pairwiseDisjoint _ S]
  rw [← Finset.prod_attach (stripFamily n)]
  refine Finset.prod_congr rfl (fun A _ => ?_)
  refine congrArg (fun ψ : (↥(A : Finset (Fin n)) → Bool) → ℂ =>
    cutRankOn (A : Finset (Fin n)) ψ (S ∩ (A : Finset (Fin n)))) ?_
  funext a
  rw [dite_eq_left A.2]

/-- **T9.7 at the level of circuits.** A circuit whose gates each stay inside one
strip prepares a state whose cut rank at `S` is a product of one local cut rank per
strip, for a suitable family of local factors. The local factors are existential:
their relation to the circuit parameters is not formalized here. -/
theorem exists_cutRank_stripProduct_of_circuit {n : ℕ} (C : List (List (Gate n)))
    (hC : ∀ L ∈ C, ∀ g ∈ L, ∃ j : ℕ, WithinStrip j g) (S : Finset (Fin n)) :
    ∃ Φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ,
      cutRank (applyCircuit C (allZeroState n)) S =
        ∏ A ∈ stripFamily n, cutRankOn A (Φ A) (S ∩ A) := by
  obtain ⟨Φ, hΦ⟩ := exists_stripProductState_of_circuit C hC
  exact ⟨Φ, by rw [hΦ,
    cutRank_familyProductState_general (stripFamily n) stripFamily_pairwiseDisjoint Φ S]⟩

/-! ### Arbitrary-angle controlled phase

`Gate.CPhase i j θ` has the same support `{i, j}` as `CZ` (`StripFactor.gateSupport`,
`StripFactor.gateWithin_CPhase`), so every induction of `StripFactor.lean` applies to
it unchanged. The two statements below record the consequences explicitly: a
`CPhase` at **any** angle inside one strip updates only that strip's local factor, and
therefore preserves both the strip product form and the rank product. -/

/-- **T9.7: an arbitrary-angle `CPhase` inside one strip preserves the rank product.**
Applying `CPhase i i' θ` with both qubits in the strip `stripRows n j` to a strip
product state keeps the state a strip product state, and the cut rank at `S` is still
the product of the local cut ranks (of the updated local factors). -/
theorem exists_cutRank_stripProduct_applyCPhase {n : ℕ} {j : ℕ} {i i' : Fin n} {θ : ℝ}
    (hi : i ∈ stripRows n j) (hi' : i' ∈ stripRows n j)
    (σ : (A : ↥(stripFamily n)) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (S : Finset (Fin n)) :
    ∃ σ' : (A : ↥(stripFamily n)) → (↥(A : Finset (Fin n)) → Bool) → ℂ,
      cutRank (applyCPhase i i' θ (blockProduct (stripFamily n) σ)) S =
        ∏ A : ↥(stripFamily n),
          cutRankOn (A : Finset (Fin n)) (σ' A) (S ∩ (A : Finset (Fin n))) := by
  classical
  have hmem : stripRows n j ∈ stripFamily n :=
    mem_stripFamily.mpr ⟨j, mem_stripIndexSet.mpr ⟨i, mem_stripRows.mp hi⟩, rfl⟩
  set σ' : (A : ↥(stripFamily n)) → (↥(A : Finset (Fin n)) → Bool) → ℂ :=
    Function.update σ ⟨stripRows n j, hmem⟩
      (applyCPhaseOn (stripRows n j) i i' hi hi' θ (σ ⟨stripRows n j, hmem⟩)) with hσ'def
  refine ⟨σ', ?_⟩
  have hstep : applyCPhase i i' θ (blockProduct (stripFamily n) σ) =
      blockProduct (stripFamily n) σ' := by
    rw [hσ'def]
    exact applyCPhase_blockProduct (P := stripFamily n) stripFamily_pairwiseDisjoint σ
      (A₀ := ⟨stripRows n j, hmem⟩) hi hi' θ
  rw [hstep, cutRank_stripProduct σ' S]

/-- **T9.7 at the circuit level with an arbitrary-angle controlled phase.** The
two-gate circuit `H` on `i` followed by `CPhase i i' θ`, with both qubits in the strip
`stripRows n j`, prepares a state whose cut rank at any `S` is a product of one local
cut rank per strip. The angle `θ` is arbitrary; the strip hypotheses are the only
constraints. -/
theorem exists_cutRank_stripProduct_of_cphaseCircuit {n : ℕ} {j : ℕ} {i i' : Fin n}
    {θ : ℝ} (hi : i ∈ stripRows n j) (hi' : i' ∈ stripRows n j) (S : Finset (Fin n)) :
    ∃ Φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ,
      cutRank (applyCircuit [[Gate.H i, Gate.CPhase i i' θ]] (allZeroState n)) S =
        ∏ A ∈ stripFamily n, cutRankOn A (Φ A) (S ∩ A) := by
  refine exists_cutRank_stripProduct_of_circuit [[Gate.H i, Gate.CPhase i i' θ]] ?_ S
  intro L hL g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  subst hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact ⟨j, gateWithin_H.mpr hi⟩
  · exact ⟨j, gateWithin_CPhase.mpr ⟨hi, hi'⟩⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
