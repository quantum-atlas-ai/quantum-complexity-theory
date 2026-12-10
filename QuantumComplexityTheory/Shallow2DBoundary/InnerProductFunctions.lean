import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

set_option autoImplicit false

/-!

# shallow-2d formalization: the function inner product and `(ker M)ᗮ = range M`

Finite complex matrices act on the function space `ι → ℂ`, but that space carries no
Mathlib inner-product instance. This module introduces the standard complex inner
product directly as a finite sum,

`fInner z w = ∑ i, star (z i) * w i`,

proves its elementary properties, defines the orthogonal complement of a complex
submodule of `ι → ℂ`, and then uses it to identify the kernel and the range of a
Hermitian matrix acting by matrix-vector multiplication:

* `fInner_conj_symm`, `fInner_add_right`, `fInner_smul_right`: conjugate symmetry and
  linearity in the second argument;
* `fInner_self_nonneg`, `fInner_self_eq_zero`: positive definiteness;
* `orthogonalSubmodule W = { z | ∀ w ∈ W, fInner w z = 0 }`;
* `fInner_mulVec`: for Hermitian `M`, `fInner (M *ᵥ z) w = fInner z (M *ᵥ w)`;
* `range_eq_orthogonal_ker`: `orthogonalSubmodule (ker (mulVecLin M)) = range (mulVecLin M)`.

The main theorem is proved by transporting `fInner` to the Mathlib inner product on
`EuclideanSpace ℂ ι` along `WithLp.toLp 2`, where `LinearMap.orthogonal_ker` and
`Matrix.toEuclideanLin_conjTranspose_eq_adjoint` identify the orthogonal complement
of the kernel with the range of the adjoint, and Hermitianness makes the adjoint
equal to the matrix itself.

This module is confined to the inner product and the kernel/range orthogonal
complement. It contains no rank or dimension inequality, no statement about
`P9.143`, no partial traces, no density operators and no bond cuts.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators Matrix
open WithLp (toLp ofLp)

section Euclidean

variable {ι : Type*}

/-- **The linear equivalence `(ι → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ ι`** sending `z` to
`toLp 2 z`. It transports `fInner` to the Mathlib inner product. -/
noncomputable def toEuclidean : (ι → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ ι :=
  (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm

/-- **The inverse linear equivalence `EuclideanSpace ℂ ι ≃ₗ[ℂ] (ι → ℂ)`**, as a linear
map. It is used to move submodules between the two carriers. -/
noncomputable def ofEuclidean : EuclideanSpace ℂ ι →ₗ[ℂ] (ι → ℂ) :=
  (toEuclidean.symm).toLinearMap

@[simp]
lemma toEuclidean_apply (z : ι → ℂ) : toEuclidean z = toLp 2 z := rfl

@[simp]
lemma ofEuclidean_apply (x : EuclideanSpace ℂ ι) : ofEuclidean x = ofLp x := rfl

lemma ofEuclidean_toEuclidean (z : ι → ℂ) : ofEuclidean (toEuclidean z) = z := by
  simp [ofEuclidean, toEuclidean]

lemma toEuclidean_ofEuclidean (x : EuclideanSpace ℂ ι) : toEuclidean (ofEuclidean x) = x := by
  simp [ofEuclidean, toEuclidean]

end Euclidean

section InnerProduct

variable {ι : Type*} [Fintype ι]

/-- **The standard complex inner product on `ι → ℂ`.** It is conjugate-linear in the
first argument and linear in the second, and it is the finite sum
`∑ i, star (z i) * w i`. -/
def fInner (z w : ι → ℂ) : ℂ := ∑ i, star (z i) * w i

/-- **`fInner` is the dot product against the conjugate.** -/
lemma fInner_eq_dotProduct (z w : ι → ℂ) : fInner z w = star z ⬝ᵥ w := rfl

/-- **`fInner` is the Mathlib inner product on `EuclideanSpace ℂ ι`**, pulled back along
`toEuclidean`. -/
lemma fInner_eq_inner (z w : ι → ℂ) :
    fInner z w = inner ℂ (toEuclidean z) (toEuclidean w) := by
  simp only [fInner, toEuclidean_apply, EuclideanSpace.inner_toLp_toLp, dotProduct,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Conjugate symmetry.** `fInner z w` is the conjugate of `fInner w z`. -/
lemma fInner_conj_symm (z w : ι → ℂ) : fInner z w = star (fInner w z) := by
  rw [fInner, fInner, star_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [star_mul, star_star, mul_comm]

/-- **Additivity in the second argument.** -/
lemma fInner_add_right (z w₁ w₂ : ι → ℂ) :
    fInner z (w₁ + w₂) = fInner z w₁ + fInner z w₂ := by
  simp only [fInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- **Homogeneity in the second argument.** The inner product is complex linear in its
second argument, so the scalar multiplies on the left. -/
lemma fInner_smul_right (c : ℂ) (z w : ι → ℂ) : fInner z (c • w) = c * fInner z w := by
  rw [fInner, fInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **The zero vector is orthogonal on the right.** -/
@[simp]
lemma fInner_zero_right (z : ι → ℂ) : fInner z 0 = 0 := by
  simp [fInner]

/-- **Positive semidefiniteness.** The real part of `fInner z z` is nonnegative. -/
lemma fInner_self_nonneg (z : ι → ℂ) : 0 ≤ (fInner z z).re := by
  rw [fInner_eq_inner]
  simpa using inner_self_nonneg (𝕜 := ℂ) (x := toEuclidean z)

/-- **Definiteness.** `fInner z z = 0` holds exactly for the zero vector. -/
lemma fInner_self_eq_zero (z : ι → ℂ) : fInner z z = 0 ↔ z = 0 := by
  rw [fInner_eq_inner, inner_self_eq_zero]
  exact map_eq_zero_iff toEuclidean toEuclidean.injective

/-- **The orthogonal complement of a complex submodule of `ι → ℂ`** with respect to
`fInner`: the vectors `z` with `fInner w z = 0` for every `w ∈ W`. -/
def orthogonalSubmodule (W : Submodule ℂ (ι → ℂ)) : Submodule ℂ (ι → ℂ) where
  carrier := { z | ∀ w ∈ W, fInner w z = 0 }
  zero_mem' := by
    intro w _
    simp
  add_mem' := by
    intro x y hx hy w hw
    rw [fInner_add_right, hx w hw, hy w hw, add_zero]
  smul_mem' := by
    intro c x hx w hw
    rw [fInner_smul_right, hx w hw, mul_zero]

@[simp]
lemma mem_orthogonalSubmodule {W : Submodule ℂ (ι → ℂ)} {z : ι → ℂ} :
    z ∈ orthogonalSubmodule W ↔ ∀ w ∈ W, fInner w z = 0 :=
  Iff.rfl

/-- **The adjoint identity for a Hermitian matrix.** For Hermitian `M`, matrix-vector
multiplication is self-adjoint for `fInner`:
`fInner (M *ᵥ z) w = fInner z (M *ᵥ w)`. -/
lemma fInner_mulVec (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (z w : ι → ℂ) :
    fInner (M *ᵥ z) w = fInner z (M *ᵥ w) := by
  rw [fInner_eq_dotProduct, fInner_eq_dotProduct, Matrix.star_mulVec, hM.eq,
    ← Matrix.dotProduct_mulVec]

/-- **Orthogonal complements and images under `toEuclidean`.** For a complex submodule
`W` of `EuclideanSpace ℂ ι`, a vector `z` lies in the `fInner`-orthogonal complement
of the image of `W` exactly when `toEuclidean z` lies in the Mathlib orthogonal
complement `Wᗮ`. -/
lemma mem_orthogonalSubmodule_map (W : Submodule ℂ (EuclideanSpace ℂ ι)) (z : ι → ℂ) :
    z ∈ orthogonalSubmodule (W.map ofEuclidean) ↔ toEuclidean z ∈ Wᗮ := by
  rw [mem_orthogonalSubmodule, Submodule.mem_orthogonal]
  constructor
  · intro h u hu
    have h1 := h (ofEuclidean u) (Submodule.mem_map_of_mem hu)
    rwa [fInner_eq_inner, toEuclidean_ofEuclidean] at h1
  · intro h w hw
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hw
    rw [fInner_eq_inner, toEuclidean_ofEuclidean]
    exact h u hu

end InnerProduct

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`mulVecLin` is `toEuclideanLin` conjugated by `toEuclidean`.** -/
lemma toEuclidean_mulVecLin (M : Matrix ι ι ℂ) (z : ι → ℂ) :
    toEuclidean (Matrix.mulVecLin M z) = M.toEuclideanLin (toEuclidean z) := by
  rw [toEuclidean_apply, toEuclidean_apply, Matrix.toLpLin_toLp]
  simp [Matrix.toLin'_apply']

/-- **`mulVecLin` is `toEuclideanLin` conjugated by `toEuclidean`** (inverse direction). -/
lemma ofEuclidean_mulVecLin (M : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    Matrix.mulVecLin M (ofEuclidean x) = ofEuclidean (M.toEuclideanLin x) := by
  apply toEuclidean.injective
  rw [toEuclidean_mulVecLin, toEuclidean_ofEuclidean, toEuclidean_ofEuclidean]

/-- **The kernel of `mulVecLin M` is the image of the kernel of `toEuclideanLin M`.** -/
lemma ker_mulVecLin_eq_map (M : Matrix ι ι ℂ) :
    LinearMap.ker (Matrix.mulVecLin M) = (LinearMap.ker M.toEuclideanLin).map ofEuclidean := by
  ext z
  rw [LinearMap.mem_ker, Submodule.mem_map]
  constructor
  · intro hz
    refine ⟨toEuclidean z, ?_, ofEuclidean_toEuclidean z⟩
    rw [LinearMap.mem_ker, ← toEuclidean_mulVecLin, hz, map_zero]
  · rintro ⟨x, hx, rfl⟩
    rw [LinearMap.mem_ker] at hx
    rw [ofEuclidean_mulVecLin, hx, map_zero]

/-- **The range of `mulVecLin M` is the image of the range of `toEuclideanLin M`.** -/
lemma range_mulVecLin_eq_map (M : Matrix ι ι ℂ) :
    LinearMap.range (Matrix.mulVecLin M) = (LinearMap.range M.toEuclideanLin).map ofEuclidean := by
  ext z
  rw [LinearMap.mem_range, Submodule.mem_map]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨M.toEuclideanLin (toEuclidean v), ⟨toEuclidean v, rfl⟩, ?_⟩
    have h := ofEuclidean_mulVecLin M (toEuclidean v)
    rw [ofEuclidean_toEuclidean] at h
    exact h.symm
  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
    exact ⟨ofEuclidean y, ofEuclidean_mulVecLin M y⟩

end Main

/-- **The orthogonal complement of the kernel of a Hermitian matrix is its range.**
For a Hermitian matrix `M` acting on `ι → ℂ` by matrix-vector multiplication,
`orthogonalSubmodule (ker (mulVecLin M)) = range (mulVecLin M)`.

Both inclusions are implied: the range is contained in the orthogonal complement of
the kernel by `fInner_mulVec`, and the reverse inclusion follows from
`LinearMap.orthogonal_ker` applied to `M.toEuclideanLin`, whose adjoint is itself. -/
theorem range_eq_orthogonal_ker {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (hM : M.IsHermitian) :
    orthogonalSubmodule (LinearMap.ker (Matrix.mulVecLin M)) =
      LinearMap.range (Matrix.mulVecLin M) := by
  classical
  have hadj : M.toEuclideanLin.adjoint = M.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]
  ext z
  rw [ker_mulVecLin_eq_map, range_mulVecLin_eq_map, mem_orthogonalSubmodule_map,
    LinearMap.orthogonal_ker, hadj]
  constructor
  · intro hz
    exact ⟨toEuclidean z, hz, ofEuclidean_toEuclidean z⟩
  · rintro ⟨x, hx, rfl⟩
    rwa [toEuclidean_ofEuclidean]

end QuantumComplexityTheory.Shallow2DBoundary
