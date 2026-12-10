import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.InnerProductFunctions

set_option autoImplicit false

/-!

# shallow-2d formalization: the range–kernel decomposition of a Hermitian matrix

For a Hermitian complex matrix `M` acting on `ι → ℂ` by matrix–vector
multiplication, this module proves that the range and the kernel of
`mulVecLin M` are complementary subspaces:

`range (mulVecLin M) ⊓ ker (mulVecLin M) = ⊥`,
`range (mulVecLin M) ⊔ ker (mulVecLin M) = ⊤`.

The first statement is the definiteness of the function inner product
`fInner` of `InnerProductFunctions.lean`. If `v = M *ᵥ x` is also killed by
`M`, then the adjoint identity `fInner_mulVec` gives

`fInner v v = fInner (M *ᵥ x) v = fInner x (M *ᵥ v) = 0`,

so `v = 0` by `fInner_self_eq_zero`. The second statement is a dimension count:
rank–nullity gives `finrank (range) + finrank (ker) = card ι`, the trivial
intersection makes `finrank (range ⊓ ker) = 0`, and
`Submodule.finrank_sup_add_finrank_inf_eq` then shows that the sum has the
dimension of the whole space, so `Submodule.eq_top_of_finrank_eq` identifies it
with `⊤`.

From the two statements we derive the decomposition of an arbitrary vector as
`x = y + k` with `y` in the range, `k` in the kernel and `fInner y k = 0`, and
we package the pair as `IsCompl (range …) (ker …)`.

The main statements are proved for an arbitrary finite index type and then
restated for `Fin n`, which is the form used by the surrounding files. The
module is confined to this range–kernel decomposition. It contains no
characterization of the `fInner`-orthogonal complement `Kᗮ` of a kernel span
`K`, no rank inequality, no statement about `P9.143`, no partial trace, no
density operator and no bond cut.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped Matrix

/-- **`fInner` is self-adjoint for `mulVecLin` of a Hermitian matrix.** This is
`fInner_mulVec` rewritten through `Matrix.mulVecLin_apply`, so that later proofs
can work directly with the linear map instead of with `*ᵥ`. -/
lemma fInner_mulVecLin {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (z w : ι → ℂ) :
    fInner (Matrix.mulVecLin M z) w = fInner z (Matrix.mulVecLin M w) := by
  simpa only [Matrix.mulVecLin_apply] using fInner_mulVec M hM z w

/-! ## The intersection is trivial -/

/-- **The range and the kernel of a Hermitian matrix meet only in zero.**

Every `v` in the intersection is `M *ᵥ x` for some `x` and satisfies
`M *ᵥ v = 0`. The adjoint identity turns `fInner v v` into `fInner x (M *ᵥ v)`,
which vanishes, so `v = 0` by definiteness of `fInner`. -/
theorem range_inf_ker_eq_bot_general {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    LinearMap.range (Matrix.mulVecLin M) ⊓
      LinearMap.ker (Matrix.mulVecLin M) = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro v hv
  rw [Submodule.mem_inf] at hv
  obtain ⟨hv_range, hv_ker⟩ := hv
  obtain ⟨x, rfl⟩ := hv_range
  have hv0 : Matrix.mulVecLin M (Matrix.mulVecLin M x) = 0 :=
    LinearMap.mem_ker.mp hv_ker
  have hzero : fInner (Matrix.mulVecLin M x) (Matrix.mulVecLin M x) = 0 := by
    rw [fInner_mulVecLin M hM x (Matrix.mulVecLin M x), hv0, fInner_zero_right]
  simpa using (fInner_self_eq_zero (Matrix.mulVecLin M x)).mp hzero

/-- **The range and the kernel of a Hermitian matrix meet only in zero**, for
matrices indexed by `Fin n`. -/
theorem range_inf_ker_eq_bot {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) :
    LinearMap.range (Matrix.mulVecLin M) ⊓
      LinearMap.ker (Matrix.mulVecLin M) = ⊥ :=
  range_inf_ker_eq_bot_general hM

/-- **The range and the kernel are disjoint submodules**, the order-theoretic
form of trivial intersection. -/
theorem disjoint_range_ker_general {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    Disjoint (LinearMap.range (Matrix.mulVecLin M))
      (LinearMap.ker (Matrix.mulVecLin M)) :=
  disjoint_iff.mpr (range_inf_ker_eq_bot_general hM)

/-! ## The sum is the whole space -/

/-- **The range and the kernel of a Hermitian matrix span the whole space.**

Rank–nullity gives `finrank (range) + finrank (ker) = finrank (ι → ℂ)`; the
trivial intersection and `Submodule.finrank_sup_add_finrank_inf_eq` turn this
into the statement that the sum has the full dimension, and
`Submodule.eq_top_of_finrank_eq` concludes. -/
theorem range_sup_ker_eq_top_general {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    LinearMap.range (Matrix.mulVecLin M) ⊔
      LinearMap.ker (Matrix.mulVecLin M) = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq ?_
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (Matrix.mulVecLin M)) (LinearMap.ker (Matrix.mulVecLin M))
  rw [range_inf_ker_eq_bot_general hM, finrank_bot, add_zero] at hsup
  rw [hsup, LinearMap.finrank_range_add_finrank_ker]

/-- **The range and the kernel of a Hermitian matrix span the whole space**, for
matrices indexed by `Fin n`. -/
theorem range_sup_ker_eq_top {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) :
    LinearMap.range (Matrix.mulVecLin M) ⊔
      LinearMap.ker (Matrix.mulVecLin M) = ⊤ :=
  range_sup_ker_eq_top_general hM

/-- **The range and the kernel are complementary submodules**, the order-theoretic
form of the direct-sum decomposition `range ⊕ ker = ⊤`. -/
theorem isCompl_range_ker_general {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    IsCompl (LinearMap.range (Matrix.mulVecLin M))
      (LinearMap.ker (Matrix.mulVecLin M)) :=
  ⟨disjoint_range_ker_general hM,
    codisjoint_iff.mpr (range_sup_ker_eq_top_general hM)⟩

/-! ## Decomposing a vector -/

/-- **Every vector splits into a range part and a kernel part that are
`fInner`-orthogonal.**

Since `range ⊔ ker = ⊤`, `Submodule.mem_sup` writes `x = y + k` with `y` in the
range and `k` in the kernel. Writing `y = M *ᵥ z`, the adjoint identity gives
`fInner y k = fInner z (M *ᵥ k) = 0`. -/
theorem exists_range_add_ker_general {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (x : ι → ℂ) :
    ∃ y ∈ LinearMap.range (Matrix.mulVecLin M),
      ∃ k ∈ LinearMap.ker (Matrix.mulVecLin M),
        x = y + k ∧ fInner y k = 0 := by
  have hx : x ∈ LinearMap.range (Matrix.mulVecLin M) ⊔
      LinearMap.ker (Matrix.mulVecLin M) := by
    rw [range_sup_ker_eq_top_general hM]
    exact Submodule.mem_top
  obtain ⟨y, hy, k, hk, hyk⟩ := Submodule.mem_sup.mp hx
  refine ⟨y, hy, k, hk, hyk.symm, ?_⟩
  obtain ⟨z, rfl⟩ := hy
  rw [fInner_mulVecLin M hM z k, LinearMap.mem_ker.mp hk, fInner_zero_right]

/-- **Every vector splits into an orthogonal range part and a kernel part**, for
matrices indexed by `Fin n`. -/
theorem exists_range_add_ker {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (x : Fin n → ℂ) :
    ∃ y ∈ LinearMap.range (Matrix.mulVecLin M),
      ∃ k ∈ LinearMap.ker (Matrix.mulVecLin M),
        x = y + k ∧ fInner y k = 0 :=
  exists_range_add_ker_general hM x

end QuantumComplexityTheory.Shallow2DBoundary
