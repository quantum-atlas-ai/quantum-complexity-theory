/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.RankOneMeasureZero
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P38-9 (partial): a set of empty interior admits no open image

The source states, for every cut `S` with a crossing edge: the rank-one locus `D_S` is a proper real
algebraic subvariety, hence has empty interior and measure zero; therefore no continuous injective map
of a nonempty open set into the parameter space can have its image in `D_S` (Brouwer's invariance of
domain), and no "reduction with a gap" can map an open neighbourhood of a YES instance into `D_S`.

What is formalised here, for a polynomial cut family `M` (a matrix of polynomials in the parameters):

* the first half is `RankOneMeasureZero.rankOne_emptyInterior_and_properAlgebraic`: if the cut matrix
  takes a value of rank at least two somewhere, then `interior (rankOneSet M) = ∅` and `rankOneSet M`
  lies in the proper algebraic set `minorSet M`;
* the general principle that the invariance of domain feeds into: a nonempty open set is never
  contained in a set of empty interior (`not_isOpen_of_subset_of_empty_interior`), so no map with a
  nonempty open image has that image inside such a set (`not_isOpen_image_of_subset`), and an open map
  defined on a nonempty open set produces a point outside it (`exists_not_mem_of_isOpenMap`);
* the **smooth case**, unconditionally: if the encoding `R` is strictly differentiable at `x₀` with an
  invertible derivative, then the range of `R` contains a neighbourhood of `R x₀` (the inverse function
  theorem, `HasStrictFDerivAt.map_nhds_eq_of_equiv`) and no neighbourhood of `x₀` is mapped into a set
  of empty interior (`range_mem_nhds_of_strictFDerivAt`, `not_eventually_mem_of_strictFDerivAt`);
* these applied to `rankOneSet M`.

What is NOT formalised: Brouwer's invariance of domain for a merely continuous injective map is not in
this Mathlib (searched), so the continuous case of parts (1) and (2) is only covered through the
hypothesis that the image is open; the Lebesgue measure of `D_S` is not addressed; and the cut matrix
of the three-layer circuit is not shown here to be a polynomial family in the gate parameters (`M` is
taken as given, as in the P9.81 and P9.136 line). The item is therefore partial.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.EmptyInterior

open scoped Matrix BigOperators
open MvPolynomial Filter Topology
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.RankOneMeasureZero

noncomputable section

/-! ### The general principle -/

section General

variable {X : Type*} [TopologicalSpace X]

/-- A nonempty open set is never contained in a set of empty interior. -/
theorem not_isOpen_of_subset_of_empty_interior {D U : Set X} (hD : interior D = ∅) (hne : U.Nonempty)
    (hsub : U ⊆ D) : ¬ IsOpen U := by
  intro hU
  have hle : U ⊆ interior D := by
    rw [← hU.interior_eq]
    exact interior_mono hsub
  rw [hD] at hle
  exact hne.not_subset_empty hle

/-- A nonempty open set contains a point outside any given set of empty interior. -/
theorem exists_not_mem_of_isOpen {D U : Set X} (hD : interior D = ∅) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, y ∉ D := by
  by_contra h
  apply not_isOpen_of_subset_of_empty_interior hD hne ?_ hU
  intro y hy
  by_contra hyD
  exact h ⟨y, hy, hyD⟩

/-- **Proposition P38-9 (1), in the form that needs no theorem of Brouwer.** If the image of a nonempty
set under a map is open, then that image is not contained in a set of empty interior.  For a continuous
injective map of a nonempty open subset of `ℝᵐ` the image is open by the invariance of domain, which is
not available here; the openness of the image is therefore an explicit hypothesis. -/
theorem not_isOpen_image_of_subset {Y : Type*} {D : Set X} {Ω : Set Y} {R : Y → X} (hD : interior D = ∅)
    (hne : Ω.Nonempty) (hsub : R '' Ω ⊆ D) : ¬ IsOpen (R '' Ω) :=
  not_isOpen_of_subset_of_empty_interior hD (Set.image_nonempty.mpr hne) hsub

/-- **Proposition P38-9 (1) for an encoding that is an open map** (for instance a local diffeomorphism
at every point).  No nonempty open set has its image inside a set of empty interior. -/
theorem not_subset_range_of_isOpenMap {D : Set X} (hD : interior D = ∅) {R : X → X} (hopen : IsOpenMap R)
    {Ω : Set X} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) : ¬ R '' Ω ⊆ D := fun hsub =>
  not_isOpen_image_of_subset hD hne hsub (hopen Ω hΩ)

/-- **Proposition P38-9 (3) for an encoding that is an open map.** On a nonempty open set the encoding
produces a point outside any given set of empty interior. -/
theorem exists_not_mem_of_isOpenMap {D : Set X} (hD : interior D = ∅) {R : X → X} (hopen : IsOpenMap R)
    {Ω : Set X} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) : ∃ y ∈ R '' Ω, y ∉ D :=
  exists_not_mem_of_isOpen hD (hopen Ω hΩ) (Set.image_nonempty.mpr hne)

end General

/-! ### The smooth case: the inverse function theorem replaces the invariance of domain -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The range of a map with an invertible strict derivative at `x₀` contains a neighbourhood of the
image point.** This is the smooth form of the invariance of domain, by the inverse function theorem. -/
theorem range_mem_nhds_of_strictFDerivAt {R : E → E} {x₀ : E} {R' : E ≃L[ℝ] E}
    (hR : HasStrictFDerivAt R (R' : E →L[ℝ] E) x₀) : Set.range R ∈ 𝓝 (R x₀) := by
  rw [← hR.map_nhds_eq_of_equiv, ← Set.image_univ]
  exact Filter.image_mem_map Filter.univ_mem

/-- **Proposition P38-9 (1) and (2) for a smooth encoding.** If `R` is strictly differentiable at `x₀`
with an invertible derivative, then no neighbourhood of `x₀` is mapped into a set of empty interior. -/
theorem not_eventually_mem_of_strictFDerivAt {D : Set E} (hD : interior D = ∅) {R : E → E} {x₀ : E}
    {R' : E ≃L[ℝ] E} (hR : HasStrictFDerivAt R (R' : E →L[ℝ] E) x₀) : ¬ ∀ᶠ x in 𝓝 x₀, R x ∈ D := by
  intro h
  have hmem' : {y | y ∈ D} ∈ Filter.map R (𝓝 x₀) :=
    Filter.eventually_iff.mp (Filter.eventually_map.mp h)
  have hmem : R x₀ ∈ interior D :=
    mem_interior_iff_mem_nhds.mpr (by rw [← hR.map_nhds_eq_of_equiv]; exact hmem')
  rw [hD] at hmem
  exact hmem

end Smooth

/-! ### The rank-one parameter set of a cut -/

variable {m a b : ℕ}

/-- **Proposition P38-9 (1) for the rank-one parameter set of a cut.** If the cut family takes a value of
rank at least two somewhere, then no map defined on a nonempty set has an open image contained in the
rank-one parameter set. -/
theorem not_isOpen_image_of_subset_rankOneSet (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (h : ∃ p : Fin m → ℝ, 2 ≤ (polyMat M p).rank) {Y : Type*} {Ω : Set Y} {R : Y → (Fin m → ℝ)}
    (hne : Ω.Nonempty) (hsub : R '' Ω ⊆ rankOneSet M) : ¬ IsOpen (R '' Ω) :=
  not_isOpen_image_of_subset (rankOne_emptyInterior_and_properAlgebraic M h).1 hne hsub

/-- **Proposition P38-9 (3) for the rank-one parameter set of a cut, open-map case.** An encoding that
is an open map and is defined on a nonempty open set produces a parameter value outside the rank-one
parameter set. -/
theorem exists_not_mem_rankOneSet_of_isOpenMap (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (h : ∃ p : Fin m → ℝ, 2 ≤ (polyMat M p).rank) {R : (Fin m → ℝ) → (Fin m → ℝ)} (hopen : IsOpenMap R)
    {Ω : Set (Fin m → ℝ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ y ∈ R '' Ω, y ∉ rankOneSet M :=
  exists_not_mem_of_isOpenMap (rankOne_emptyInterior_and_properAlgebraic M h).1 hopen hΩ hne

/-- **Proposition P38-9 (2) for the rank-one parameter set of a cut, smooth case.** If the cut family
takes a value of rank at least two somewhere, then an encoding that is strictly differentiable at `x₀`
with an invertible derivative maps no neighbourhood of `x₀` into the rank-one parameter set: a
reduction with a gap cannot be of this kind. -/
theorem not_eventually_mem_rankOneSet_of_strictFDerivAt
    (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (h : ∃ p : Fin m → ℝ, 2 ≤ (polyMat M p).rank) {R : (Fin m → ℝ) → (Fin m → ℝ)} {x₀ : Fin m → ℝ}
    {R' : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)} (hR : HasStrictFDerivAt R (R' : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) x₀) :
    ¬ ∀ᶠ x in 𝓝 x₀, R x ∈ rankOneSet M :=
  not_eventually_mem_of_strictFDerivAt (rankOne_emptyInterior_and_properAlgebraic M h).1 hR

end

end QuantumComplexityTheory.Shallow2DBoundary.EmptyInterior
