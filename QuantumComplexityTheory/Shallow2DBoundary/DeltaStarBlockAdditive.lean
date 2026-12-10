import QuantumComplexityTheory.Shallow2DBoundary.DeltaStarNonneg
import QuantumComplexityTheory.Shallow2DBoundary.CMIAdditivityFam
import QuantumComplexityTheory.Shallow2DBoundary.EvenRowPairAdditivity

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

/-!

# `T9.53`, `δ_*` level: subadditivity of `δ_*` over independent blocks

Inventory row `T9.53` (source `P20-2′`, quoted in `PAPER-STRUCTURED-v20.md` §9.26.8) states
that the output of the `V_even` circuit factorises over the row pairs, that the CMI is
additive across them, and **therefore**

`δ_* ≤ ∑_j δ_*^{(j)}`.

`EvenRowPairAdditivity.lean` proves the first two halves (distribution factorisation and
`L9.52`).  This file proves the third: the `δ_*` bound.  It is a general statement about a
product distribution over independent blocks; nothing in it is specific to the `V_even`
circuit, which enters only in the final instantiation.

## The shape of the statement

`DeltaStar.deltaStar` is defined on `Prob n = BitString n → ℝ`, i.e. on the index type
`Fin n`, while the block distributions `q j` live on the block subtypes `↥(Q j)`.  The
`δ_*` maximum must therefore be available on an **arbitrary** finite index type.

## Why the value set is a `Set` and not a `Finset`

A previous attempt defined the generic `δ_*` as
`(gCandidateValues ...).max' ...`, where `gCandidateValues` is the image of the huge
`Finset.univ.filter` over all triples of `Finset ι`.  Unfolding that definition forced the
kernel to reduce the filtered enumeration, which exceeded the heartbeat budget.

Here the value set is a genuine `Set ℝ` built from an existential, and `δ_*` is its
`sSup`.  The lattice lemmas `le_csSup` / `csSup_le` only need boundedness (from the
finiteness of the triple type) and membership of individual values, so the huge
enumeration is never unfolded.  The only place where the concrete `Finset` definition
`DeltaStar.candidates` is unfolded is the single bridge `gDeltaStar_eq_deltaStar`.

## Contents

* `gDistInf`, `gIsDeltaCandidate`, `gDeltaValueSet`, `gDeltaStar`, with
  `gDistInf_empty_left`/`gDistInf_empty_right`, `gDistInf_le` (a pair distance bounds the
  minimum), `gDistInf_mono_of_nonempty` (**nonempty** monotonicity: a smaller pair of
  nonempty sets has the larger minimum; the empty case is a counterexample to the
  unrestricted statement), `gDistInf_image` (a reindexing of the two sides), the
  elementary candidate lemmas `gIsDeltaCandidate.nonempty_or_eq_zero`, `le_gDeltaStar`,
  `gDeltaStar_le_of_forall_le`, `gDeltaStar_nonneg_of_forall_nonneg`,
  `gCMI_empty_left`/`gCMI_empty_right`, and the bridge `gDeltaStar_eq_deltaStar`;
* `confEquiv`, `assignEquivImage`, `gRestrict_image_comp`, `gMarginal_confEquiv`,
  `gRegionEntropy_confEquiv`, `gCMI_confEquiv`: the CMI is invariant under a bijection of
  the index type;
* `gCMI_nonneg_of_pointwise_nonneg`, `gDeltaStar_nonneg_of_pointwise_nonneg`: the generic
  nonnegativity, transported from `DeltaStarNonneg.classicalCMI_nonneg_of_nonneg` along
  `Fintype.equivFin`;
* `distBlock`, `partIn_subset_val`, `disjoint_partIn`, `gDistInf_partIn_le`, and the
  per-candidate block bound `gCMI_partIn_le_deltaStar`: for a candidate triple `(A,B,C)`
  of the product distribution, the part of the triple inside a block is either a
  candidate of that block (disjointness and the distance bound are inherited) or has
  vanishing CMI (when `partIn A j` or `partIn C j` is empty);
* `gDeltaStar_prodDist_le_sum`: **the `δ_*` subadditivity** `δ_*(⊗_j q_j) ≤ ∑_j δ_*^{(j)}`;
* `deltaStar_prodDist_le_sum` and the `T9.53` instance `evenOutput_deltaStar_le_sum`.

## Scope

This proves only the `δ_*` subadditivity of `T9.53`.  The distribution factorisation and
the CMI additivity are not reproved here; they are `EvenRowPairAdditivity`'s
`evenOutput_prob_eq_prodDist` and `CMIAdditivityFam`'s `gCMI_prodDist`.  The `T9.53`
instance keeps the explicit normalisation hypothesis `hq` of
`EvenRowPairAdditivity.evenOutput_cmi_additive`: unitarity of the gates, and hence
normalisation of the local output distributions, is not established in this development.
Nothing here bounds `δ_*` in the distance `l`, proves any decay, or says anything about
the shallow-2d simulation problem beyond this accounting identity.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

variable {ι : Type*} [_iFinι : Fintype ι] [_iDecι : DecidableEq ι]

/-! ### 1. A generic `δ_*` on an arbitrary finite index type

`DeltaStar.distInf` and `IsDeltaCandidate` are copied with `ι` in place of `Fin n`.  The
`δ_*` functional itself is **not** copied as a `Finset.max'`: it is the supremum of the
set of candidate values, which is bounded because the triples of `Finset ι` live in a
finite type. -/

/-- **The minimum pairwise distance of two subsets**, on an arbitrary finite index type;
`DeltaStar.distInf` is the `Fin n` case.  The minimum is declared `0` when one side is
empty, so that `l ≥ 1` excludes empty sides as in `DeltaStar.lean`. -/
def gDistInf (dist : ι → ι → ℕ) (A C : Finset ι) : ℕ :=
  if h : (A.product C).Nonempty then
    (((A.product C).image (fun q : ι × ι => dist q.1 q.2)).min'
      (h.image (fun q : ι × ι => dist q.1 q.2)))
  else 0

/-- **`gDistInf` is `distInf` on `Fin n`**, definitionally. -/
theorem gDistInf_eq_distInf {n : ℕ} (dist : Fin n → Fin n → ℕ) (A C : Finset (Fin n)) :
    gDistInf dist A C = distInf dist A C := rfl

/-- **A candidate triple** of the generic `δ_*` maximization: pairwise disjoint regions
whose minimum distance is at least `l`.  The regions need not cover the index type. -/
def gIsDeltaCandidate (dist : ι → ι → ℕ) (l : ℕ) (A B C : Finset ι) : Prop :=
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ l ≤ gDistInf dist A C

/-- **`gDistInf` of an empty right side is zero.** -/
theorem gDistInf_empty_right (dist : ι → ι → ℕ) (A : Finset ι) :
    gDistInf dist A ∅ = 0 := by
  unfold gDistInf
  rw [dite_eq_right]
  simp

/-- **`gDistInf` of an empty left side is zero.** -/
theorem gDistInf_empty_left (dist : ι → ι → ℕ) (C : Finset ι) :
    gDistInf dist ∅ C = 0 := by
  unfold gDistInf
  rw [dite_eq_right]
  simp

/-- **A basic bound for `gDistInf`**: the minimum distance is at most the distance of any
pair `a ∈ A`, `c ∈ C`. -/
theorem gDistInf_le (dist : ι → ι → ℕ) {A C : Finset ι} {a c : ι} (ha : a ∈ A)
    (hc : c ∈ C) : gDistInf dist A C ≤ dist a c := by
  have hne : (A.product C).Nonempty := ⟨(a, c), Finset.mem_product.mpr ⟨ha, hc⟩⟩
  unfold gDistInf
  rw [dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨(a, c), Finset.mem_product.mpr ⟨ha, hc⟩, rfl⟩)

/-- **The minimum over a pair of larger sets is smaller**: if `A' ⊆ A` and `C' ⊆ C` then
`dist_inf(A, C) ≤ dist_inf(A', C')`.  This is the **nonempty** form of monotonicity: with
the empty-side convention `0` the statement fails when `A'` or `C'` is empty (the larger
pair can have a positive minimum while the smaller one is `0`). -/
theorem gDistInf_mono_of_nonempty (dist : ι → ι → ℕ) {A A' C C' : Finset ι}
    (hA : A' ⊆ A) (hC : C' ⊆ C) (hA' : A'.Nonempty) (hC' : C'.Nonempty) :
    gDistInf dist A C ≤ gDistInf dist A' C' := by
  have hne : (A.product C).Nonempty :=
    hA'.product hC' |>.mono (Finset.product_subset_product hA hC)
  have hne' : (A'.product C').Nonempty := hA'.product hC'
  unfold gDistInf
  rw [dite_eq_left hne, dite_eq_left hne']
  exact Finset.min'_le _ _
    (Finset.image_subset_image (Finset.product_subset_product hA hC) (Finset.min'_mem _ _))

omit [Fintype ι] in
/-- **Reindexing the two sides of `gDistInf` by a map `f`.**  No injectivity is needed:
the value sets over `A × C` and over `A.image f × C.image f` are the same. -/
theorem gDistInf_image {α : Type*} [_iFinα : Fintype α] [_iDecα : DecidableEq α] (f : α → ι)
    (dist : ι → ι → ℕ) (A C : Finset α) :
    gDistInf dist (A.image f) (C.image f)
      = gDistInf (fun a c => dist (f a) (f c)) A C := by
  classical
  by_cases h : (A.product C).Nonempty
  · have h' : ((A.image f).product (C.image f)).Nonempty := by
      obtain ⟨⟨a, c⟩, hac⟩ := h
      exact ⟨(f a, f c), Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem f (Finset.mem_product.mp hac).1,
         Finset.mem_image_of_mem f (Finset.mem_product.mp hac).2⟩⟩
    unfold gDistInf
    rw [dite_eq_left h', dite_eq_left h]
    apply le_antisymm
    · apply Finset.le_min'
      intro y hy
      obtain ⟨⟨a, c⟩, hac, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.min'_le _ _ (Finset.mem_image.mpr
        ⟨(f a, f c), Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem f (Finset.mem_product.mp hac).1,
           Finset.mem_image_of_mem f (Finset.mem_product.mp hac).2⟩, rfl⟩)
    · apply Finset.le_min'
      intro z hz
      obtain ⟨⟨i, i'⟩, hii, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hii).1
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hii).2
      exact Finset.min'_le _ _ (Finset.mem_image.mpr
        ⟨(a, c), Finset.mem_product.mpr ⟨ha, hc⟩, rfl⟩)
  · have h' : ¬ ((A.image f).product (C.image f)).Nonempty := by
      intro hh
      apply h
      obtain ⟨⟨i, i'⟩, hii⟩ := hh
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hii).1
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hii).2
      exact ⟨(a, c), Finset.mem_product.mpr ⟨ha, hc⟩⟩
    unfold gDistInf
    rw [dite_eq_right h', dite_eq_right h]

/-- A candidate triple with `l ≥ 1` has nonempty outer regions.  Conversely, a candidate
triple with `l = 0` may have an empty outer region.  This is the only place where the
`0`-convention of `gDistInf` is used. -/
theorem gIsDeltaCandidate.nonempty_or_eq_zero {dist : ι → ι → ℕ} {l : ℕ} {A B C : Finset ι}
    (h : gIsDeltaCandidate dist l A B C) : l = 0 ∨ (A.Nonempty ∧ C.Nonempty) := by
  rcases eq_or_ne l 0 with h0 | h0
  · exact Or.inl h0
  · have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr h0
    have hd := h.2.2.2
    refine Or.inr ⟨?_, ?_⟩
    · by_contra hA
      rw [Finset.not_nonempty_iff_eq_empty.mp hA, gDistInf_empty_left] at hd
      omega
    · by_contra hC
      rw [Finset.not_nonempty_iff_eq_empty.mp hC, gDistInf_empty_right] at hd
      omega

/-- **The set of `δ_*` candidate values**: the `gCMI` of a candidate triple.  The
disjunct `l = 0 ∨ (A.Nonempty ∧ C.Nonempty)` is automatic for a candidate
(`gIsDeltaCandidate.nonempty_or_eq_zero`) and records that `l = 0` does not force
nonempty regions; it is kept because it makes the empty-triple convention explicit. -/
def gDeltaValueSet (p : Conf ι → ℝ) (dist : ι → ι → ℕ) (l : ℕ) : Set ℝ :=
  {v : ℝ | ∃ A B C : Finset ι, gIsDeltaCandidate dist l A B C ∧
    (l = 0 ∨ (A.Nonempty ∧ C.Nonempty)) ∧ v = gCMI p A B C}

/-- **The generic `δ_*`**: the supremum of the candidate values.  When there is no
candidate triple the set is empty and `sSup ∅ = 0` (`Real.sSup_empty`), matching the
empty-candidate convention of `DeltaStar.deltaStar`. -/
def gDeltaStar (p : Conf ι → ℝ) (dist : ι → ι → ℕ) (l : ℕ) : ℝ :=
  sSup (gDeltaValueSet p dist l)

/-- **The value set is bounded above.**  The triples of `Finset ι` live in a finite type,
so the set of values is a subset of the range of `gCMI` over that finite type.  This is
the only boundedness input of the `sSup` API; the enumeration itself is never unfolded. -/
theorem gDeltaValueSet_bddAbove (p : Conf ι → ℝ) (dist : ι → ι → ℕ) (l : ℕ) :
    BddAbove (gDeltaValueSet p dist l) := by
  refine Set.Finite.bddAbove (Set.Finite.subset
    (Set.finite_range
      (fun q : Finset ι × Finset ι × Finset ι => gCMI p q.1 q.2.1 q.2.2)) ?_)
  rintro v ⟨A, B, C, -, -, rfl⟩
  exact ⟨(A, B, C), rfl⟩

/-- **Every candidate value is at most `gDeltaStar`.** -/
theorem le_gDeltaStar (p : Conf ι → ℝ) (dist : ι → ι → ℕ) (l : ℕ) {A B C : Finset ι}
    (h : gIsDeltaCandidate dist l A B C) : gCMI p A B C ≤ gDeltaStar p dist l := by
  unfold gDeltaStar
  exact le_csSup (gDeltaValueSet_bddAbove p dist l)
    ⟨A, B, C, h, h.nonempty_or_eq_zero, rfl⟩

/-- **A uniform bound on the candidate values bounds `gDeltaStar`.** -/
theorem gDeltaStar_le_of_forall_le (p : Conf ι → ℝ) (dist : ι → ι → ℕ) (l : ℕ) {M : ℝ}
    (hM : 0 ≤ M)
    (h : ∀ A B C : Finset ι, gIsDeltaCandidate dist l A B C → gCMI p A B C ≤ M) :
    gDeltaStar p dist l ≤ M := by
  unfold gDeltaStar
  rcases Set.eq_empty_or_nonempty (gDeltaValueSet p dist l) with hem | hne
  · rw [hem, Real.sSup_empty]
    exact hM
  · refine csSup_le hne ?_
    rintro v ⟨A, B, C, hc, -, rfl⟩
    exact h A B C hc

/-- **A uniform nonnegativity hypothesis on the candidate values makes `gDeltaStar`
nonnegative.**  This is the form in which the classical strong subadditivity of the
Shannon entropy is consumed. -/
theorem gDeltaStar_nonneg_of_forall_nonneg (p : Conf ι → ℝ) (dist : ι → ι → ℕ) (l : ℕ)
    (h : ∀ A B C : Finset ι, gIsDeltaCandidate dist l A B C → 0 ≤ gCMI p A B C) :
    0 ≤ gDeltaStar p dist l := by
  unfold gDeltaStar
  rcases Set.eq_empty_or_nonempty (gDeltaValueSet p dist l) with hem | hne
  · rw [hem, Real.sSup_empty]
  · obtain ⟨v, hv⟩ := hne
    obtain ⟨A, B, C, hc, hne', hv'⟩ := hv
    exact (h A B C hc).trans
      (le_csSup (gDeltaValueSet_bddAbove p dist l) ⟨A, B, C, hc, hne', rfl⟩)

/-- **A trivial left slot of `gCMI`.** -/
theorem gCMI_empty_left (p : Conf ι → ℝ) (B C : Finset ι) : gCMI p ∅ B C = 0 := by
  unfold gCMI
  simp

/-- **A trivial right slot of `gCMI`.** -/
theorem gCMI_empty_right (p : Conf ι → ℝ) (A B : Finset ι) : gCMI p A B ∅ = 0 := by
  unfold gCMI
  simp

/-- **The value set on `Fin n` is the `Finset` of candidate values of `DeltaStar`.**  The
two candidate predicates differ only by the automatic nonempty disjunct, and `gCMI` is
`classicalCMI` there. -/
theorem gDeltaValueSet_eq_candidateValues {n : ℕ} (p : Prob n)
    (dist : Fin n → Fin n → ℕ) (l : ℕ) :
    gDeltaValueSet (ι := Fin n) p dist l = ↑(candidateValues p dist l) := by
  ext v
  constructor
  · rintro ⟨A, B, C, hc, -, rfl⟩
    refine Finset.mem_image.mpr ⟨(A, B, C), ?_, ?_⟩
    · exact (mem_candidates dist l (A, B, C)).mpr ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
    · exact (gCMI_eq_classicalCMI p A B C).symm
  · intro hv
    obtain ⟨q, hq, hvq⟩ := Finset.mem_image.mp hv
    obtain ⟨A, B, C⟩ := q
    have hc := (mem_candidates dist l (A, B, C)).mp hq
    exact ⟨A, B, C, ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩,
      gIsDeltaCandidate.nonempty_or_eq_zero ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩,
      hvq.symm.trans (gCMI_eq_classicalCMI p A B C).symm⟩

/-- **The generic `δ_*` is `deltaStar` on `Fin n`.**  This is the single bridge that
touches the concrete `Finset`-based definition; both sides are `sSup`/`max'` of the same
finite set of values. -/
theorem gDeltaStar_eq_deltaStar {n : ℕ} (p : Prob n) (dist : Fin n → Fin n → ℕ) (l : ℕ) :
    gDeltaStar (ι := Fin n) p dist l = deltaStar p dist l := by
  have hset := gDeltaValueSet_eq_candidateValues p dist l
  unfold gDeltaStar deltaStar
  rw [hset]
  by_cases h : (candidates n dist l).Nonempty
  · have hmem : (candidateValues p dist l).Nonempty := h.image (candidateCMI p)
    rw [dite_eq_left h]
    rw [← Finset.sup'_id_eq_csSup (candidateValues p dist l) hmem]
    rw [← Finset.max'_eq_sup']
  · have hempty : candidateValues p dist l = ∅ := by
      unfold candidateValues
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.image_empty]
    rw [dite_eq_right h, hempty]
    simp

/-! ### 2. Reindexing a distribution along a bijection of the index type -/

section Transport

variable {κ : Type*} [_iFinκ : Fintype κ] [_iDecκ : DecidableEq κ]

/-- **Transport of configurations along a bijection of the index types.** -/
def confEquiv (e : ι ≃ κ) : Conf ι ≃ Conf κ where
  toFun z := fun k => z (e.symm k)
  invFun w := fun i => w (e i)
  left_inv z := by
    funext i
    simp
  right_inv w := by
    funext k
    simp

/-- Evaluation of the transported configuration. -/
theorem confEquiv_apply (e : ι ≃ κ) (z : Conf ι) (k : κ) :
    confEquiv e z k = z (e.symm k) := rfl

/-- Evaluation of the inverse transport. -/
theorem confEquiv_symm_apply (e : ι ≃ κ) (w : Conf κ) (i : ι) :
    (confEquiv e).symm w i = w (e i) := rfl

/-- **Transport of an assignment on a region `S` to an assignment on its image.** -/
def assignEquivImage (e : ι ≃ κ) (S : Finset ι) :
    (↥S → Bool) ≃ (↥(S.image e) → Bool) where
  toFun a := fun t => a ⟨e.symm t.1, by
    obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp t.2
    rw [← hie, Equiv.symm_apply_apply]
    exact hi⟩
  invFun b := fun i => b ⟨e i.1, Finset.mem_image_of_mem e i.2⟩
  left_inv a := by
    funext i
    exact congrArg a (Subtype.ext (by simp))
  right_inv b := by
    funext t
    exact congrArg b (Subtype.ext (by simp))

/-- **Restriction commutes with the transport**: restricting a transported configuration to
the image region is transporting its restriction. -/
theorem gRestrict_image_comp (e : ι ≃ κ) (S : Finset ι) (z : Conf ι) :
    gRestrict (S.image e) (confEquiv e z) = assignEquivImage e S (gRestrict S z) := by
  funext t
  rfl

/-- **The marginal of a transported distribution is the transported marginal.** -/
theorem gMarginal_confEquiv (e : ι ≃ κ) (p : Conf κ → ℝ) (S : Finset ι) (a : ↥S → Bool) :
    gMarginal (fun z => p (confEquiv e z)) S a
      = gMarginal p (S.image e) (assignEquivImage e S a) := by
  classical
  rw [gMarginal_eq_sum_fiber, gMarginal_eq_sum_fiber]
  refine Fintype.sum_equiv (confEquiv e) _ _ (fun z => ?_)
  have hiff : (gRestrict S z = a) ↔
      (gRestrict (S.image e) (confEquiv e z) = assignEquivImage e S a) := by
    rw [gRestrict_image_comp]
    exact ⟨fun h => congrArg (assignEquivImage e S) h, fun h => (assignEquivImage e S).injective h⟩
  by_cases h : gRestrict S z = a
  · have h' : gRestrict (S.image e) (confEquiv e z) = assignEquivImage e S a := hiff.mp h
    simp [h, h']
  · have h' : ¬ (gRestrict (S.image e) (confEquiv e z) = assignEquivImage e S a) :=
      fun hh => h (hiff.mpr hh)
    simp [h, h']

/-- **The region entropy is invariant under a bijection of the index type.** -/
theorem gRegionEntropy_confEquiv (e : ι ≃ κ) (p : Conf κ → ℝ) (S : Finset ι) :
    gRegionEntropy (fun z => p (confEquiv e z)) S = gRegionEntropy p (S.image e) := by
  unfold gRegionEntropy
  rw [funext (fun a => gMarginal_confEquiv e p S a)]
  exact shannonEntropy_equiv (assignEquivImage e S) (gMarginal p (S.image e))

/-- **The CMI is invariant under a bijection of the index type.** -/
theorem gCMI_confEquiv (e : ι ≃ κ) (p : Conf κ → ℝ) (A B C : Finset ι) :
    gCMI (fun z => p (confEquiv e z)) A B C
      = gCMI p (A.image e) (B.image e) (C.image e) := by
  unfold gCMI
  rw [gRegionEntropy_confEquiv, gRegionEntropy_confEquiv, gRegionEntropy_confEquiv,
    gRegionEntropy_confEquiv]
  simp only [Finset.image_union]

end Transport

/-- **The image of disjoint finsets under an injective map is disjoint.** -/
theorem disjoint_image_of_injective {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {A B : Finset α} (h : Disjoint A B) :
    Disjoint (A.image f) (B.image f) := by
  rw [Finset.disjoint_left] at h ⊢
  intro x hx hx'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hx'
  exact h ha (by rw [← hf hba]; exact hb)

/-- **The generic CMI is nonnegative for a pointwise nonnegative distribution.**  Proved by
transporting `DeltaStarNonneg.classicalCMI_nonneg_of_nonneg` along `Fintype.equivFin ι`. -/
theorem gCMI_nonneg_of_pointwise_nonneg (p : Conf ι → ℝ) (A B C : Finset ι)
    (hp : ∀ z, 0 ≤ p z) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    0 ≤ gCMI p A B C := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let pc : Prob (Fintype.card ι) := fun z => p (fun i => z (e i))
  have hpc : ∀ z : BitString (Fintype.card ι), 0 ≤ pc z := fun z => hp _
  have h1 : gCMI p A B C = gCMI (fun z : Conf ι => pc (confEquiv e z)) A B C := by
    congr 1
    funext z
    simp [pc, confEquiv]
  rw [h1, gCMI_confEquiv, gCMI_eq_classicalCMI]
  exact classicalCMI_nonneg_of_nonneg pc _ _ _ hpc
    (disjoint_image_of_injective e.injective hAB)
    (disjoint_image_of_injective e.injective hAC)
    (disjoint_image_of_injective e.injective hBC)

/-- **The generic `δ_*` is nonnegative for a pointwise nonnegative distribution.** -/
theorem gDeltaStar_nonneg_of_pointwise_nonneg (p : Conf ι → ℝ) (dist : ι → ι → ℕ) (l : ℕ)
    (hp : ∀ z, 0 ≤ p z) : 0 ≤ gDeltaStar p dist l :=
  gDeltaStar_nonneg_of_forall_nonneg p dist l (fun A B C hc =>
    gCMI_nonneg_of_pointwise_nonneg p A B C hp hc.1 hc.2.1 hc.2.2.1)

/-! ### 3. `δ_*` over independent blocks -/

variable {J : Type*} [_iFinJ : Fintype J] [_iDecJ : DecidableEq J]
variable (Q : J → Finset ι)

/-- **The distance inside a block**, inherited from the distance on all sites. -/
def distBlock (dist : ι → ι → ℕ) (j : J) (i i' : ↥(Q j)) : ℕ := dist (i : ι) (i' : ι)

/-- **The block part of a region is contained in it** (as a set of sites). -/
theorem partIn_subset_val (A : Finset ι) (j : J) :
    (partIn (Q j) A).image (Subtype.val : ↥(Q j) → ι) ⊆ A := by
  intro i hi
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
  exact mem_partIn.mp hx

/-- **Disjoint regions have disjoint block parts.** -/
theorem disjoint_partIn {A B : Finset ι} (h : Disjoint A B) (j : J) :
    Disjoint (partIn (Q j) A) (partIn (Q j) B) := by
  rw [Finset.disjoint_left] at h ⊢
  intro i hi hi'
  exact h (mem_partIn.mp hi) (mem_partIn.mp hi')

/-- **The parts of a far-apart pair inside a block are far apart**, provided both parts
are nonempty.  The minimum over the block parts is at least the minimum over the whole
regions (`gDistInf_mono_of_nonempty`), and the two minima agree under the block's own
distance record (`gDistInf_image`). -/
theorem gDistInf_partIn_le (dist : ι → ι → ℕ) (l : ℕ) {A C : Finset ι}
    (hd : l ≤ gDistInf dist A C) (j : J)
    (hA : (partIn (Q j) A).Nonempty) (hC : (partIn (Q j) C).Nonempty) :
    l ≤ gDistInf (distBlock Q dist j) (partIn (Q j) A) (partIn (Q j) C) := by
  have hmono := gDistInf_mono_of_nonempty dist (partIn_subset_val Q A j)
    (partIn_subset_val Q C j) (hA.image Subtype.val) (hC.image Subtype.val)
  have himg := gDistInf_image (Subtype.val : ↥(Q j) → ι) dist
    (partIn (Q j) A) (partIn (Q j) C)
  exact le_trans hd (le_trans hmono (le_of_eq himg))

/-- **The block part of a candidate triple is bounded by the block's `δ_*`.**  If the parts
`partIn A j` and `partIn C j` are nonempty, the restricted triple is a candidate of the
block: disjointness is inherited and the distance bound follows from
`gDistInf_partIn_le`.  If one of them is empty, the block CMI vanishes
(`gCMI_empty_left`/`gCMI_empty_right`) and the block `δ_*` is nonnegative
(`gDeltaStar_nonneg_of_pointwise_nonneg`). -/
theorem gCMI_partIn_le_deltaStar (q : (j : J) → Conf ↥(Q j) → ℝ)
    (hq : ∀ j z, 0 ≤ q j z) (dist : ι → ι → ℕ) (l : ℕ) {A B C : Finset ι}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hd : l ≤ gDistInf dist A C) (j : J) :
    gCMI (q j) (partIn (Q j) A) (partIn (Q j) B) (partIn (Q j) C)
      ≤ gDeltaStar (q j) (distBlock Q dist j) l := by
  by_cases hAn : (partIn (Q j) A).Nonempty
  · by_cases hCn : (partIn (Q j) C).Nonempty
    · refine le_gDeltaStar (q j) (distBlock Q dist j) l ?_
      exact ⟨disjoint_partIn Q hAB j, disjoint_partIn Q hAC j, disjoint_partIn Q hBC j,
        gDistInf_partIn_le Q dist l hd j hAn hCn⟩
    · have hC0 : partIn (Q j) C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCn
      have hz : gCMI (q j) (partIn (Q j) A) (partIn (Q j) B) (partIn (Q j) C) = 0 := by
        rw [hC0, gCMI_empty_right]
      rw [hz]
      exact gDeltaStar_nonneg_of_pointwise_nonneg (q j) (distBlock Q dist j) l (hq j)
  · have hA0 : partIn (Q j) A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAn
    have hz : gCMI (q j) (partIn (Q j) A) (partIn (Q j) B) (partIn (Q j) C) = 0 := by
      rw [hA0, gCMI_empty_left]
    rw [hz]
    exact gDeltaStar_nonneg_of_pointwise_nonneg (q j) (distBlock Q dist j) l (hq j)

/-- **`δ_*` is subadditive over independent blocks.**  If the blocks `Q j` partition the
sites, `q j` is a normalised nonnegative distribution on the block `Q j` and
`prodDist Q q` is their product, then

`δ_*(⊗_j q_j) ≤ ∑_j δ_*(q_j)`,

each `δ_*` being taken with the distance inherited by the block.  The proof bounds every
candidate value of the product distribution by `gCMI_prodDist` and
`gCMI_partIn_le_deltaStar`, and closes the empty-candidate case with the nonnegativity of
the right-hand side. -/
theorem gDeltaStar_prodDist_le_sum (hQ : ∀ i : ι, ∃! j : J, i ∈ Q j)
    (q : (j : J) → Conf ↥(Q j) → ℝ) (hnorm : ∀ j, ∑ z, q j z = 1)
    (hq : ∀ j z, 0 ≤ q j z) (dist : ι → ι → ℕ) (l : ℕ) :
    gDeltaStar (prodDist Q q) dist l ≤ ∑ j, gDeltaStar (q j) (distBlock Q dist j) l := by
  refine gDeltaStar_le_of_forall_le (prodDist Q q) dist l
    (Finset.sum_nonneg (fun j _ =>
      gDeltaStar_nonneg_of_pointwise_nonneg (q j) (distBlock Q dist j) l (hq j)))
    (fun A B C hc => ?_)
  rw [gCMI_prodDist Q hQ q hnorm A B C]
  exact Finset.sum_le_sum (fun j _ =>
    gCMI_partIn_le_deltaStar Q q hq dist l hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 j)

/-- **`δ_*` is subadditive over independent blocks, `Fin n` form.**  The left-hand side is
the concrete `DeltaStar.deltaStar` of the product distribution on `BitString n`; the
summands are the generic `gDeltaStar` of the block distributions, whose index types are the
block subtypes `↥(Q j)` and therefore not of the form `Fin n`.  The two agree on `Fin n`
by `gDeltaStar_eq_deltaStar`. -/
theorem deltaStar_prodDist_le_sum {n : ℕ} (Q : J → Finset (Fin n))
    (hQ : ∀ i : Fin n, ∃! j : J, i ∈ Q j) (q : (j : J) → Conf ↥(Q j) → ℝ)
    (hnorm : ∀ j, ∑ z, q j z = 1) (hq : ∀ j z, 0 ≤ q j z)
    (dist : Fin n → Fin n → ℕ) (l : ℕ) :
    deltaStar (prodDist Q q) dist l
      ≤ ∑ j, gDeltaStar (q j) (distBlock Q dist j) l := by
  rw [← gDeltaStar_eq_deltaStar]
  exact gDeltaStar_prodDist_le_sum Q hQ q hnorm hq dist l

/-! ### 4. The `T9.53` instance -/

/-- **`T9.53`, `δ_*` level.**  For the `V_even` depth-3 `H,V,H` circuit on a `W × H` grid
and a row-pair block product input, with normalised local output distributions, the `δ_*`
of the whole output distribution is at most the sum of the `δ_*` of the row-pair local
output distributions, each with the distance inherited by the row pair. -/
theorem evenOutput_deltaStar_le_sum (W H : ℕ) (L₁ L₂ L₃ L₄ : List (Gate (W * H)))
    (h₁ : IsOneQubitLayer L₁) (h₂ : IsOneQubitLayer L₂)
    (h₃ : IsOneQubitLayer L₃) (h₄ : IsOneQubitLayer L₄)
    (φ : (A : ↥(gridStripFamily W H)) →
      (↥(A : Finset (Fin (W * H))) → Bool) → ℂ)
    (hnorm : ∀ A : ↥(gridStripFamily W H),
      ∑ a : ↥(A : Finset (Fin (W * H))) → Bool,
        localProb φ (evenCircuit W H L₁ L₂ L₃ L₄) A a = 1)
    (dist : Fin (W * H) → Fin (W * H) → ℕ) (l : ℕ) :
    deltaStar
        (fun x : BitString (W * H) =>
          prob (applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄)
            (blockProduct (gridStripFamily W H) φ)) x) dist l
      ≤ ∑ A : ↥(gridStripFamily W H),
          gDeltaStar (localProb φ (evenCircuit W H L₁ L₂ L₃ L₄) A)
            (distBlock (fun A : ↥(gridStripFamily W H) => (A : Finset (Fin (W * H))))
              dist A) l := by
  rw [evenOutput_prob_eq_prodDist W H L₁ L₂ L₃ L₄ h₁ h₂ h₃ h₄ φ]
  exact deltaStar_prodDist_le_sum
    (fun A : ↥(gridStripFamily W H) => (A : Finset (Fin (W * H))))
    (existsUnique_mem_subtype_of_pairwiseDisjoint_cover
      gridStripFamily_pairwiseDisjoint gridStripFamily_biUnion)
    (localProb φ (evenCircuit W H L₁ L₂ L₃ L₄)) hnorm
    (fun A a => localProb_nonneg φ (evenCircuit W H L₁ L₂ L₃ L₄) A a) dist l

end

end QuantumComplexityTheory.Shallow2DBoundary
