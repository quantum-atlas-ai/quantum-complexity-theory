import QuantumComplexityTheory.Shallow2DBoundary.SupportStabilizer
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!

# P9.4: the even-weight code state obstructs every fixed-order local test

Source: the research draft
§9.16.5, proposition P9.4 (inventory row `P9.4`).

> **Proposition P9.4 (code-state obstruction).** Let
> `C = {x ∈ 𝔽₂^H : wt(x) even}` and `|ψ_C⟩ = |C|^{-1/2} ∑_{x ∈ C} |x⟩`.
> Then `G_u = C^⊥ = span{1^H}` (dimension `1`), but for every `k < H`,
> `C_k = 𝔽₂^H`: every `d` passes the local parity test of order `k`.

The file separates the statement into its algebraic content:

* `F2Vec H = Fin H → ZMod 2` (reused from `SupportStabilizer.lean`), the
  even-weight code `evenCode H = {x | ∑ h, x h = 0}` and its submodule form
  `evenCodeSubmodule H`;
* the all-ones vector `ones H` and the orthogonal complement
  `orth (evenCodeSubmodule H)` with respect to the standard `𝔽₂` dot product;
* `mem_orth_evenCode_iff_const`: a candidate `d` lies in `C^⊥` exactly when `d`
  is constant on its coordinates;
* `orth_evenCode_eq_span_ones : C^⊥ = span{1^H}`, `finrank_orth_evenCode`
  (`dim = 1`) and `orth_evenCode_eq_pair` (`C^⊥ = {0, 1^H}`, two elements);
* `LocalTest d k`, the local `k`-th order parity test restricted to
  `U ⊆ supp(d)`, and `localTest_all`: **every** `d` passes it, for **every** `k`;
* `localCandidates_eq_univ`: `C_k = 𝔽₂^H`; and the separation statement
  `exists_localTestPass_not_mem_orth`: for `H ≥ 2` there is a `d` passing all
  local tests but lying outside `C^⊥`.

The code state itself is `codeState H = fun x => if bitVec x ∈ C then 1 else 0`
(the normalization `1/√|C|` is irrelevant for the support); `support_codeState`
and `supportVec_codeState` identify its support with `C`, and
`zStabilizerSet_codeState` combines this with the support–stabilizer equivalence
of `L9.1` to identify the stabilizer set of `|ψ_C⟩` with `C^⊥`.

Scope. This file proves the algebraic obstruction only. It does **not** claim
hardness, does not show that the even-code state is cut-induced by a depth-2
`CZ`+`1q` circuit, and does not formalize the numerical enumeration `E4` of the
source. See `README.md`, phase 2bi, for the exact boundary.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped Classical

noncomputable section

/-! ## 1. The all-ones vector and the even-weight code -/

/-- The all-ones vector `1^H` in `𝔽₂^H`. -/
def ones (H : ℕ) : F2Vec H := fun _ => 1

@[simp]
lemma ones_apply {H : ℕ} (h : Fin H) : ones H h = 1 := rfl

/-- The even-weight code `C = {x ∈ 𝔽₂^H : ∑ h, x h = 0}` over `𝔽₂`
(i.e. the Hamming weight of `x` is even). -/
def evenCode (H : ℕ) : Set (F2Vec H) := {x | ∑ h, x h = 0}

@[simp]
lemma mem_evenCode_iff {H : ℕ} {x : F2Vec H} :
    x ∈ evenCode H ↔ ∑ h, x h = 0 := Iff.rfl

lemma zero_mem_evenCode (H : ℕ) : (0 : F2Vec H) ∈ evenCode H := by
  simp [evenCode]

lemma evenCode_add {H : ℕ} {x y : F2Vec H}
    (hx : x ∈ evenCode H) (hy : y ∈ evenCode H) : x + y ∈ evenCode H := by
  have hx' : ∑ h, x h = 0 := hx
  have hy' : ∑ h, y h = 0 := hy
  simp only [mem_evenCode_iff, Pi.add_apply, Finset.sum_add_distrib, hx', hy']
  simp

lemma evenCode_neg {H : ℕ} {x : F2Vec H} (hx : x ∈ evenCode H) : -x ∈ evenCode H := by
  simp only [mem_evenCode_iff, Pi.neg_apply] at hx ⊢
  rw [Finset.sum_neg_distrib, hx, neg_zero]

/-- The even-weight code as a submodule of `𝔽₂^H`. -/
def evenCodeSubmodule (H : ℕ) : Submodule (ZMod 2) (F2Vec H) where
  carrier := evenCode H
  zero_mem' := zero_mem_evenCode H
  add_mem' := evenCode_add
  smul_mem' := by
    intro c x hx
    simp only [mem_evenCode_iff, Pi.smul_apply, smul_eq_mul] at hx ⊢
    rw [← Finset.mul_sum, hx, mul_zero]

@[simp]
lemma mem_evenCodeSubmodule {H : ℕ} {x : F2Vec H} :
    x ∈ evenCodeSubmodule H ↔ ∑ h, x h = 0 := Iff.rfl

/-- The even code as a finite set of vectors (`Finset.univ.filter`). -/
def evenCodeFinset (H : ℕ) : Finset (F2Vec H) :=
  Finset.univ.filter (fun x => x ∈ evenCode H)

@[simp]
lemma mem_evenCodeFinset {H : ℕ} {x : F2Vec H} :
    x ∈ evenCodeFinset H ↔ x ∈ evenCode H := by
  simp [evenCodeFinset]

/-! ## 2. The `𝔽₂`-support of a candidate `d` -/

/-- The `𝔽₂`-support of a candidate vector `d : F2Vec H`: the coordinates where
`d` does not vanish. This is the `supp(d)` of the local parity test. -/
def supportF2 {H : ℕ} (d : F2Vec H) : Finset (Fin H) :=
  Finset.univ.filter (fun h => d h ≠ 0)

@[simp]
lemma mem_supportF2 {H : ℕ} {d : F2Vec H} {h : Fin H} :
    h ∈ supportF2 d ↔ d h ≠ 0 := by
  simp [supportF2]

/-- The all-ones vector has full support (also when `H = 0`, vacuously). -/
lemma supportF2_ones (H : ℕ) : supportF2 (ones H) = Finset.univ := by
  ext h
  simp [ones]

/-! ## 3. The orthogonal complement of the even code -/

/-- A vector is *constant* when all its coordinates agree. -/
def IsConstant {H : ℕ} (d : F2Vec H) : Prop := ∀ i j : Fin H, d i = d j

lemma isConstant_zero (H : ℕ) : IsConstant (0 : F2Vec H) := fun _ _ => rfl

lemma isConstant_ones (H : ℕ) : IsConstant (ones H) := fun _ _ => rfl

/-- Every constant `𝔽₂`-vector is a scalar multiple of `1^H`. -/
lemma eq_smul_ones_of_isConstant {H : ℕ} {d : F2Vec H} (hd : IsConstant d) :
    ∃ c : ZMod 2, c • ones H = d := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · exact ⟨0, by funext i; exact i.elim0⟩
  · refine ⟨d ⟨0, hH⟩, ?_⟩
    funext i
    show d ⟨0, hH⟩ * ones H i = d i
    rw [ones_apply, mul_one]
    exact (hd i ⟨0, hH⟩).symm

/-- A constant vector pairs to zero with every even-weight vector. -/
lemma dot_eq_zero_of_isConstant {H : ℕ} {d : F2Vec H} (hd : IsConstant d)
    {w : F2Vec H} (hw : w ∈ evenCode H) : dot d w = 0 := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp [dot]
  · have hdot : dot d w = d ⟨0, hH⟩ * ∑ h, w h := by
      calc
        dot d w = ∑ h, d h * w h := rfl
        _ = ∑ h, d ⟨0, hH⟩ * w h := by
          refine Finset.sum_congr rfl (fun h _ => ?_)
          rw [hd h ⟨0, hH⟩]
        _ = d ⟨0, hH⟩ * ∑ h, w h := by
          rw [Finset.mul_sum]
    rw [hdot, mem_evenCode_iff.mp hw, mul_zero]

/-- A unit coordinate vector has total `𝔽₂`-weight `1`. -/
lemma sum_pi_single_one {H : ℕ} (i : Fin H) :
    ∑ h, (Pi.single i (1 : ZMod 2) : F2Vec H) h = 1 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [show j ≠ i from hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- In `𝔽₂`, subtraction is addition on scalars as well. -/
lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  have hneg : ∀ x : ZMod 2, -x = x := by
    intro x
    rcases zmod2_eq_zero_or_one x with h | h <;> rw [h] <;> decide
  rw [sub_eq_add_neg, hneg]

/-- The dot product of `d` with a unit coordinate vector is `d i`. -/
lemma dot_pi_single_one {H : ℕ} (d : F2Vec H) (i : Fin H) :
    dot d (Pi.single i (1 : ZMod 2) : F2Vec H) = d i := by
  simp [dot, Pi.single_apply]

/-- The sum of two distinct unit coordinate vectors lies in the even code. -/
lemma pi_single_add_mem_evenCode {H : ℕ} {i j : Fin H} (_hij : i ≠ j) :
    (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2) : F2Vec H) ∈ evenCode H := by
  rw [mem_evenCode_iff]
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_pi_single_one]
  decide

/-- **`C^⊥` is exactly the set of constant vectors.** A candidate `d` pairs to
zero with every even-weight vector precisely when all its coordinates agree.
This is the linear-algebra core of P9.4. -/
theorem mem_orth_evenCode_iff_const {H : ℕ} (d : F2Vec H) :
    d ∈ orth (evenCodeSubmodule H) ↔ IsConstant d := by
  constructor
  · intro hd i j
    by_cases hij : i = j
    · rw [hij]
    · rw [mem_orth] at hd
      have hw : (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2) : F2Vec H) ∈
          evenCodeSubmodule H := pi_single_add_mem_evenCode hij
      have hdot : dot d (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) = 0 :=
        hd _ hw
      rw [dot_add_right, dot_pi_single_one, dot_pi_single_one] at hdot
      have hsub : d i - d j = 0 := by
        rw [zmod2_sub_eq_add]
        exact hdot
      exact sub_eq_zero.mp hsub
  · intro hd w hw
    exact dot_eq_zero_of_isConstant hd hw

/-- `1^H` lies in `C^⊥`: it pairs to zero with every even-weight vector. -/
theorem ones_mem_orth (H : ℕ) : ones H ∈ orth (evenCodeSubmodule H) := by
  rw [mem_orth_evenCode_iff_const]
  exact isConstant_ones H

/-- **`G = C^⊥ = span{1^H}`** for the even-weight code. -/
theorem orth_evenCode_eq_span_ones (H : ℕ) :
    orth (evenCodeSubmodule H) = Submodule.span (ZMod 2) ({ones H} : Set (F2Vec H)) := by
  apply le_antisymm
  · intro d hd
    obtain ⟨c, hc⟩ := eq_smul_ones_of_isConstant
      ((mem_orth_evenCode_iff_const d).mp hd)
    rw [← hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]
    intro d hd
    rw [Set.mem_singleton_iff] at hd
    subst hd
    exact ones_mem_orth H

/-- `0 ≠ 1^H` on a nonempty register. -/
theorem zero_ne_ones {H : ℕ} (hH : 0 < H) : (0 : F2Vec H) ≠ ones H := by
  intro h
  have hcoord := congrFun h ⟨0, hH⟩
  simp [ones] at hcoord

/-- **The dimension of `G` is `1`** on a nonempty register. -/
theorem finrank_orth_evenCode {H : ℕ} (hH : 0 < H) :
    Module.finrank (ZMod 2) (orth (evenCodeSubmodule H)) = 1 := by
  rw [orth_evenCode_eq_span_ones]
  refine finrank_span_singleton ?_
  exact fun h => zero_ne_ones hH h.symm

/-- **`G` has exactly two elements**, `0` and `1^H`. -/
theorem orth_evenCode_eq_pair (H : ℕ) :
    (orth (evenCodeSubmodule H) : Set (F2Vec H)) = {0, ones H} := by
  rw [orth_evenCode_eq_span_ones]
  ext d
  change d ∈ (ZMod 2) ∙ ones H ↔ d ∈ ({0, ones H} : Set (F2Vec H))
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · left
      rw [zero_smul] at hc
      exact hc.symm
    · right
      rw [one_smul] at hc
      exact hc.symm
  · intro hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with hd | hd
    · exact ⟨0, by rw [hd, zero_smul]⟩
    · exact ⟨1, by rw [hd, one_smul]⟩

/-- The cardinality form of `orth_evenCode_eq_pair`. -/
theorem ncard_orth_evenCode {H : ℕ} (hH : 0 < H) :
    (orth (evenCodeSubmodule H) : Set (F2Vec H)).ncard = 2 := by
  rw [orth_evenCode_eq_pair]
  exact Set.ncard_pair (zero_ne_ones hH)

/-! ## 4. The local `k`-th order parity test -/

/-- The local `k`-th order parity test of P9.4 for a candidate `d`: for every
`U ⊆ supp(d)` of size at most `k`, any two code words `x, y` that agree outside
`U` have the same parity on `U`. -/
def LocalTest {H : ℕ} (d : F2Vec H) (k : ℕ) : Prop :=
  ∀ U : Finset (Fin H), U ⊆ supportF2 d → U.card ≤ k →
    ∀ x y : F2Vec H, x ∈ evenCode H → y ∈ evenCode H →
      (∀ h, h ∉ U → x h = y h) → (∑ h ∈ U, x h) = (∑ h ∈ U, y h)

/-- **Every candidate passes every local parity test.** The hypothesis
`U ⊆ supp(d)` is not needed: it suffices that `x` and `y` are even-weight and
agree outside `U`, because then `x - y` is an even-weight vector supported
inside `U`. -/
theorem localTest_all {H : ℕ} (d : F2Vec H) (k : ℕ) : LocalTest d k := by
  intro U _ _ x y hx hy hagree
  have hx' : ∑ h, x h = 0 := hx
  have hy' : ∑ h, y h = 0 := hy
  have hsub : x - y ∈ evenCode H := by
    rw [mem_evenCode_iff]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hx', hy', sub_self]
  have hsub_eq : ∑ h ∈ U, (x - y) h = ∑ h, (x - y) h := by
    refine Finset.sum_subset (Finset.subset_univ U) ?_
    intro h _ hhU
    rw [Pi.sub_apply, hagree h hhU, sub_self]
  have hzero : ∑ h ∈ U, (x - y) h = 0 := by
    rw [hsub_eq, mem_evenCode_iff.mp hsub]
  have hzero' : (∑ h ∈ U, x h) - (∑ h ∈ U, y h) = 0 := by
    simpa only [Pi.sub_apply, Finset.sum_sub_distrib] using hzero
  exact sub_eq_zero.mp hzero'

/-- `C_k`, the set of candidates passing all local parity tests of order `k`. -/
def localCandidates (H : ℕ) (k : ℕ) : Set (F2Vec H) := {d | LocalTest d k}

/-- **`C_k = 𝔽₂^H`**: all candidates pass the order-`k` local test. -/
theorem localCandidates_eq_univ (H : ℕ) (k : ℕ) :
    localCandidates H k = Set.univ := by
  ext d
  exact ⟨fun _ => Set.mem_univ d, fun _ => localTest_all d k⟩

/-- The set of candidates passing **all** local tests of every order. -/
def PassesAllLocalTests (H : ℕ) : Set (F2Vec H) := {d | ∀ k : ℕ, LocalTest d k}

/-- **All candidates pass all local tests**, at every order. -/
theorem passesAllLocalTests_eq_univ (H : ℕ) :
    PassesAllLocalTests H = Set.univ := by
  ext d
  exact ⟨fun _ => Set.mem_univ d, fun _ k => localTest_all d k⟩

/-- **The local test cannot compute `G`.** For `H ≥ 2` there is a candidate `d`
that passes every local parity test of every order but is not in `C^⊥`. -/
theorem exists_localTestPass_not_mem_orth {H : ℕ} (hH : 2 ≤ H) :
    ∃ d : F2Vec H, (∀ k : ℕ, LocalTest d k) ∧
      d ∉ orth (evenCodeSubmodule H) := by
  let i : Fin H := ⟨0, by omega⟩
  let j : Fin H := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hv : (i : ℕ) = (j : ℕ) := congrArg Fin.val h
    simp [i, j] at hv
  refine ⟨Pi.single i (1 : ZMod 2), fun k => localTest_all _ k, ?_⟩
  intro hd
  have hconst : IsConstant (Pi.single i (1 : ZMod 2) : F2Vec H) :=
    (mem_orth_evenCode_iff_const _).mp hd
  have hcoord := hconst i j
  have hi : (Pi.single i (1 : ZMod 2) : F2Vec H) i = 1 := by
    simp
  have hj : (Pi.single i (1 : ZMod 2) : F2Vec H) j = 0 := by
    simp [show j ≠ i from fun h => hij h.symm]
  rw [hi, hj] at hcoord
  exact zero_ne_one hcoord.symm

/-! ## 5. The code state and its stabilizer set -/

/-- The code state on the even-weight code, uniform on `C` and zero elsewhere.
The normalization `1/√|C|` is irrelevant for the support, so we use `1`. -/
def codeState (H : ℕ) : State H :=
  fun x => if bitVec x ∈ evenCode H then (1 : ℂ) else 0

lemma support_codeState (H : ℕ) :
    support (codeState H) =
      Finset.univ.filter (fun x : BitString H => bitVec x ∈ evenCode H) := by
  ext x
  simp [support, codeState]

/-- Every `𝔽₂`-vector is the image of a bit string under `bitVec`. -/
lemma bitVec_surjective (H : ℕ) : Function.Surjective (bitVec (H := H)) := by
  intro a
  refine ⟨fun i => a i = 1, ?_⟩
  funext i
  simp only [bitVec]
  rcases zmod2_eq_zero_or_one (a i) with h | h <;> simp [h]

lemma mem_supportVec_codeState {H : ℕ} {a : F2Vec H} :
    a ∈ supportVec (codeState H) ↔ a ∈ evenCode H := by
  rw [mem_supportVec]
  constructor
  · rintro ⟨x, hbit, hne⟩
    rw [← hbit]
    by_contra hc
    simp [codeState, hc] at hne
  · intro ha
    obtain ⟨x, rfl⟩ := bitVec_surjective H a
    exact ⟨x, rfl, by simp [codeState, ha]⟩

/-- The support of the code state is the even code. -/
lemma supportVec_codeState (H : ℕ) :
    supportVec (codeState H) = evenCodeFinset H := by
  ext a
  rw [mem_supportVec_codeState, mem_evenCodeFinset]

/-- The difference span of the even code is the code itself, because the code is
a submodule and `0 ∈ C`. -/
theorem diffSpan_evenCodeFinset (H : ℕ) :
    diffSpan (evenCodeFinset H) = evenCodeSubmodule H := by
  apply le_antisymm
  · rw [diffSpan, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    have hx' : x ∈ evenCodeSubmodule H := by simpa using hx
    have hy' : y ∈ evenCodeSubmodule H := by simpa using hy
    exact Submodule.sub_mem (evenCodeSubmodule H) hx' hy'
  · intro z hz
    have hzC : z ∈ evenCode H := hz
    have hzF : z ∈ evenCodeFinset H := by simpa using hzC
    have h0 : (0 : F2Vec H) ∈ evenCodeFinset H := by simp
    have hmem : z - 0 ∈ diffSpan (evenCodeFinset H) :=
      Submodule.subset_span ⟨z, hzF, 0, h0, rfl⟩
    simpa using hmem

/-- **`G_u` of the code state is `C^⊥`**. The support–stabilizer equivalence of
`L9.1` (`zStabilizerSet_eq_orth_diffSpan`) and the fact that `diffSpan C = C`
identify the stabilizer set of `|ψ_C⟩` with the orthogonal complement of the
even code. -/
theorem zStabilizerSet_codeState (H : ℕ) :
    {d : F2Vec H | ZStabilizes d (codeState H)} =
      (orth (evenCodeSubmodule H) : Set (F2Vec H)) := by
  rw [zStabilizerSet_eq_orth_diffSpan, supportVec_codeState, diffSpan_evenCodeFinset]

/-- The stabilizer set of the code state has two elements on a nonempty
register: `0` and `1^H`. -/
theorem ncard_zStabilizerSet_codeState {H : ℕ} (hH : 0 < H) :
    {d : F2Vec H | ZStabilizes d (codeState H)}.ncard = 2 := by
  rw [zStabilizerSet_codeState]
  exact ncard_orth_evenCode hH

/-! ## 6. Sanity checks for small registers -/

/-- On two coordinates `G` has two elements. -/
example : (orth (evenCodeSubmodule 2) : Set (F2Vec 2)).ncard = 2 :=
  ncard_orth_evenCode (by norm_num)

/-- On four coordinates `G` still has only two elements. -/
example : (orth (evenCodeSubmodule 4) : Set (F2Vec 4)).ncard = 2 :=
  ncard_orth_evenCode (by norm_num)

/-- On two coordinates the order-`1` candidate set is everything. -/
example : localCandidates 2 1 = Set.univ := localCandidates_eq_univ 2 1

/-- On four coordinates even the order-`3` candidate set is everything, while
`G` has two elements: the local test does not shrink to `G`. -/
example : localCandidates 4 3 = Set.univ := localCandidates_eq_univ 4 3

/-- On two coordinates a single-coordinate candidate passes all local tests but
is not stabilizing. -/
example : ∃ d : F2Vec 2, (∀ k : ℕ, LocalTest d k) ∧
    d ∉ orth (evenCodeSubmodule 2) :=
  exists_localTestPass_not_mem_orth (by norm_num)

end

end QuantumComplexityTheory.Shallow2DBoundary
