import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Max
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.CMI

/-!

# shallow-2d formalization: the classical Shannon entropy and the `δ_*` functional

the research draft §1.1 defines `δ_*` from
the **classical output distribution** `p x = |ψ x|²` and the **classical Shannon
entropy**:

```
δ_*(l) = max { I_p(A : C | B) : A, B, C ⊆ [n] pairwise disjoint,
                                    dist_inf(A, C) ≥ l },
I_p(A : C | B) = H(AB) + H(BC) − H(B) − H(ABC),
```

where `H` is the Shannon entropy of the marginal of `p` (in nats) and `dist_inf` is
the minimum pairwise distance of two subsets in a graph metric (Chebyshev distance on
a `W × H` grid, recorded here as an arbitrary `Fin n → Fin n → ℕ`). This is **not**
the quantum/entanglement CMI of `CMI.lean` and it is not Napp's cover tripartition:
`A, B, C` need not cover `[n]`, and when they do, `H(ABC)` is the entropy `H(p)` of
the whole distribution, **not** zero. That contrast is recorded as
`regionEntropy_univ`.

This file supplies:

* `Prob n`, `shannonEntropy p = -∑ x, p x * log (p x)` and its `Real.negMulLog` form
  `shannonEntropy_eq_sum_negMulLog`;
* `shannonEntropy_nonneg`, nonnegativity for a probability distribution (the only
  inputs are `0 ≤ p x` and `∑ x, p x = 1`);
* `marginal p S`, the marginal of `p` on the sites `S` obtained by summing over the
  complement through `glueBits` (the same cut gluing as `rho`), and
  `regionEntropy p S = shannonEntropy (marginal p S)`, i.e. the `H(S)` of the formula;
* `regionEntropy_univ : H(univ) = shannonEntropy p`, the "`H(ABC) = H(p)`" remark;
* `classicalCMI p A B C` with the algebraic identities `classicalCMI_symm`,
  `classicalCMI_empty_left`, `classicalCMI_empty_right` and the arithmetic vanishing
  lemma `classicalCMI_eq_zero_of_regionEntropy_eq_sum` (when every `H(S)` is the sum
  of site terms `h`, the CMI on a pairwise-disjoint triple vanishes);
* `distInf`, `IsDeltaCandidate`, `candidates` and `deltaStar`, the last as the maximum
  of `classicalCMI` over the candidate triples, with the empty-candidate convention
  `deltaStar = 0`;
* the bounds `deltaStar_le_of_forall_le`, `deltaStar_nonneg_of_forall_nonneg`,
  `deltaStar_eq_zero_of_forall_zero`, `deltaStar_eq_zero_of_empty_candidates`, and the
  special case `deltaStar_nonneg_zero` (`l = 0`);
* the product-distribution section: `productProb q`, the `Real.negMulLog` product
  expansion `negMulLog_prod`, the entropy additivity `shannonEntropy_pi`, the marginal
  formula `marginal_productProb`, the region entropy `regionEntropy_productProb`,
  `classicalCMI_product`, and the two `δ_*` statements `deltaStar_product_eq_zero` and
  `deltaStar_product_nonneg`.

Scope. Everything proved here is either a definition, an algebraic rearrangement, or
an elementary inequality for a single probability distribution. The file does **not**
prove the classical strong subadditivity of the Shannon entropy
`0 ≤ classicalCMI p A B C`, so the unconditional nonnegativity of `δ_*` for `l ≥ 1`
is not available; what is proved is the conditional form
`deltaStar_nonneg_of_forall_nonneg`, the unconditional `l = 0` case
`deltaStar_nonneg_zero`, and the product-distribution case
`deltaStar_product_nonneg`. This gap is listed in the directory README. Nothing here
touches an inventory row and nothing here claims `P9.78` or the shallow-2d problem as a
whole.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### 1. Classical distributions and the Shannon entropy -/

/-- **A classical distribution on `n`-bit strings.** No positivity or normalization
is built into the type: the theorems below state the hypotheses they need
(`0 ≤ p x`, `∑ x, p x = 1`), exactly as `Density.lean` leaves `State n` without a
normalization predicate. -/
abbrev Prob (n : ℕ) := BitString n → ℝ

/-- **The Shannon entropy** (in nats) of a finite distribution
`p : α → ℝ`: `H(p) = -∑ x, p x * log (p x)`. Mathlib's `Real.log 0 = 0` makes the
usual `0 * log 0 = 0` convention automatic. -/
def shannonEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  -∑ x, p x * Real.log (p x)

/-- **The entropy as a sum of `Real.negMulLog`.** `Real.negMulLog x = -x * log x`
with `Real.negMulLog 0 = 0`; this is the form used for the nonnegativity bound. -/
theorem shannonEntropy_eq_sum_negMulLog {α : Type*} [Fintype α] (p : α → ℝ) :
    shannonEntropy p = ∑ x, Real.negMulLog (p x) := by
  rw [shannonEntropy, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun x _ => by simp [Real.negMulLog])

/-- **The Shannon entropy of a probability distribution is nonnegative.** Every
`p x` lies in `[0, 1]` (nonnegative, and at most the total mass `∑ p = 1`), where
`Real.negMulLog` is nonnegative. -/
theorem shannonEntropy_nonneg {α : Type*} [Fintype α] (p : α → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) : 0 ≤ shannonEntropy p := by
  rw [shannonEntropy_eq_sum_negMulLog]
  have hne : Nonempty α := by
    rcases isEmpty_or_nonempty α with h | h
    · exfalso
      have hzero : (∑ x : α, p x) = 0 := by
        rw [Finset.univ_eq_empty, Finset.sum_empty]
      rw [hsum] at hzero
      exact one_ne_zero hzero
    · exact h
  refine Finset.sum_nonneg (fun x _ => ?_)
  refine Real.negMulLog_nonneg (hp x) ?_
  calc p x ≤ ∑ y, p y :=
        Finset.single_le_sum (f := p) (fun y _ => hp y) (Finset.mem_univ x)
    _ = 1 := hsum

/-! ### 2. Marginals and the region entropies `H(S)` -/

/-- **The marginal of `p` on the sites `S`**: the distribution on the assignments to
`S` obtained by summing over the assignments to the complement. The gluing
`glueBits S a c` is the one already used for the cut matrix and for `rho`. -/
def marginal {n : ℕ} (p : Prob n) (S : Finset (Fin n)) : (↥S → Bool) → ℝ :=
  fun a => ∑ c : ComplAssign S, p (glueBits S a c)

/-- **The entropy `H(S)` of the marginal on `S`.** This is the `H` appearing in
`I_p(A : C | B) = H(AB) + H(BC) - H(B) - H(ABC)`. -/
def regionEntropy {n : ℕ} (p : Prob n) (S : Finset (Fin n)) : ℝ :=
  shannonEntropy (marginal p S)

/-- **The marginal has the same total mass as `p`.** Summing the marginal over the
assignments to `S` and then summing the marginal's defining sums over the complement
is the same as summing `p` over all `n`-bit strings; the reindexing is the bijection
`cutSplitEquiv S` given by `glueBits`. -/
theorem sum_marginal {n : ℕ} (p : Prob n) (S : Finset (Fin n)) :
    ∑ a : ↥S → Bool, marginal p S a = ∑ x : BitString n, p x := by
  classical
  unfold marginal
  rw [← Fintype.sum_prod_type
    (f := fun q : (↥S → Bool) × ComplAssign S => p (glueBits S q.1 q.2))]
  exact Fintype.sum_equiv (cutSplitEquiv S) _ _ (fun q => by obtain ⟨a, c⟩ := q; rfl)

/-- **The marginal of a nonnegative distribution is nonnegative.** -/
theorem marginal_nonneg {n : ℕ} (p : Prob n) (hp : ∀ x, 0 ≤ p x)
    (S : Finset (Fin n)) (a : ↥S → Bool) : 0 ≤ marginal p S a :=
  Finset.sum_nonneg (fun c _ => hp (glueBits S a c))

/-- **The region entropy `H(S)` is nonnegative** for a probability distribution. The
marginal inherits nonnegativity (`marginal_nonneg`) and total mass one
(`sum_marginal`), so `shannonEntropy_nonneg` applies to it. -/
theorem regionEntropy_nonneg {n : ℕ} (p : Prob n) (hp : ∀ x, 0 ≤ p x)
    (hsum : ∑ x : BitString n, p x = 1) (S : Finset (Fin n)) :
    0 ≤ regionEntropy p S := by
  unfold regionEntropy
  refine shannonEntropy_nonneg (marginal p S) (marginal_nonneg p hp S) ?_
  rw [sum_marginal, hsum]

/-- **Reindexing along a bijection does not change the Shannon entropy.** -/
theorem shannonEntropy_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (p : β → ℝ) : shannonEntropy (fun a => p (e a)) = shannonEntropy p := by
  unfold shannonEntropy
  exact congrArg Neg.neg (Fintype.sum_equiv e (fun a => p (e a) * Real.log (p (e a)))
    (fun b => p b * Real.log (p b)) (fun a => rfl))

/-- The canonical bijection between the assignments on `Finset.univ` and the full
`n`-bit strings. -/
def univBitStringEquiv (n : ℕ) :
    (↥(Finset.univ : Finset (Fin n)) → Bool) ≃ BitString n where
  toFun a := fun q => a ⟨q, Finset.mem_univ q⟩
  invFun x := fun q => x q.1
  left_inv a := by
    funext q
    exact congrArg a (Subtype.ext rfl)
  right_inv x := by
    funext q
    rfl

/-- **The marginal on all sites is the distribution itself.** The complement of
`Finset.univ` is an empty index set, so the defining sum has a single term on the
unique (empty) assignment, and `glueBits univ a c = a`. -/
theorem marginal_univ {n : ℕ} (p : Prob n)
    (a : ↥(Finset.univ : Finset (Fin n)) → Bool) :
    marginal p (Finset.univ : Finset (Fin n)) a = p (univBitStringEquiv n a) := by
  classical
  unfold marginal
  have h : ∀ c : ComplAssign (Finset.univ : Finset (Fin n)),
      p (glueBits (Finset.univ : Finset (Fin n)) a c) = p (univBitStringEquiv n a) := by
    intro c
    have hg : glueBits (Finset.univ : Finset (Fin n)) a c = univBitStringEquiv n a := by
      funext q
      simp [glueBits, univBitStringEquiv]
    rw [hg]
  calc ∑ c : ComplAssign (Finset.univ : Finset (Fin n)),
        p (glueBits (Finset.univ : Finset (Fin n)) a c)
      = ∑ _c : ComplAssign (Finset.univ : Finset (Fin n)), p (univBitStringEquiv n a) :=
        Finset.sum_congr rfl (fun c _ => h c)
    _ = p (univBitStringEquiv n a) := by
        rw [Finset.sum_const, Finset.card_univ]
        rw [Fintype.card_eq_one_iff.mpr
          ⟨complUnivDefault, fun c => complAssign_univ_subsingleton.elim c _⟩]
        simp

/-- **`H(ABC) = H(p)` when `A ∪ B ∪ C = [n]`.** This is the contrast recorded in
`DELTA-DECAY-P13.md` §1.1: for a **partial** tripartition whose regions cover all
sites, the last term of the CMI is the full Shannon entropy of `p` and **not** zero
(the quantum pure-state computation of `CMI.lean` does give zero there, which is why
the two quantities must not be conflated). -/
theorem regionEntropy_univ {n : ℕ} (p : Prob n) :
    regionEntropy p (Finset.univ : Finset (Fin n)) = shannonEntropy p := by
  have hmarg : marginal p (Finset.univ : Finset (Fin n))
      = fun a => p (univBitStringEquiv n a) := funext (fun a => marginal_univ p a)
  unfold regionEntropy
  rw [hmarg]
  exact shannonEntropy_equiv (univBitStringEquiv n) p

/-! ### 3. The classical conditional mutual information -/

/-- **The classical conditional mutual information of a triple** `A | B | C`:

`I_p(A : C | B) = H(A ∪ B) + H(B ∪ C) - H(B) - H(A ∪ B ∪ C)`

with `H(S) = regionEntropy p S` the Shannon entropy of the marginal on `S`.

As with the quantum `cmi` of `CMI.lean`, no disjointness or covering assumption is
built into the definition; the candidate triples of `δ_*` add pairwise disjointness
and the distance constraint separately. -/
def classicalCMI {n : ℕ} (p : Prob n) (A B C : Finset (Fin n)) : ℝ :=
  regionEntropy p (A ∪ B) + regionEntropy p (B ∪ C) - regionEntropy p B -
    regionEntropy p (A ∪ B ∪ C)

/-- **Symmetry in the two outer slots**: `I_p(A : C | B) = I_p(C : A | B)`. Only
`Finset` reassociation is involved; no property of the entropy is used. -/
theorem classicalCMI_symm {n : ℕ} (p : Prob n) (A B C : Finset (Fin n)) :
    classicalCMI p A B C = classicalCMI p C B A := by
  unfold classicalCMI
  have hAB : A ∪ B = B ∪ A := Finset.union_comm A B
  have hBC : B ∪ C = C ∪ B := Finset.union_comm B C
  have hABC : A ∪ B ∪ C = C ∪ B ∪ A := by
    rw [Finset.union_comm (A ∪ B) C, Finset.union_comm A B, Finset.union_assoc]
  rw [hABC, hAB, hBC]
  ring

/-- **A trivial right slot**: `I_p(A : ∅ | B) = 0`, algebraically. -/
theorem classicalCMI_empty_right {n : ℕ} (p : Prob n) (A B : Finset (Fin n)) :
    classicalCMI p A B ∅ = 0 := by
  unfold classicalCMI
  simp only [Finset.union_empty]
  ring

/-- **A trivial left slot**: `I_p(∅ : C | B) = 0`, algebraically. -/
theorem classicalCMI_empty_left {n : ℕ} (p : Prob n) (B C : Finset (Fin n)) :
    classicalCMI p ∅ B C = 0 := by
  unfold classicalCMI
  simp only [Finset.empty_union]
  ring

/-- **The CMI vanishes whenever every region entropy is a sum of site terms.**
If there is `h : Fin n → ℝ` with `H(S) = ∑ i ∈ S, h i` for every `S`, then for a
pairwise-disjoint triple `A, B, C` the four entropies telescope:

`(hA + hB) + (hB + hC) - hB - (hA + hB + hC) = 0`.

This is the arithmetic core of "the CMI of a product distribution is zero"; the
missing analytic input (that a product distribution does have such site entropies) is
listed in the README. Note that only `A ∩ C = ∅` is really used, but pairwise
disjointness is the hypothesis available for the `δ_*` candidates. -/
theorem classicalCMI_eq_zero_of_regionEntropy_eq_sum {n : ℕ} (p : Prob n)
    (h : Fin n → ℝ) (hH : ∀ S : Finset (Fin n), regionEntropy p S = ∑ i ∈ S, h i)
    {A B C : Finset (Fin n)} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) : classicalCMI p A B C = 0 := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  rw [classicalCMI, hH, hH, hH, hH, Finset.sum_union hABC]
  rw [Finset.sum_union hAB]
  rw [Finset.sum_union hBC]
  ring

/-! ### 4. The candidate triples and `δ_*` -/

/-- **The minimum pairwise distance of two subsets.** For `A, C ⊆ [n]` and a
symmetric distance `dist` on the sites, `distInf dist A C` is the minimum of `dist a c`
over `a ∈ A`, `c ∈ C`. When either set is empty the minimum is declared `0`, so that
for `l ≥ 1` such a pair never satisfies `l ≤ distInf dist A C` (which is the intended
reading of `dist_inf(A, C) ≥ l`: with a genuine distance, `l = 1` forces `A` and `C`
to be disjoint). -/
def distInf {n : ℕ} (dist : Fin n → Fin n → ℕ) (A C : Finset (Fin n)) : ℕ :=
  if h : (A.product C).Nonempty then
    (((A.product C).image (fun q : Fin n × Fin n => dist q.1 q.2)).min'
      (h.image (fun q : Fin n × Fin n => dist q.1 q.2)))
  else 0

/-- **A basic bound for `distInf`**: the minimum distance is at most the distance of
any pair `a ∈ A`, `c ∈ C`. -/
theorem distInf_le {n : ℕ} (dist : Fin n → Fin n → ℕ) {A C : Finset (Fin n)}
    {a c : Fin n} (ha : a ∈ A) (hc : c ∈ C) : distInf dist A C ≤ dist a c := by
  have hne : (A.product C).Nonempty := ⟨(a, c), Finset.mem_product.mpr ⟨ha, hc⟩⟩
  unfold distInf
  rw [dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨(a, c), Finset.mem_product.mpr ⟨ha, hc⟩, rfl⟩)

/-- **`distInf` with an empty side is zero**, matching the definition. -/
theorem distInf_empty_right {n : ℕ} (dist : Fin n → Fin n → ℕ) (A : Finset (Fin n)) :
    distInf dist A ∅ = 0 := by
  unfold distInf
  rw [dite_eq_right]
  simp

/-- **`distInf` with an empty side is zero**, matching the definition. -/
theorem distInf_empty_left {n : ℕ} (dist : Fin n → Fin n → ℕ) (C : Finset (Fin n)) :
    distInf dist ∅ C = 0 := by
  unfold distInf
  rw [dite_eq_right]
  simp

/-- **A candidate triple of the `δ_*` maximization**: `A`, `B`, `C` are pairwise
disjoint and the minimum distance between `A` and `C` is at least `l`. The regions are
**not** required to cover `[n]`. -/
def IsDeltaCandidate {n : ℕ} (dist : Fin n → Fin n → ℕ) (l : ℕ)
    (A B C : Finset (Fin n)) : Prop :=
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ l ≤ distInf dist A C

/-- **The finite set of candidate triples.** `Finset (Fin n)` is finite, so the
triples `(A, B, C)` can be enumerated by filtering `Finset.univ` with the decidable
predicate `IsDeltaCandidate`. -/
def candidates (n : ℕ) (dist : Fin n → Fin n → ℕ) (l : ℕ) :
    Finset (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :=
  Finset.univ.filter (fun q =>
    Disjoint q.1 q.2.1 ∧ Disjoint q.1 q.2.2 ∧ Disjoint q.2.1 q.2.2 ∧
      l ≤ distInf dist q.1 q.2.2)

/-- Membership in `candidates`, unfolded. -/
theorem mem_candidates {n : ℕ} (dist : Fin n → Fin n → ℕ) (l : ℕ)
    (q : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :
    q ∈ candidates n dist l ↔ IsDeltaCandidate dist l q.1 q.2.1 q.2.2 := by
  simp [candidates, IsDeltaCandidate]

/-- **The CMI value attached to a candidate triple.** -/
def candidateCMI {n : ℕ} (p : Prob n)
    (q : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) : ℝ :=
  classicalCMI p q.1 q.2.1 q.2.2

/-- **The values of the CMI over the candidate triples.** -/
def candidateValues {n : ℕ} (p : Prob n) (dist : Fin n → Fin n → ℕ) (l : ℕ) : Finset ℝ :=
  (candidates n dist l).image (candidateCMI p)

/-- **The `δ_*` functional** of `DELTA-DECAY-P13.md` §1.1:
the maximum of `I_p(A : C | B)` over the candidate triples, and `0` when there is no
candidate (e.g. when `l` exceeds the diameter of the geometry). -/
def deltaStar {n : ℕ} (p : Prob n) (dist : Fin n → Fin n → ℕ) (l : ℕ) : ℝ :=
  if h : (candidates n dist l).Nonempty then
    (candidateValues p dist l).max' (h.image (candidateCMI p))
  else 0

/-! ### 5. Elementary bounds on `δ_*` -/

/-- **`δ_*` is the maximum of the candidate values** when a candidate exists. -/
theorem deltaStar_eq_max' {n : ℕ} (p : Prob n) (dist : Fin n → Fin n → ℕ) (l : ℕ)
    (h : (candidates n dist l).Nonempty) :
    deltaStar p dist l = (candidateValues p dist l).max' (h.image (candidateCMI p)) := by
  unfold deltaStar
  split
  · next hne =>
    exact congrArg (fun hp : (candidateValues p dist l).Nonempty =>
      (candidateValues p dist l).max' hp) (Subsingleton.elim _ _)
  · next hne => exact absurd h hne

/-- **`δ_*` is zero when there is no candidate triple.** This is the `l` larger than
the diameter case of the source document. -/
theorem deltaStar_eq_zero_of_empty_candidates {n : ℕ} (p : Prob n)
    (dist : Fin n → Fin n → ℕ) (l : ℕ) (h : candidates n dist l = ∅) :
    deltaStar p dist l = 0 := by
  have hne : ¬ (candidates n dist l).Nonempty := by
    rw [h]
    exact Finset.not_nonempty_empty
  unfold deltaStar
  split
  · next hne' => exact absurd hne' hne
  · rfl

/-- **Every candidate value is at most `δ_*`.** -/
theorem le_deltaStar_of_mem {n : ℕ} (p : Prob n) (dist : Fin n → Fin n → ℕ) (l : ℕ)
    (q : Finset (Fin n) × Finset (Fin n) × Finset (Fin n))
    (hq : q ∈ candidates n dist l) :
    classicalCMI p q.1 q.2.1 q.2.2 ≤ deltaStar p dist l := by
  have hne : (candidates n dist l).Nonempty := ⟨q, hq⟩
  rw [deltaStar_eq_max' p dist l hne]
  exact Finset.le_max' (candidateValues p dist l) (candidateCMI p q)
    (Finset.mem_image_of_mem (candidateCMI p) hq)

/-- **A uniform bound on the candidate values bounds `δ_*`.** -/
theorem deltaStar_le_of_forall_le {n : ℕ} (p : Prob n)
    (dist : Fin n → Fin n → ℕ) (l : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ A B C : Finset (Fin n), IsDeltaCandidate dist l A B C →
      classicalCMI p A B C ≤ M) :
    deltaStar p dist l ≤ M := by
  unfold deltaStar
  split
  · next hne =>
    refine Finset.max'_le _ _ _ ?_
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact h q.1 q.2.1 q.2.2 ((mem_candidates dist l q).mp hq)
  · exact hM

/-- **A uniform nonnegativity hypothesis on the candidate values makes `δ_*`
nonnegative.** This is the form in which the classical strong subadditivity of the
Shannon entropy would be consumed; that inequality itself is not proved here. -/
theorem deltaStar_nonneg_of_forall_nonneg {n : ℕ} (p : Prob n)
    (dist : Fin n → Fin n → ℕ) (l : ℕ)
    (h : ∀ A B C : Finset (Fin n), IsDeltaCandidate dist l A B C →
      0 ≤ classicalCMI p A B C) :
    0 ≤ deltaStar p dist l := by
  unfold deltaStar
  split
  · next hne =>
    obtain ⟨q, hq⟩ := hne
    refine (h q.1 q.2.1 q.2.2 ((mem_candidates dist l q).mp hq)).trans ?_
    exact Finset.le_max' (candidateValues p dist l) (candidateCMI p q)
      (Finset.mem_image_of_mem (candidateCMI p) hq)
  · exact le_refl 0

/-- **`δ_*` vanishes when all candidate values vanish.** This is the form that a
product distribution would instantiate (see the README for the missing product
entropy additivity). -/
theorem deltaStar_eq_zero_of_forall_zero {n : ℕ} (p : Prob n)
    (dist : Fin n → Fin n → ℕ) (l : ℕ)
    (h : ∀ A B C : Finset (Fin n), IsDeltaCandidate dist l A B C →
      classicalCMI p A B C = 0) :
    deltaStar p dist l = 0 := by
  refine le_antisymm ?_ ?_
  · refine deltaStar_le_of_forall_le p dist l (le_refl (0 : ℝ)) (fun A B C hc => ?_)
    rw [h A B C hc]
  · refine deltaStar_nonneg_of_forall_nonneg p dist l (fun A B C hc => ?_)
    rw [h A B C hc]

/-- **For `l = 0` the empty triple is always a candidate**, so `δ_*(0)` is
nonnegative for every (not necessarily normalized) `p`: the value at
`A = B = C = ∅` is exactly `0`. -/
theorem deltaStar_nonneg_zero {n : ℕ} (p : Prob n) (dist : Fin n → Fin n → ℕ) :
    0 ≤ deltaStar p dist 0 := by
  have hmem : (∅, ∅, ∅) ∈ candidates n dist 0 := by
    refine (mem_candidates dist 0 (∅, ∅, ∅)).mpr ?_
    refine ⟨by simp, by simp, by simp, ?_⟩
    simp [distInf]
  have hle := le_deltaStar_of_mem p dist 0 (∅, ∅, ∅) hmem
  have hzero : classicalCMI p ∅ ∅ ∅ = 0 := classicalCMI_empty_left p ∅ ∅
  rwa [hzero] at hle

/-! ### 6. Product distributions: the candidate CMI vanishes

The source document's `δ_*` is computed for the output distribution of a circuit, and
the natural test case is a **product distribution** `p x = ∏ i, q i (x i)`, for which
the classical CMI should vanish. This section proves exactly that, by combining the two
ingredients:

* `marginal_productProb`: the marginal of a product distribution is again a product,
  up to the total masses of the sites outside `S`;
* `shannonEntropy_pi`: the Shannon entropy of a product distribution on a finite index
  type is the sum of the site entropies;

together with the arithmetic vanishing lemma
`classicalCMI_eq_zero_of_regionEntropy_eq_sum` of the previous section. -/

/-- **A product distribution**: each site `i` contributes the factor `q i (x i)`. -/
def productProb {n : ℕ} (q : Fin n → Bool → ℝ) : Prob n :=
  fun x => ∏ i, q i (x i)

/-- **The `Real.negMulLog` of a product, expanded.** For a finite index set `s`,

`negMulLog (∏ i ∈ s, g i) = ∑ i ∈ s, (∏ j ∈ s.erase i, g j) * negMulLog (g i)`.

No sign or nonzero assumptions are needed: `Real.negMulLog_mul` holds for all reals,
and the terms with `g i = 0` vanish on both sides because `Real.negMulLog 0 = 0`. -/
theorem negMulLog_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℝ) :
    Real.negMulLog (∏ i ∈ s, g i) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, g j) * Real.negMulLog (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Real.negMulLog_mul, ih, Finset.sum_insert ha, Finset.mul_sum]
    rw [Finset.erase_insert ha]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.erase_insert_of_ne (fun h => ha (by rw [h]; exact hi))]
    rw [Finset.prod_insert (by simp [ha])]
    ring

/-- **The Shannon entropy of a product distribution is the sum of the entropies of
its factors.** The proof rewrites `H` through `Real.negMulLog`, expands the logarithm
of the product with `negMulLog_prod`, exchanges the two sums, and then uses the
factorization `∑ x, ∏ j, g j (x j) = ∏ j, ∑ b, g j b` of a sum over a function type
(`Finset.sum_prod_piFinset`) together with the normalization `∑ b, f i b = 1`.

No positivity of the factors is assumed: the identity is algebraic in
`Real.negMulLog`. -/
theorem shannonEntropy_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Bool → ℝ)
    (hf : ∀ i, ∑ b, f i b = 1) :
    shannonEntropy (fun x : ι → Bool => ∏ i, f i (x i)) = ∑ i, shannonEntropy (f i) := by
  classical
  rw [shannonEntropy_eq_sum_negMulLog]
  rw [show (∑ i, shannonEntropy (f i)) = ∑ i, ∑ b, Real.negMulLog (f i b) from
    Finset.sum_congr rfl (fun i _ => shannonEntropy_eq_sum_negMulLog (f i))]
  have hpoint : ∀ x : ι → Bool, Real.negMulLog (∏ i, f i (x i)) =
      ∑ i, (∏ j ∈ Finset.univ.erase i, f j (x j)) * Real.negMulLog (f i (x i)) := by
    intro x
    have h := negMulLog_prod (Finset.univ : Finset ι) (fun i => f i (x i))
    simpa using h
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hg : ∀ x : ι → Bool, (∏ j ∈ Finset.univ.erase i, f j (x j)) *
        Real.negMulLog (f i (x i)) =
      ∏ j, (if j = i then Real.negMulLog (f i (x j)) else f j (x j)) := by
    intro x
    rw [Finset.prod_eq_mul_prod_sdiff_singleton i
      (fun j => if j = i then Real.negMulLog (f i (x j)) else f j (x j))
      (fun h => absurd (Finset.mem_univ i) h)]
    rw [ite_eq_left rfl, Finset.sdiff_singleton_eq_erase]
    rw [mul_comm]
    congr 1
    exact Finset.prod_congr rfl (fun j hj => by
      rw [ite_eq_right (Finset.ne_of_mem_erase hj)])
  simp_rw [hg]
  have hsum := Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
    (fun j (b : Bool) => if j = i then Real.negMulLog (f i b) else f j b)
  rw [Fintype.piFinset_univ] at hsum
  rw [hsum]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton i
    (fun j => ∑ b : Bool, if j = i then Real.negMulLog (f i b) else f j b)
    (fun h => absurd (Finset.mem_univ i) h)]
  rw [Finset.sdiff_singleton_eq_erase]
  have h1 : (∑ b : Bool, (if i = i then Real.negMulLog (f i b) else f i b)) =
      ∑ b, Real.negMulLog (f i b) := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    split
    · rfl
    · next hc => exact absurd rfl hc
  have h2 : (∏ j ∈ Finset.univ.erase i,
      (∑ b : Bool, if j = i then Real.negMulLog (f i b) else f j b)) = 1 := by
    refine Finset.prod_eq_one (fun j hj => ?_)
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hsumj : (∑ b : Bool, (if j = i then Real.negMulLog (f i b) else f j b)) =
        ∑ b : Bool, f j b := by
      refine Finset.sum_congr rfl (fun b _ => ?_)
      split
      · next h => exact absurd h hji
      · rfl
    rw [hsumj, hf j]
  rw [h1, h2, mul_one]

/-- **The marginal of a product distribution is a product distribution**, up to the
total masses `∑ b, q i b` of the sites outside `S`:

`marginal p S a = (∏ i ∈ S, q i (a i)) * ∏ i ∉ S, (∑ b, q i b)`.

The proof splits the defining product over `Fin n` into the two subtype products on `S`
and on its complement (`Fintype.prod_subtype_mul_prod_subtype`), then factors the sum
over the complement assignments (`Finset.sum_prod_piFinset`). -/
theorem marginal_productProb {n : ℕ} (q : Fin n → Bool → ℝ) (S : Finset (Fin n))
    (a : ↥S → Bool) :
    marginal (productProb q) S a =
      (∏ i : ↥S, q i (a i)) *
        ∏ i : ↥(Finset.univ.filter (fun i : Fin n => i ∉ S)), (∑ b, q i b) := by
  classical
  unfold marginal productProb
  have hS : (Finset.univ.filter (fun i : Fin n => i ∈ S)) = S := by
    ext i
    simp
  have hsplit : ∀ c : ComplAssign S,
      (∏ i : Fin n, q i (glueBits S a c i)) =
        (∏ i : ↥S, q i (a i)) *
          ∏ i : ↥(Finset.univ.filter (fun i : Fin n => i ∉ S)), q i (c i) := by
    intro c
    have h := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => i ∈ S)
      (f := fun i => q i (glueBits S a c i))
    rw [← h, hS]
    congr 1
    · rw [← Finset.prod_coe_sort S (fun i => q i (glueBits S a c i))]
      exact Finset.prod_congr rfl (fun i _ => by
        simp only [glueBits]
        rw [dite_eq_left i.2])
    · rw [← Finset.prod_coe_sort (Finset.univ.filter (fun i : Fin n => i ∉ S))
        (fun i => q i (glueBits S a c i))]
      exact Finset.prod_congr rfl (fun i _ => by
        have hi : ((i : Fin n)) ∉ S := (Finset.mem_filter.mp i.2).2
        simp only [glueBits]
        rw [dite_eq_right hi])
  simp_rw [hsplit]
  have hfactor : (∑ x : ComplAssign S, (∏ i : ↥S, q i (a i)) *
        ∏ i : ↥(Finset.univ.filter (fun i : Fin n => i ∉ S)), q i (x i)) =
      (∏ i : ↥S, q i (a i)) *
        ∑ x : ComplAssign S,
          ∏ i : ↥(Finset.univ.filter (fun i : Fin n => i ∉ S)), q i (x i) := by
    rw [Finset.mul_sum]
  rw [hfactor]
  congr 1
  have hsum := Finset.sum_prod_piFinset
    (ι := ↥(Finset.univ.filter (fun i : Fin n => i ∉ S)))
    (Finset.univ : Finset Bool) (fun i (b : Bool) => q i b)
  rw [Fintype.piFinset_univ] at hsum
  exact hsum

/-- **The region entropy of a product distribution is the sum of the site entropies.**
For a product distribution with normalized factors, `H(S) = ∑ i ∈ S, H(q i)`, which is
the hypothesis consumed by `classicalCMI_eq_zero_of_regionEntropy_eq_sum`. -/
theorem regionEntropy_productProb {n : ℕ} (q : Fin n → Bool → ℝ)
    (hq : ∀ i, ∑ b, q i b = 1) (S : Finset (Fin n)) :
    regionEntropy (productProb q) S = ∑ i ∈ S, shannonEntropy (q i) := by
  classical
  have hmarg : marginal (productProb q) S = fun a => ∏ i : ↥S, q i (a i) := by
    funext a
    rw [marginal_productProb q S a]
    have hone : ∏ i : ↥(Finset.univ.filter (fun i : Fin n => i ∉ S)), (∑ b, q i b) = 1 :=
      Finset.prod_eq_one (fun i _ => hq i)
    rw [hone, mul_one]
  unfold regionEntropy
  rw [hmarg]
  rw [shannonEntropy_pi (fun i : ↥S => q i) (fun i => hq ↑i)]
  exact Finset.sum_coe_sort S (fun i => shannonEntropy (q i))

/-- **The classical CMI of a product distribution vanishes** on every pairwise-disjoint
triple. Combining `regionEntropy_productProb` with the arithmetic telescoping lemma
`classicalCMI_eq_zero_of_regionEntropy_eq_sum`, no positivity or covering assumption is
needed. -/
theorem classicalCMI_product {n : ℕ} (q : Fin n → Bool → ℝ)
    (hq : ∀ i, ∑ b, q i b = 1) {A B C : Finset (Fin n)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    classicalCMI (productProb q) A B C = 0 :=
  classicalCMI_eq_zero_of_regionEntropy_eq_sum (productProb q)
    (fun i => shannonEntropy (q i)) (fun S => regionEntropy_productProb q hq S)
    hAB hAC hBC

/-- **`δ_*` of a normalized product distribution is zero**, for every distance and every
`l`: every candidate value is zero. In particular `δ_*` is nonnegative there, and the
`l`-dependence of the source document is absent. -/
theorem deltaStar_product_eq_zero {n : ℕ} (q : Fin n → Bool → ℝ)
    (hq : ∀ i, ∑ b, q i b = 1) (dist : Fin n → Fin n → ℕ) (l : ℕ) :
    deltaStar (productProb q) dist l = 0 :=
  deltaStar_eq_zero_of_forall_zero (productProb q) dist l
    (fun _ _ _ hc => classicalCMI_product q hq hc.1 hc.2.1 hc.2.2.1)

/-- **`δ_*` of a normalized product distribution is nonnegative.** -/
theorem deltaStar_product_nonneg {n : ℕ} (q : Fin n → Bool → ℝ)
    (hq : ∀ i, ∑ b, q i b = 1) (dist : Fin n → Fin n → ℕ) (l : ℕ) :
    0 ≤ deltaStar (productProb q) dist l := by
  rw [deltaStar_product_eq_zero q hq dist l]

end

end QuantumComplexityTheory.Shallow2DBoundary
