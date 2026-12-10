import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

set_option autoImplicit false

/-!

# Splitting an assignment space along a disjoint union of sites

For a finite index type `α` and two disjoint finsets `T U : Finset α`, an assignment
`↥(T ∪ U) → Bool` is exactly a pair of assignments `(↥T → Bool) × (↥U → Bool)`:
the two pieces do not overlap, so each one may be read off the whole assignment, and
conversely the two pieces may be glued back with `combine`.  This file packages that
bijection (`piUnionEquiv`) and the resulting factorisation of a finite sum
(`sum_pi_union`), which is the routine "sum over a split of the site set" step used
when a register is cut into independent blocks.

The complement form is proved as well: for `T ⊆ S` an assignment on `S` splits into
the assignment on `T` and the assignment on `S \ T`, giving `piSdiffEquiv` and
`sum_pi_sdiff`.  Its union-shaped restatement is `sum_pi_union_sdiff`, which is
literally `sum_pi_union` applied to the disjoint pair `T`, `S \ T`.

The statements are proved for an arbitrary finite index type `α` (only
`DecidableEq α` is needed), so they apply both to the `BitString` index `Fin n` of
`Basic.lean` and to the grid vertex types used by the later modules; no `Fin n`
specific fact is used.

Scope: these are bookkeeping lemmas about finite assignment spaces.  Nothing here
mentions states, densities, `rho`, CMI, entropies or any inventory row; the file
does not claim any part of the shallow-2d problem beyond this combinatorial split.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-! ### 1. Combining and restricting assignments -/

/-- **Glue two assignments on disjoint site sets.**  On a site of `T ∪ U` that lies
in `T` the value is read from `a`; any remaining site must lie in `U` and the value is
read from `b`.  The hypothesis `Disjoint T U` is *not* needed for well-definedness
(a site of `T ∪ U` outside `T` is forced into `U` by `Finset.mem_union`), only for the
round trips below, where it identifies the two branches. -/
def combine (T U : Finset α) (a : ↥T → Bool) (b : ↥U → Bool) : ↥(T ∪ U) → Bool :=
  fun q =>
    if h : (q : α) ∈ T then a ⟨(q : α), h⟩
    else b ⟨(q : α), (Finset.mem_union.mp q.2).resolve_left h⟩

/-- **Restriction to `T`.**  Read a whole assignment on `T ∪ U` at the sites of `T`. -/
def restrictT (T U : Finset α) (x : ↥(T ∪ U) → Bool) : ↥T → Bool :=
  fun q => x ⟨(q : α), Finset.mem_union_left U q.2⟩

/-- **Restriction to `U`.**  Read a whole assignment on `T ∪ U` at the sites of `U`. -/
def restrictU (T U : Finset α) (x : ↥(T ∪ U) → Bool) : ↥U → Bool :=
  fun q => x ⟨(q : α), Finset.mem_union_right T q.2⟩

/-! ### 2. The two round trips -/

/-- **`restrict ∘ combine = id`.**  Restricting the glued assignment to `T` and to `U`
returns the two pieces it was built from.  This is where `Disjoint T U` enters: on the
`U` side the `T`-branch of `combine` must be excluded. -/
theorem restrict_combine {T U : Finset α} (h : Disjoint T U)
    (a : ↥T → Bool) (b : ↥U → Bool) :
    (restrictT T U (combine T U a b), restrictU T U (combine T U a b)) = (a, b) := by
  refine Prod.ext ?_ ?_
  · funext q
    simp [restrictT, combine, q.2]
  · funext q
    have hqT : (q : α) ∉ T := fun hq => (Finset.disjoint_left.mp h) hq q.2
    simp [restrictU, combine, hqT]

/-- **`combine ∘ restrict = id`.**  Gluing the two restrictions of a whole assignment
recovers that assignment: every site of `T ∪ U` lies either in `T` or in `U`, and the
two cases agree with the original value.

The disjointness hypothesis is kept so that the two round trips have a uniform
interface; the identity itself does not need it, since a site outside `T` is placed in
`U` by the branching of `combine` and the two membership proofs are propositions. -/
theorem combine_restrict {T U : Finset α} (_h : Disjoint T U)
    (x : ↥(T ∪ U) → Bool) :
    combine T U (restrictT T U x) (restrictU T U x) = x := by
  funext q
  by_cases hq : (q : α) ∈ T
  · simp [combine, restrictT, hq]
  · simp [combine, restrictU, hq]

/-- **The assignment space on a disjoint union is a product.**  The equivalence is
`x ↦ (restrictT x, restrictU x)` with inverse `combine`. -/
def piUnionEquiv {T U : Finset α} (h : Disjoint T U) :
    (↥(T ∪ U) → Bool) ≃ (↥T → Bool) × (↥U → Bool) where
  toFun x := (restrictT T U x, restrictU T U x)
  invFun p := combine T U p.1 p.2
  left_inv x := combine_restrict h x
  right_inv p := by
    obtain ⟨a, b⟩ := p
    exact restrict_combine h a b

/-! ### 3. Splitting a finite sum over a disjoint union -/

/-- **Sum factorisation over a disjoint union.**  For any additive target (so both
`ℝ` and `ℂ` are covered) a sum of a function of the two restrictions equals the
double sum over the two pieces separately.  This is `Equiv.sum_comp` for
`piUnionEquiv` followed by `Fintype.sum_prod_type`. -/
theorem sum_pi_union {T U : Finset α} (h : Disjoint T U)
    {M : Type*} [AddCommMonoid M]
    (f : (↥T → Bool) → (↥U → Bool) → M) :
    (∑ x : ↥(T ∪ U) → Bool, f (restrictT T U x) (restrictU T U x))
      = ∑ a : ↥T → Bool, ∑ b : ↥U → Bool, f a b := by
  calc (∑ x : ↥(T ∪ U) → Bool, f (restrictT T U x) (restrictU T U x))
      = ∑ p : (↥T → Bool) × (↥U → Bool), f p.1 p.2 :=
        Equiv.sum_comp (piUnionEquiv h) (fun p => f p.1 p.2)
    _ = ∑ a : ↥T → Bool, ∑ b : ↥U → Bool, f a b :=
        Fintype.sum_prod_type (fun p : (↥T → Bool) × (↥U → Bool) => f p.1 p.2)

/-! ### 4. Splitting off a subset (`T ⊆ S`) -/

/-- **Glue an assignment on `T` with one on the complement `S \ T`.**  No disjointness
hypothesis is needed: the two site sets are disjoint by construction. -/
def combineSdiff (T S : Finset α) (a : ↥T → Bool) (b : ↥(S \ T) → Bool) : ↥S → Bool :=
  fun q =>
    if h : (q : α) ∈ T then a ⟨(q : α), h⟩
    else b ⟨(q : α), Finset.mem_sdiff.mpr ⟨q.2, h⟩⟩

/-- **Restriction of an assignment on `S` to the subset `T ⊆ S`.** -/
def restrictSubT {T S : Finset α} (hTS : T ⊆ S) (x : ↥S → Bool) : ↥T → Bool :=
  fun q => x ⟨(q : α), hTS q.2⟩

/-- **Restriction of an assignment on `S` to the complement `S \ T`.** -/
def restrictSdiff (T S : Finset α) (x : ↥S → Bool) : ↥(S \ T) → Bool :=
  fun q => x ⟨(q : α), (Finset.mem_sdiff.mp q.2).1⟩

/-- **`restrict ∘ combine = id`** for the subset split `S = T ⊔ (S \ T)`. -/
theorem restrict_combineSdiff {T S : Finset α} (hTS : T ⊆ S)
    (a : ↥T → Bool) (b : ↥(S \ T) → Bool) :
    (restrictSubT hTS (combineSdiff T S a b), restrictSdiff T S (combineSdiff T S a b))
      = (a, b) := by
  refine Prod.ext ?_ ?_
  · funext q
    simp [restrictSubT, combineSdiff, q.2]
  · funext q
    have hqT : (q : α) ∉ T := (Finset.mem_sdiff.mp q.2).2
    simp [restrictSdiff, combineSdiff, hqT]

/-- **`combine ∘ restrict = id`** for the subset split `S = T ⊔ (S \ T)`. -/
theorem combine_restrictSdiff {T S : Finset α} (hTS : T ⊆ S) (x : ↥S → Bool) :
    combineSdiff T S (restrictSubT hTS x) (restrictSdiff T S x) = x := by
  funext q
  by_cases hq : (q : α) ∈ T
  · simp [combineSdiff, restrictSubT, hq]
  · simp [combineSdiff, restrictSdiff, hq]

/-- **The assignment space on `S` splits as `T × (S \ T)`** for `T ⊆ S`. -/
def piSdiffEquiv {T S : Finset α} (hTS : T ⊆ S) :
    (↥S → Bool) ≃ (↥T → Bool) × (↥(S \ T) → Bool) where
  toFun x := (restrictSubT hTS x, restrictSdiff T S x)
  invFun p := combineSdiff T S p.1 p.2
  left_inv x := combine_restrictSdiff hTS x
  right_inv p := by
    obtain ⟨a, b⟩ := p
    exact restrict_combineSdiff hTS a b

/-- **Sum factorisation over a subset and its complement.**  The version of
`sum_pi_union` with the second block replaced by `S \ T`. -/
theorem sum_pi_sdiff {T S : Finset α} (hTS : T ⊆ S)
    {M : Type*} [AddCommMonoid M]
    (f : (↥T → Bool) → (↥(S \ T) → Bool) → M) :
    (∑ x : ↥S → Bool, f (restrictSubT hTS x) (restrictSdiff T S x))
      = ∑ a : ↥T → Bool, ∑ b : ↥(S \ T) → Bool, f a b := by
  calc (∑ x : ↥S → Bool, f (restrictSubT hTS x) (restrictSdiff T S x))
      = ∑ p : (↥T → Bool) × (↥(S \ T) → Bool), f p.1 p.2 :=
        Equiv.sum_comp (piSdiffEquiv hTS) (fun p => f p.1 p.2)
    _ = ∑ a : ↥T → Bool, ∑ b : ↥(S \ T) → Bool, f a b :=
        Fintype.sum_prod_type
          (fun p : (↥T → Bool) × (↥(S \ T) → Bool) => f p.1 p.2)

/-- **The subset split viewed as a disjoint union.**  Since `T` and `S \ T` are
disjoint, `sum_pi_union` applies verbatim to the pair `(T, S \ T)`; the site set it
sums over is the union `T ∪ (S \ T)`, which equals `S` by
`Finset.union_sdiff_of_subset`.  This is the literal "replace `U` by `S \ T`" form of
the union statement. -/
theorem sum_pi_union_sdiff {T S : Finset α} (_hTS : T ⊆ S)
    {M : Type*} [AddCommMonoid M]
    (f : (↥T → Bool) → (↥(S \ T) → Bool) → M) :
    (∑ x : ↥(T ∪ (S \ T)) → Bool,
        f (restrictT T (S \ T) x) (restrictU T (S \ T) x))
      = ∑ a : ↥T → Bool, ∑ b : ↥(S \ T) → Bool, f a b :=
  sum_pi_union Finset.disjoint_sdiff f

/-! ### 5. The `Fin n` (`BitString`) specialisations -/

/-- `sum_pi_union` for the `BitString` index type `Fin n`, stated with the same
shapes as `Basic.lean`. -/
theorem sum_pi_union_fin {n : ℕ} {T U : Finset (Fin n)} (h : Disjoint T U)
    {M : Type*} [AddCommMonoid M]
    (f : (↥T → Bool) → (↥U → Bool) → M) :
    (∑ x : ↥(T ∪ U) → Bool, f (restrictT T U x) (restrictU T U x))
      = ∑ a : ↥T → Bool, ∑ b : ↥U → Bool, f a b :=
  sum_pi_union h f

/-- `sum_pi_sdiff` for the `BitString` index type `Fin n`. -/
theorem sum_pi_sdiff_fin {n : ℕ} {T S : Finset (Fin n)} (hTS : T ⊆ S)
    {M : Type*} [AddCommMonoid M]
    (f : (↥T → Bool) → (↥(S \ T) → Bool) → M) :
    (∑ x : ↥S → Bool, f (restrictSubT hTS x) (restrictSdiff T S x))
      = ∑ a : ↥T → Bool, ∑ b : ↥(S \ T) → Bool, f a b :=
  sum_pi_sdiff hTS f

end QuantumComplexityTheory.Shallow2DBoundary
