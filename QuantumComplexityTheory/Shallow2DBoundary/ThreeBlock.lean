import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Rank

/-!

# shallow-2d formalization: three-block tensor factorization

`Rank.lean` proves the matrix form of P30-1(1): a cut is rank one exactly when the
state is a product state across that cut,
`isRankOneCut_iff_exists_productState`. A product state is indexed by two blocks,
`S` and its complement `complFinset S`, and its two factors are functions of type
`(↥S → Bool) → ℂ` and `(↥(complFinset S) → Bool) → ℂ`. The first step of the state
decomposition of P30-1(3), `ψ = ⨂_j ψ_{A_j}`, is the statement that a state that is
a product across two cuts on three disjoint blocks is a product of three factors,
one per block.

Because a `productState` is a `State n` and not a function on a block, the two-block
definition cannot be nested literally. The content of "three-block associativity" is
therefore twofold:

* an **index conversion**: assignments on a disjoint union `S ∪ T` are pairs of
  assignments on `S` and on `T` (`unionAssignEquiv`), so a factor on a union block
  is a function of two factors, one per summand;
* an **algebraic regrouping**: the two ways of writing a three-block product as a
  nested two-block product — `(S ∪ T)` then `U`, or `S` then `(T ∪ U)` — give the
  same state (`productState_assoc`), and both equal the direct three-block product
  `blockProductState`.

In this encoding the regrouping is **definitional** up to the associativity of
multiplication in `ℂ`: the two sides differ only in how the subtype proofs of the
three restrictions are generated, and those are irrelevant to the value of a bit
string.

The main new mathematical statement is `exists_blockProductState_of_rankOne`: if the
state is a rank-one cut at `S` and at `T`, and the register splits into the pairwise
disjoint blocks `S`, `T`, `U`, then the state is a product of one factor per block.
This is the first step of the P30-1(3) tensor decomposition; the `U` cut is not
needed as a hypothesis.

Not claimed here: the general `b`-block decomposition, the uniqueness of the finest
decomposition, and the identification of the blocks with the atoms of the cut
family. Only the three-block regrouping and the two-cut three-block factorization
are proved.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### Assignments on sub-blocks and on disjoint unions

The two factors of `productState S u v` are indexed by `↥S → Bool` and by
`↥(complFinset S) → Bool`. To speak about three blocks we need to move assignments
between a block, a sub-block, and a disjoint union. The lemmas below are the index
conversions; none of them refers to a state.
-/

/-- Restriction of an assignment on a block `T` to a sub-block `S ⊆ T`. -/
def restrictAssign {n : ℕ} {S T : Finset (Fin n)} (h : S ⊆ T) (b : ↥T → Bool) :
    ↥S → Bool :=
  fun q => b ⟨q.1, h q.2⟩

/-- A block disjoint from `S` lies in the complement of `S`. -/
lemma subset_complFinset_of_disjoint {n : ℕ} {S T : Finset (Fin n)}
    (h : Disjoint S T) : T ⊆ complFinset S :=
  fun _ hq => mem_complFinset_of_notMem (Finset.disjoint_right.mp h hq)

/-- A block disjoint from both `S` and `T` lies in the complement of `S ∪ T`. -/
lemma subset_complFinset_union {n : ℕ} {S T U : Finset (Fin n)}
    (hSU : Disjoint S U) (hTU : Disjoint T U) : U ⊆ complFinset (S ∪ T) :=
  fun q hq => mem_complFinset_of_notMem (by
    intro hmem
    rcases Finset.mem_union.mp hmem with h | h
    · exact Finset.disjoint_right.mp hSU hq h
    · exact Finset.disjoint_left.mp hTU h hq)

/-- **Index conversion `S ∪ T ↔ S × T`.** For disjoint blocks `S`, `T`, an
assignment on the union is the same as a pair of assignments, one on each block.
This is the pairing by which a factor on `S ∪ T` becomes a function of a factor on
`S` and a factor on `T`. -/
def unionAssignEquiv {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T) :
    (↥(S ∪ T) → Bool) ≃ ((↥S → Bool) × (↥T → Bool)) where
  toFun a :=
    ((fun q : ↥S => a ⟨q.1, Finset.mem_union_left T q.2⟩),
      (fun q : ↥T => a ⟨q.1, Finset.mem_union_right S q.2⟩))
  invFun p := fun q =>
    if hq : (q : Fin n) ∈ S then p.1 ⟨q.1, hq⟩
    else p.2 ⟨q.1, (Finset.mem_union.mp q.2).resolve_left hq⟩
  left_inv a := by
    funext q
    show (if hq : (q : Fin n) ∈ S then
        (fun q : ↥S => a ⟨q.1, Finset.mem_union_left T q.2⟩) ⟨q.1, hq⟩
      else (fun q : ↥T => a ⟨q.1, Finset.mem_union_right S q.2⟩)
        ⟨q.1, (Finset.mem_union.mp q.2).resolve_left hq⟩) = a q
    by_cases hq : (q : Fin n) ∈ S
    · rw [dite_eq_left hq]
    · rw [dite_eq_right hq]
  right_inv p := by
    refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
    · show (if hq : (q : Fin n) ∈ S then p.1 ⟨q.1, hq⟩
        else p.2 ⟨q.1, (Finset.mem_union.mp (Finset.mem_union_left T q.2)).resolve_left hq⟩)
        = p.1 q
      rw [dite_eq_left q.2]
    · show (if hq : (q : Fin n) ∈ S then p.1 ⟨q.1, hq⟩
        else p.2 ⟨q.1, (Finset.mem_union.mp (Finset.mem_union_right S q.2)).resolve_left hq⟩)
        = p.2 q
      rw [dite_eq_right (Finset.disjoint_right.mp h q.2)]

/-- The first component of the pairing is the restriction to the first block. -/
lemma unionAssignEquiv_fst {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T)
    (a : ↥(S ∪ T) → Bool) :
    (unionAssignEquiv h a).1 =
      fun q : ↥S => a ⟨q.1, Finset.mem_union_left T q.2⟩ :=
  rfl

/-- The second component of the pairing is the restriction to the second block. -/
lemma unionAssignEquiv_snd {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T)
    (a : ↥(S ∪ T) → Bool) :
    (unionAssignEquiv h a).2 =
      fun q : ↥T => a ⟨q.1, Finset.mem_union_right S q.2⟩ :=
  rfl

/-- **The complement of a block in a three-block split** is the union of the other
two blocks: if `T` is disjoint from `S` and from `U`, and the three blocks cover the
register, then `complFinset T = S ∪ U`. Disjointness of `S` and `U` is not needed. -/
lemma complFinset_eq_union_of_disjoint {n : ℕ} {S T U : Finset (Fin n)}
    (hST : Disjoint S T) (hTU : Disjoint T U) (huniv : S ∪ T ∪ U = Finset.univ) :
    complFinset T = S ∪ U := by
  ext q
  simp only [mem_complFinset, Finset.mem_union]
  constructor
  · intro hq
    have hq' : q ∈ S ∪ T ∪ U := by rw [huniv]; exact Finset.mem_univ q
    rcases Finset.mem_union.mp hq' with h | h
    · rcases Finset.mem_union.mp h with h' | h'
      · exact Or.inl h'
      · exact absurd h' hq
    · exact Or.inr h
  · rintro (h | h)
    · exact Finset.disjoint_left.mp hST h
    · exact Finset.disjoint_right.mp hTU h

/-! ### The three-block product state -/

/-- The product state with one factor per block: the amplitude of a bit string is
the product of the values of the three factors at the three restrictions. -/
def blockProductState {n : ℕ} (S T U : Finset (Fin n))
    (u : (↥S → Bool) → ℂ) (v : (↥T → Bool) → ℂ) (w : (↥U → Bool) → ℂ) : State n :=
  fun x => u (restrictBits S x) * v (restrictBits T x) * w (restrictBits U x)

/-- `blockProductState` evaluated on a bit string. -/
lemma blockProductState_apply {n : ℕ} (S T U : Finset (Fin n))
    (u : (↥S → Bool) → ℂ) (v : (↥T → Bool) → ℂ) (w : (↥U → Bool) → ℂ)
    (x : BitString n) :
    blockProductState S T U u v w x =
      u (restrictBits S x) * v (restrictBits T x) * w (restrictBits U x) :=
  rfl

/-- A three-block product state with a zero first factor vanishes. -/
lemma blockProductState_eq_zero_of_left {n : ℕ} (S T U : Finset (Fin n))
    (u : (↥S → Bool) → ℂ) (v : (↥T → Bool) → ℂ) (w : (↥U → Bool) → ℂ)
    (h : u = 0) : blockProductState S T U u v w = 0 := by
  funext x
  rw [blockProductState_apply]
  simp [h]

/-- A three-block product state with a zero second factor vanishes. -/
lemma blockProductState_eq_zero_of_mid {n : ℕ} (S T U : Finset (Fin n))
    (u : (↥S → Bool) → ℂ) (v : (↥T → Bool) → ℂ) (w : (↥U → Bool) → ℂ)
    (h : v = 0) : blockProductState S T U u v w = 0 := by
  funext x
  rw [blockProductState_apply]
  simp [h]

/-- A three-block product state with a zero third factor vanishes. -/
lemma blockProductState_eq_zero_of_right {n : ℕ} (S T U : Finset (Fin n))
    (u : (↥S → Bool) → ℂ) (v : (↥T → Bool) → ℂ) (w : (↥U → Bool) → ℂ)
    (h : w = 0) : blockProductState S T U u v w = 0 := by
  funext x
  rw [blockProductState_apply]
  simp [h]

/-! ### Three-block associativity

Both nestings of the two-block product reduce to the three-block product. The
hypotheses only express that the index conversions make sense: the blocks are
pairwise disjoint, so a block sits inside the complement of another. The covering
hypothesis `S ∪ T ∪ U = univ` is **not** needed for the regrouping; it is only used
in the factorization theorem below, where the complement of a block has to be
identified with the union of the other two blocks.
-/

/-- **Associativity, outer factor on the union.** A product across `S ∪ T | U`,
whose `S ∪ T` factor is itself a product across `S | T`, is the three-block product
state. The disjointness of `S` and `T` is not needed for this regrouping step; it is
kept so that the three associativity lemmas share one hypothesis list. -/
theorem productState_assoc_left {n : ℕ} {S T U : Finset (Fin n)}
    (_hST : Disjoint S T) (hTU : Disjoint T U) (hSU : Disjoint S U)
    (u : (↥S → Bool) → ℂ) (v : (↥T → Bool) → ℂ) (w : (↥U → Bool) → ℂ) :
    productState (S ∪ T)
        (fun a => u (restrictAssign Finset.subset_union_left a) *
          v (restrictAssign Finset.subset_union_right a))
        (fun c => w (restrictAssign (subset_complFinset_union hSU hTU) c)) =
      blockProductState S T U u v w :=
  rfl

/-- **Associativity, outer factor on `S`.** A product across `S | T ∪ U`, whose
`T ∪ U` factor is itself a product across `T | U`, is the three-block product
state. Here the grouping is the other one, so the two sides differ by associativity
of multiplication in `ℂ`. The disjointness of `T` and `U` is not needed for this
regrouping step; it is kept for the shared hypothesis list. -/
theorem productState_assoc_right {n : ℕ} {S T U : Finset (Fin n)}
    (hST : Disjoint S T) (_hTU : Disjoint T U) (hSU : Disjoint S U)
    (u : (↥S → Bool) → ℂ) (v : (↥T → Bool) → ℂ) (w : (↥U → Bool) → ℂ) :
    productState S u
        (fun b => v (restrictAssign (subset_complFinset_of_disjoint hST) b) *
          w (restrictAssign (subset_complFinset_of_disjoint hSU) b)) =
      blockProductState S T U u v w := by
  funext x
  exact (mul_assoc _ _ _).symm

/-- **Three-block associativity.** Writing the state as a product across
`S ∪ T | U` with a `S | T` factor, or as a product across `S | T ∪ U` with a
`T | U` factor, gives the same state: in both cases the amplitude is
`u (x|S) * v (x|T) * w (x|U)`, and the two groupings differ only by associativity
of multiplication in `ℂ`. -/
theorem productState_assoc {n : ℕ} {S T U : Finset (Fin n)}
    (hST : Disjoint S T) (hTU : Disjoint T U) (hSU : Disjoint S U)
    (u : (↥S → Bool) → ℂ) (v : (↥T → Bool) → ℂ) (w : (↥U → Bool) → ℂ) :
    productState (S ∪ T)
        (fun a => u (restrictAssign Finset.subset_union_left a) *
          v (restrictAssign Finset.subset_union_right a))
        (fun c => w (restrictAssign (subset_complFinset_union hSU hTU) c)) =
      productState S u
        (fun b => v (restrictAssign (subset_complFinset_of_disjoint hST) b) *
          w (restrictAssign (subset_complFinset_of_disjoint hSU) b)) := by
  rw [productState_assoc_left hST hTU hSU u v w,
    productState_assoc_right hST hTU hSU u v w]

/-- **The two-block regrouping.** A product state across the union block `S ∪ T`,
whose `S ∪ T` factor is the pairing `S × T` applied to the two factors, is the same
as the product state across `S ∪ T` whose first factor factors over `S | T`. -/
theorem productState_union_reindex {n : ℕ} {S T : Finset (Fin n)} (hST : Disjoint S T)
    (u : (↥S → Bool) → ℂ) (v : (↥T → Bool) → ℂ)
    (w : (↥(complFinset (S ∪ T)) → Bool) → ℂ) :
    productState (S ∪ T)
        (fun a => u ((unionAssignEquiv hST a).1) * v ((unionAssignEquiv hST a).2)) w =
      productState (S ∪ T)
        (fun a => u (restrictAssign Finset.subset_union_left a) *
          v (restrictAssign Finset.subset_union_right a)) w :=
  rfl

/-! ### Three-block factorization from two rank-one cuts

If the state is a product across two cuts on three disjoint blocks, it is a product
of one factor per block. This is the first step of the tensor decomposition of
P30-1(3), and the three-block form of the two-cut lemma of
`BLOCK-DECOMPOSITION-R263.md`.

The proof uses the two product forms `ψ = u(x_S) · v(x_{T∪U})` and
`ψ = u'(x_T) · v'(x_{S∪U})`. Fixing a value `a0` of the `S` block with `u a0 ≠ 0`
and reading the first factorization at the string `x'` that agrees with `x` outside
`S` and equals `a0` on `S` gives
`v (x|T∪U) = ψ x' / u a0 = u'(x|T) · v'(x'|S∪U) / u a0`; the second factor depends
on `x` only through `x|U`, so the right-hand side is the product of a factor on `T`
and a factor on `U`.
-/

/-- **P30-1(3), first step: three-block factorization.** If `S` and `T` are
rank-one cuts of a state on three pairwise disjoint blocks covering the register,
then the state is a product of one factor per block.

The disjointness of `S` and `U` is not used: `U` enters only as the remainder block,
through `complFinset T = S ∪ U`. The hypothesis is kept so that this theorem, its
nonzero-factor form, and the two nested forms share one hypothesis list. -/
theorem exists_blockProductState_of_rankOne {n : ℕ} {ψ : State n} {S T U : Finset (Fin n)}
    (hST : Disjoint S T) (hTU : Disjoint T U) (_hSU : Disjoint S U)
    (huniv : S ∪ T ∪ U = Finset.univ) (hS : IsRankOneCut ψ S) (hT : IsRankOneCut ψ T) :
    ∃ (u : (↥S → Bool) → ℂ) (v : (↥T → Bool) → ℂ) (w : (↥U → Bool) → ℂ),
      ψ = blockProductState S T U u v w := by
  classical
  obtain ⟨u, v, hu, _hv, hψS⟩ := (isRankOneCut_iff_exists_productState ψ S).mp hS
  obtain ⟨u', v', _hu', _hv', hψT⟩ := (isRankOneCut_iff_exists_productState ψ T).mp hT
  -- a value of the `S` factor at which `u` does not vanish
  obtain ⟨a0, ha0⟩ : ∃ a0 : ↥S → Bool, u a0 ≠ 0 := by
    by_contra h
    exact hu (funext fun a => not_not.mp (not_exists.mp h a))
  -- the complement of `T` is `S ∪ U`
  have hcompT : complFinset T = S ∪ U := complFinset_eq_union_of_disjoint hST hTU huniv
  -- a reference bit string that agrees with `a0` on `S`
  set x0 : BitString n := fillInside S a0 (fun _ => false) with hx0
  have hx0S : restrictBits S x0 = a0 := by
    rw [hx0]
    exact restrictBits_fillInside_self S a0 (fun _ => false)
  -- `v` reindexed so that its domain is the complementary block of `S`, in the
  -- subtype form used by the rest of this file
  let vC : (↥(complFinset S) → Bool) → ℂ := fun b =>
    v (fun q : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) =>
      b ⟨q.1, by simpa only [complFinset] using q.2⟩)
  have hvC : ∀ x : BitString n, vC (restrictBits (complFinset S) x)
      = v (restrictBits (Finset.univ.filter (fun q : Fin n => q ∉ S)) x) := by
    intro x
    show v (fun q : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) =>
        (restrictBits (complFinset S) x) ⟨q.1, by simpa only [complFinset] using q.2⟩)
      = v (restrictBits (Finset.univ.filter (fun q : Fin n => q ∉ S)) x)
    congr 1
  -- the `S` cut: `v` expressed through `vC`
  have hψSx : ∀ x : BitString n,
      ψ x = u (restrictBits S x) * vC (restrictBits (complFinset S) x) := by
    intro x
    rw [hψS]
    exact (productState_apply S u v x).trans
      (congrArg (fun z => u (restrictBits S x) * z) (hvC x))
  -- the `T` cut
  have hψTx : ∀ x : BitString n, ψ x = u' (restrictBits T x) *
      v' (restrictBits (Finset.univ.filter (fun q : Fin n => q ∉ T)) x) := by
    intro x
    rw [hψT]
    exact productState_apply T u' v' x
  -- the factor carried by the block `U`
  let W : (↥U → Bool) → ℂ := fun d =>
    v' (fun q : ↥(Finset.univ.filter (fun q : Fin n => q ∉ T)) =>
      if hq : (q : Fin n) ∈ S then x0 q.1
      else d ⟨q.1, (Finset.mem_union.mp
        (hcompT ▸ (by simpa only [complFinset] using q.2))).resolve_left hq⟩)
  have key : ∀ x : BitString n,
      ψ x = (u (restrictBits S x) / u a0) * u' (restrictBits T x) * W (restrictBits U x) := by
    intro x
    -- the string that agrees with `x` outside `S`
    set xr : BitString n := fillOutside S x0 (restrictBits (complFinset S) x) with hxr
    have hSxr : restrictBits S xr = a0 := by
      rw [hxr, restrictBits_fillOutside_self, hx0S]
    have hScxr : restrictBits (complFinset S) xr = restrictBits (complFinset S) x := by
      rw [hxr, restrictBits_fillOutside_compl]
    -- the `S` cut at the reference string
    have hψ1 : ψ xr = u a0 * vC (restrictBits (complFinset S) x) := by
      rw [hψSx xr, hSxr, hScxr]
    -- the `T` part of the reference string is the `T` part of `x`
    have hTpart : restrictBits T xr = restrictBits T x := by
      funext q
      have hq : (q : Fin n) ∉ S := fun hmem => Finset.disjoint_right.mp hST q.2 hmem
      show xr q.1 = x q.1
      rw [hxr]
      simp only [fillOutside]
      rw [dite_eq_right hq]
      rfl
    -- outside `T` the reference string is `a0` on `S` and `x` on `U`
    have hTc : restrictBits (Finset.univ.filter (fun q : Fin n => q ∉ T)) xr =
        (fun q : ↥(Finset.univ.filter (fun q : Fin n => q ∉ T)) =>
          if hq : (q : Fin n) ∈ S then x0 q.1
          else (restrictBits U x) ⟨q.1, (Finset.mem_union.mp
            (hcompT ▸ (by simpa only [complFinset] using q.2))).resolve_left hq⟩) := by
      funext q
      rw [hxr]
      by_cases hq : (q : Fin n) ∈ S
      · simp only [restrictBits, fillOutside, dite_eq_left, hq]
      · simp only [restrictBits, fillOutside, hq]
    -- the `T` cut at the reference string
    have hψ2 : ψ xr = u' (restrictBits T x) * W (restrictBits U x) := by
      rw [hψTx xr, hTpart, hTc]
    -- `v` on the complementary block of `S` is `ψ` at the reference string
    have hveq : vC (restrictBits (complFinset S) x) = ψ xr / u a0 := by
      rw [hψ1]
      field_simp
    calc ψ x = u (restrictBits S x) * vC (restrictBits (complFinset S) x) := hψSx x
      _ = u (restrictBits S x) * (ψ xr / u a0) := by rw [hveq]
      _ = u (restrictBits S x) *
            ((u' (restrictBits T x) * W (restrictBits U x)) / u a0) := by rw [hψ2]
      _ = (u (restrictBits S x) / u a0) * u' (restrictBits T x) * W (restrictBits U x) := by
          field_simp
  exact ⟨fun a => u a / u a0, u', W, funext fun x => key x⟩

/-- **Three-block factorization with nonzero factors.** The factors produced by
`exists_blockProductState_of_rankOne` are nonzero, because a product state with a
zero factor vanishes while a rank-one cut forces the state to be nonzero. -/
theorem exists_blockProductState_of_rankOne_ne_zero {n : ℕ} {ψ : State n}
    {S T U : Finset (Fin n)} (hST : Disjoint S T) (hTU : Disjoint T U)
    (hSU : Disjoint S U) (huniv : S ∪ T ∪ U = Finset.univ)
    (hS : IsRankOneCut ψ S) (hT : IsRankOneCut ψ T) :
    ∃ (u : (↥S → Bool) → ℂ) (v : (↥T → Bool) → ℂ) (w : (↥U → Bool) → ℂ),
      u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ ψ = blockProductState S T U u v w := by
  obtain ⟨u, v, w, hψ⟩ :=
    exists_blockProductState_of_rankOne hST hTU hSU huniv hS hT
  have hne : ψ ≠ 0 := ne_zero_of_isRankOneCut hS
  refine ⟨u, v, w, ?_, ?_, ?_, hψ⟩
  · intro h0
    exact hne (by rw [hψ, blockProductState_eq_zero_of_left S T U u v w h0])
  · intro h0
    exact hne (by rw [hψ, blockProductState_eq_zero_of_mid S T U u v w h0])
  · intro h0
    exact hne (by rw [hψ, blockProductState_eq_zero_of_right S T U u v w h0])

/-- **Three-block factorization, nested form.** The same statement with the nested
two-block products of `productState_assoc_right`: the state is a product across
`S | T ∪ U` whose `T ∪ U` factor is a product across `T | U`. -/
theorem exists_productState_nested_of_rankOne {n : ℕ} {ψ : State n}
    {S T U : Finset (Fin n)} (hST : Disjoint S T) (hTU : Disjoint T U)
    (hSU : Disjoint S U) (huniv : S ∪ T ∪ U = Finset.univ)
    (hS : IsRankOneCut ψ S) (hT : IsRankOneCut ψ T) :
    ∃ (u : (↥S → Bool) → ℂ) (v : (↥T → Bool) → ℂ) (w : (↥U → Bool) → ℂ),
      u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
        ψ = productState S u
          (fun b => v (restrictAssign (subset_complFinset_of_disjoint hST) b) *
            w (restrictAssign (subset_complFinset_of_disjoint hSU) b)) := by
  obtain ⟨u, v, w, hu, hv, hw, hψ⟩ :=
    exists_blockProductState_of_rankOne_ne_zero hST hTU hSU huniv hS hT
  exact ⟨u, v, w, hu, hv, hw,
    hψ.trans (productState_assoc_right hST hTU hSU u v w).symm⟩

/-- **Three-block factorization, union form.** The same statement with the other
nesting: the state is a product across `S ∪ T | U` whose `S ∪ T` factor is a product
across `S | T`. -/
theorem exists_productState_union_form_of_rankOne {n : ℕ} {ψ : State n}
    {S T U : Finset (Fin n)} (hST : Disjoint S T) (hTU : Disjoint T U)
    (hSU : Disjoint S U) (huniv : S ∪ T ∪ U = Finset.univ)
    (hS : IsRankOneCut ψ S) (hT : IsRankOneCut ψ T) :
    ∃ (u : (↥S → Bool) → ℂ) (v : (↥T → Bool) → ℂ) (w : (↥U → Bool) → ℂ),
      u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
        ψ = productState (S ∪ T)
          (fun a => u (restrictAssign Finset.subset_union_left a) *
            v (restrictAssign Finset.subset_union_right a))
          (fun c => w (restrictAssign (subset_complFinset_union hSU hTU) c)) := by
  obtain ⟨u, v, w, hu, hv, hw, hψ⟩ :=
    exists_blockProductState_of_rankOne_ne_zero hST hTU hSU huniv hS hT
  exact ⟨u, v, w, hu, hv, hw,
    hψ.trans (productState_assoc_left hST hTU hSU u v w).symm⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
