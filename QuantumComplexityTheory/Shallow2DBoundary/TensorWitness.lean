import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.Rank
import QuantumComplexityTheory.Shallow2DBoundary.StripRank
import QuantumComplexityTheory.Shallow2DBoundary.Density
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactor
import QuantumComplexityTheory.Shallow2DBoundary.RealignmentRank

set_option autoImplicit false

/-!

# shallow-2d formalization: the definition layer of the tensor witness `t_×`

P31 §1 introduces, for a pure state `ψ` and a cut `S | Sᶜ`, the relation

> `corr(A, B)`: the reduced state `ρ_{AB}` is **not** a product, for `A ⊆ S`,
> `B ⊆ Sᶜ` disjoint,

and then defines the **tensor witness**

> `t_×(S) = min { |A| + |B| : corr(A, B) }`, with `t_× = ∞` when no pair is
> correlated (in particular for rank-one cuts).

This file builds exactly that definition layer on top of the existing reduced-state
infrastructure:

* `rhoUnionSplit ψ S A B hA hB hdisj`: the reduced state `ρ_{A ∪ B}`, reindexed by
  `ReducedStateFactor.unionRhoRowEquiv` so that rows and columns are indexed by
  pairs of assignments on `A` and on `B`;
* `CorrPair ψ S A B`: `corr(A, B)`, read through `RealignmentRank.Corr` as "the
  reindexed `ρ_{A ∪ B}` is not a single Kronecker product". The three side
  conditions `A ⊆ S`, `B ⊆ Sᶜ`, `Disjoint A B` are existentially quantified, which
  keeps the predicate independent of which proofs are supplied;
* `WitnessSizes ψ S` and `HasWitnessLe ψ S k`: the set of witness sizes and its
  "bounded witness" form, with monotonicity in `k`;
* `tx ψ S : WithTop ℕ`: the tensor witness. It is `Nat.find` of a witness size when
  a witness exists and `⊤` otherwise, so `t_× = ∞` is represented honestly;
* `not_corrPair_of_isRankOneCut` / `not_corrPair_of_cutRank_le_one`: a cut of rank
  at most one admits **no** correlated pair (P9.86 / the local factorisation);
* `corrPair_empty_left` / `corrPair_empty_right`: an empty side never gives a
  correlated pair (`ρ_{∅ ∪ B} = ρ_B` is trivially a product, after reindexing);
* `tx_le_of_corrPair`, `tx_le_iff_hasWitnessLe`, `tx_eq_top_iff`,
  `tx_eq_top_of_cutRank_le_one`, `not_hasWitnessLe_zero`.

Scope. This is the **definition layer only**. No upper or lower bound on `t_×` is
claimed; in particular the bound of P9.139 is not part of this file, and nothing
here mentions the causal cone, the simulation cost or any inventory row. The
converse direction `(∀ A B, ¬ corr(A, B)) → cutRank ≤ 1` is *not* formalized here
(the reverse implication of `isRankOneCut_iff_no_corr`); see the README for the
explicit list of open items. Nothing here duplicates or replaces
`RealignmentRank.Corr`, which remains the matrix-level criterion.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped ComplexConjugate BigOperators

noncomputable section

/-! ### The reduced state on `A ∪ B`, split along `A | B` -/

/-- **The reduced state on `A ∪ B`, split along `A | B`.** For `A ⊆ S`, `B ⊆ Sᶜ`
with `Disjoint A B`, the reduced state `ρ_{A ∪ B}` is reindexed by
`ReducedStateFactor.unionRhoRowEquiv`, so that its rows and columns are indexed by
pairs of assignments on `A` and on `B`. -/
def rhoUnionSplit {n : ℕ} (ψ : State n) (S A B : Finset (Fin n))
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B) :
    Matrix ((↥A → Bool) × (↥B → Bool)) ((↥A → Bool) × (↥B → Bool)) ℂ :=
  (rho ψ (A ∪ B)).submatrix (unionRhoRowEquiv hA hB hdisj).symm
    (unionRhoRowEquiv hA hB hdisj).symm

/-! ### The correlated-pair predicate `corr(A, B)` -/

/-- **`corr(A, B)` for a state and a cut.** The side conditions `A ⊆ S`,
`B ⊆ Sᶜ` and `Disjoint A B` are part of the predicate. The correlation itself is
`RealignmentRank.Corr` applied to the reindexed reduced state `ρ_{A ∪ B}`: it says
that `ρ_{A ∪ B}` is not a single Kronecker product across `A | B`.

The side conditions are existentially quantified so that the predicate does not
depend on the particular proof terms used to split the state. -/
def CorrPair {n : ℕ} (ψ : State n) (S A B : Finset (Fin n)) : Prop :=
  ∃ (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B),
    Corr (rhoUnionSplit ψ S A B hA hB hdisj)

/-- `corr(A, B)` unfolds to "not a single Kronecker product" of the reindexed
reduced state. -/
theorem corrPair_iff {n : ℕ} (ψ : State n) (S A B : Finset (Fin n)) :
    CorrPair ψ S A B ↔
      ∃ (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B),
        ¬ ∃ X : Matrix (↥A → Bool) (↥A → Bool) ℂ,
          ∃ Y : Matrix (↥B → Bool) (↥B → Bool) ℂ,
            rhoUnionSplit ψ S A B hA hB hdisj = kron X Y :=
  Iff.rfl

/-- **A rank-one cut admits no correlated pair.** This is the state-level form of
the local factorisation P9.86: if `IsRankOneCut ψ S`, then `ψ` is a product state
across `S | Sᶜ`, so for every `A ⊆ S`, `B ⊆ Sᶜ` the reduced state `ρ_{A ∪ B}`
factorises as a single Kronecker product. -/
theorem not_corr_rhoUnionSplit_of_isRankOneCut {n : ℕ} {ψ : State n}
    {S : Finset (Fin n)} (h : IsRankOneCut ψ S) {A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B) :
    ¬ Corr (rhoUnionSplit ψ S A B hA hB hdisj) := by
  obtain ⟨u, v, _hu, _hv, rfl⟩ := (isRankOneCut_iff_exists_productState ψ S).mp h
  intro hc
  exact hc ⟨rhoOn S u A, rhoOn (complFinset S) v B,
    rho_union_eq_kron_rhoOn u v hA hB hdisj⟩

/-- **A rank-one cut admits no correlated pair** (`CorrPair` form). -/
theorem not_corrPair_of_isRankOneCut {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (h : IsRankOneCut ψ S) (A B : Finset (Fin n)) : ¬ CorrPair ψ S A B := by
  rintro ⟨hA, hB, hdisj, hc⟩
  exact not_corr_rhoUnionSplit_of_isRankOneCut h hA hB hdisj hc

/-- **`corr(A, B)` read through the realignment rank criterion (P9.142).** The
predicate `CorrPair` is exactly "the realignment of the reindexed `ρ_{A ∪ B}` has
rank at least two", matching `RealignmentRank.corr_iff_two_le_rank_realign`. -/
theorem corrPair_iff_two_le_rank_realign {n : ℕ} (ψ : State n)
    (S A B : Finset (Fin n)) :
    CorrPair ψ S A B ↔
      ∃ (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B),
        2 ≤ (realign (rhoUnionSplit ψ S A B hA hB hdisj)).rank := by
  constructor
  · rintro ⟨hA, hB, hdisj, hc⟩
    exact ⟨hA, hB, hdisj, (corr_iff_two_le_rank_realign _).mp hc⟩
  · rintro ⟨hA, hB, hdisj, h⟩
    exact ⟨hA, hB, hdisj, (corr_iff_two_le_rank_realign _).mpr h⟩

/-- A rank-zero cut is the zero state: `cutRank ψ S = 0` forces `ψ = 0`. -/
theorem eq_zero_of_cutRank_eq_zero {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (h : cutRank ψ S = 0) : ψ = 0 := by
  have hM : cutMatrix ψ S = 0 := by
    by_contra hne
    have hpos : 1 ≤ (cutMatrix ψ S).rank :=
      Matrix.one_le_rank_iff_ne_zero.mpr hne
    rw [cutRank] at h
    omega
  funext x
  have hx := cutMatrix_apply_restrict (ψ := ψ) (S := S) x
  rw [hM] at hx
  simpa using hx.symm

/-- **A cut of rank at most one admits no correlated pair.** This covers both
`cutRank = 1` (a product state across the cut, hence local factorisation) and
`cutRank = 0` (the zero state, whose every reduced state is the zero matrix, a
Kronecker product of two zero matrices). -/
theorem not_corrPair_of_cutRank_le_one {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (h : cutRank ψ S ≤ 1) (A B : Finset (Fin n)) : ¬ CorrPair ψ S A B := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · -- rank zero: the state vanishes, so every reduced state is `0 = kron 0 0`
    have hψ : ψ = 0 := eq_zero_of_cutRank_eq_zero h0
    subst hψ
    rintro ⟨hA, hB, hdisj, hc⟩
    apply hc
    refine ⟨0, 0, ?_⟩
    funext p q
    simp [rhoUnionSplit, rho, kron]
  · exact not_corrPair_of_isRankOneCut h1 A B

/-! ### An empty side is never correlated -/

/-- The assignment space on an empty block is a subsingleton, so every matrix with
that block as one side is a Kronecker product. -/
lemma not_corr_of_subsingleton_fst {α β : Type*} [Subsingleton α] [Nonempty α]
    (M : Matrix (α × β) (α × β) ℂ) : ¬ Corr M := by
  classical
  let a₀ : α := Classical.arbitrary α
  intro hc
  refine hc ⟨fun _ _ => (1 : ℂ), fun b b' => M (a₀, b) (a₀, b'), ?_⟩
  funext p q
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  show M (a, b) (a', b') = (1 : ℂ) * M (a₀, b) (a₀, b')
  rw [one_mul, Subsingleton.elim a a₀, Subsingleton.elim a' a₀]

/-- The assignment space on an empty block is a subsingleton; the symmetric
version of `not_corr_of_subsingleton_fst`. -/
lemma not_corr_of_subsingleton_snd {α β : Type*} [Subsingleton β] [Nonempty β]
    (M : Matrix (α × β) (α × β) ℂ) : ¬ Corr M := by
  classical
  let b₀ : β := Classical.arbitrary β
  intro hc
  refine hc ⟨fun a a' => M (a, b₀) (a', b₀), fun _ _ => (1 : ℂ), ?_⟩
  funext p q
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  show M (a, b) (a', b') = M (a, b₀) (a', b₀) * (1 : ℂ)
  rw [mul_one, Subsingleton.elim b b₀, Subsingleton.elim b' b₀]

/-- Assignments on the empty finset form a subsingleton. -/
lemma subsingleton_bitFun_empty {n : ℕ} :
    Subsingleton (↥(∅ : Finset (Fin n)) → Bool) :=
  ⟨fun _ _ => funext fun x => (Finset.notMem_empty x.1 x.2).elim⟩

/-- The (unique) assignment on the empty finset. -/
lemma nonempty_bitFun_empty {n : ℕ} :
    Nonempty (↥(∅ : Finset (Fin n)) → Bool) :=
  ⟨fun x => (Finset.notMem_empty x.1 x.2).elim⟩

/-- **An empty left side is never correlated:** `ρ_{∅ ∪ B} = ρ_B` is a product
after the reindexing (the `A`-side carries a single assignment). -/
theorem corrPair_empty_left {n : ℕ} (ψ : State n) (S B : Finset (Fin n)) :
    ¬ CorrPair ψ S ∅ B := by
  rintro ⟨hA, hB, hdisj, hc⟩
  exact @not_corr_of_subsingleton_fst (↥(∅ : Finset (Fin n)) → Bool) (↥B → Bool)
    (subsingleton_bitFun_empty (n := n)) (nonempty_bitFun_empty (n := n)) _ hc

/-- **An empty right side is never correlated.** -/
theorem corrPair_empty_right {n : ℕ} (ψ : State n) (S A : Finset (Fin n)) :
    ¬ CorrPair ψ S A ∅ := by
  rintro ⟨hA, hB, hdisj, hc⟩
  exact @not_corr_of_subsingleton_snd (↥A → Bool) (↥(∅ : Finset (Fin n)) → Bool)
    (subsingleton_bitFun_empty (n := n)) (nonempty_bitFun_empty (n := n)) _ hc

/-! ### Witness sizes, the bounded predicate and `t_×` -/

/-- **The set of witness sizes** for the cut `S`: all `|A| + |B|` over correlated
pairs `A ⊆ S`, `B ⊆ Sᶜ` with `Disjoint A B`. -/
def WitnessSizes {n : ℕ} (ψ : State n) (S : Finset (Fin n)) : Set ℕ :=
  {k | ∃ A B : Finset (Fin n), CorrPair ψ S A B ∧ A.card + B.card = k}

/-- **Bounded witness predicate.** `HasWitnessLe ψ S k` says that some correlated
pair has total size at most `k`. This is the `k`-indexed form of `t_×(S) ≤ k`, and
it avoids `sInf` bookkeeping in downstream work. -/
def HasWitnessLe {n : ℕ} (ψ : State n) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ A B : Finset (Fin n), CorrPair ψ S A B ∧ A.card + B.card ≤ k

/-- `HasWitnessLe` is antitone in the bound: a witness of size `≤ k` is a witness
of size `≤ k'` for `k ≤ k'`. -/
theorem hasWitnessLe_mono {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    {k k' : ℕ} (h : HasWitnessLe ψ S k) (hkk : k ≤ k') :
    HasWitnessLe ψ S k' := by
  obtain ⟨A, B, hc, hle⟩ := h
  exact ⟨A, B, hc, le_trans hle hkk⟩

/-- The bounded-witness predicate is the bounded form of the witness-size set. -/
theorem hasWitnessLe_iff_exists_witnessSize {n : ℕ} (ψ : State n)
    (S : Finset (Fin n)) (k : ℕ) :
    HasWitnessLe ψ S k ↔ ∃ k' ∈ WitnessSizes ψ S, k' ≤ k := by
  constructor
  · rintro ⟨A, B, hc, hle⟩
    exact ⟨A.card + B.card, ⟨A, B, hc, rfl⟩, hle⟩
  · rintro ⟨k', ⟨A, B, hc, hk'⟩, hle⟩
    exact ⟨A, B, hc, hk'.le.trans hle⟩

/-- **The tensor witness `t_×(S)`.** It is the minimal total size `|A| + |B|` of a
correlated pair `A ⊆ S`, `B ⊆ Sᶜ`; when no pair is correlated (in particular for a
rank-one cut, and for the zero state) it is `⊤`, i.e. `∞`.

The value is `Nat.find` of a witness size: this keeps the "no witness" case
genuinely infinite instead of collapsing to `0` as `sInf ∅` would. -/
noncomputable def tx {n : ℕ} (ψ : State n) (S : Finset (Fin n)) : WithTop ℕ := by
  classical
  exact if h : ∃ k, k ∈ WitnessSizes ψ S then ((Nat.find h : ℕ) : WithTop ℕ) else ⊤

/-- `t_×(S)` is finite exactly when a witness exists, and then it is `Nat.find` of
the witness-size set. -/
theorem tx_of_exists_witnessSize {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (h : ∃ k, k ∈ WitnessSizes ψ S) :
    ∃ m : ℕ, m ∈ WitnessSizes ψ S ∧ tx ψ S = (m : WithTop ℕ) := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  unfold tx
  rw [dite_eq_left h]

/-- **`t_×(S) = ∞` exactly when no correlated pair exists.** -/
theorem tx_eq_top_iff {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    tx ψ S = ⊤ ↔ ¬ ∃ k, k ∈ WitnessSizes ψ S := by
  constructor
  · intro htop hex
    obtain ⟨m, _hm, htx⟩ := tx_of_exists_witnessSize hex
    rw [htx] at htop
    exact WithTop.coe_ne_top htop
  · intro h
    classical
    unfold tx
    rw [dite_eq_right h]

/-- **The defining property of `t_×`.** A correlated pair gives the upper bound
`t_×(S) ≤ |A| + |B|`. -/
theorem tx_le_of_corrPair {n : ℕ} {ψ : State n} {S A B : Finset (Fin n)}
    (h : CorrPair ψ S A B) :
    tx ψ S ≤ (A.card + B.card : WithTop ℕ) := by
  classical
  have hex : ∃ k, k ∈ WitnessSizes ψ S := ⟨_, ⟨A, B, h, rfl⟩⟩
  unfold tx
  rw [dite_eq_left hex]
  exact WithTop.coe_le_coe.mpr (Nat.find_min' (H := hex) ⟨A, B, h, rfl⟩)

/-- **`t_×(S) ≤ k` is exactly the bounded-witness predicate.** -/
theorem tx_le_iff_hasWitnessLe {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    (k : ℕ) : tx ψ S ≤ (k : WithTop ℕ) ↔ HasWitnessLe ψ S k := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ k', k' ∈ WitnessSizes ψ S
    · obtain ⟨m, hmW, htx⟩ := tx_of_exists_witnessSize hex
      rw [htx] at h
      have hle : m ≤ k := WithTop.coe_le_coe.mp h
      obtain ⟨A, B, hc, hcard⟩ := hmW
      exact ⟨A, B, hc, hcard.le.trans hle⟩
    · rw [(tx_eq_top_iff ψ S).mpr hex] at h
      exact absurd h (WithTop.not_top_le_coe k)
  · rintro ⟨A, B, hc, hle⟩
    exact le_trans (tx_le_of_corrPair hc) (WithTop.coe_le_coe.mpr hle)

/-- **No witness of size zero.** Both sides empty cannot be correlated, so the
witness sizes are positive. -/
theorem not_hasWitnessLe_zero {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    ¬ HasWitnessLe ψ S 0 := by
  rintro ⟨A, B, hc, h0⟩
  have hcard : A.card + B.card = 0 := Nat.le_zero.mp h0
  have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.add_eq_zero_iff.mp hcard).1
  subst hA
  exact corrPair_empty_left ψ S B hc

/-- **Cuts of rank at most one have no witness size at all.** -/
theorem not_mem_witnessSizes_of_cutRank_le_one {n : ℕ} {ψ : State n}
    {S : Finset (Fin n)} (h : cutRank ψ S ≤ 1) {k : ℕ} :
    k ∉ WitnessSizes ψ S := by
  rintro ⟨A, B, hc, _hk⟩
  exact not_corrPair_of_cutRank_le_one h A B hc

/-- **Cuts of rank at most one have infinite tensor witness**, the `t_× = ∞` case
of the definition. -/
theorem tx_eq_top_of_cutRank_le_one {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (h : cutRank ψ S ≤ 1) : tx ψ S = ⊤ := by
  rw [tx_eq_top_iff]
  rintro ⟨_k, A, B, hc, _hcard⟩
  exact not_corrPair_of_cutRank_le_one h A B hc

/-- **Rank-one cuts have infinite tensor witness.** -/
theorem tx_eq_top_of_isRankOneCut {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (h : IsRankOneCut ψ S) : tx ψ S = ⊤ :=
  tx_eq_top_of_cutRank_le_one h.le

end

end QuantumComplexityTheory.Shallow2DBoundary
