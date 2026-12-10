import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.CutRankCounterexample
import QuantumComplexityTheory.Shallow2DBoundary.FamilyProduct
import QuantumComplexityTheory.Shallow2DBoundary.StripRank

/-!

# shallow-2d formalization: the multi-block cut (PAPER v20, Lemma L5.2)

Lemma L5.2 of `PAPER-STRUCTURED-v20.md` §5.1: let the current state be a product
over a family of blocks, `|Ψ⟩ = ⊗_b |ψ_b⟩`, and let a global complete cut `C`
split every block `b` into `C ∩ b` and `b \ C`. If `|Ψ⟩` is a product across the
global cut `C`, then every block state `|ψ_b⟩` is a product across `C ∩ b`.

The Lean statement is phrased in terms of the cut family of `Basic.lean` and the
finite-family product state of `FamilyProduct.lean`. Write the family of blocks as
a `Finset (Finset (Fin n))` that is pairwise disjoint and covers the register,
write the state as `familyProductState P φ`, and read "product across the global
cut `C`" as `IsRankOneCut ψ C`. The conclusion is
`∀ b ∈ P, IsRankOneCutOn b (φ b) (C ∩ b)`, i.e. each local factor has a rank-one
cut at `C ∩ b` inside `b`.

The proof is the rank argument of the source document, with the tensor product of
cut matrices already available as `StripRank.cutRank_familyProductState_general`:

* `IsRankOneCut ψ C` says `cutRank ψ C = 1`;
* the product formula says `cutRank ψ C = ∏ b ∈ P, cutRankOn b (φ b) (C ∩ b)`;
* hence the product of the local cut ranks is `1`; in `ℕ` every factor of a
  product equal to `1` divides `1`, so every factor equals `1` (`Nat.dvd_one`);
* that is exactly `∀ b ∈ P, IsRankOneCutOn b (φ b) (C ∩ b)`.

No positivity hypothesis on the local factors is needed: the divisibility step
already excludes a zero factor. The two auxiliary lemmas below record the
alternative route through positivity, `cutRankOn_pos_of_ne_zero` (a nonzero local
state has cut rank at least one) and
`local_factor_ne_zero_of_familyProductState_ne_zero` (a nonzero product state has
nonzero local factors), so that the source's "each factor is a positive integer"
reading is available as well.

The file also records the converse `isRankOneCut_familyProductState_of_forall_isRankOneCutOn`
(all local cuts product ⟹ global cut product) and the two-block special case
`isRankOneCutOn_twoStrip_of_isRankOneCut`. It does not treat the guillotine
theorem `T5.1`, the representation-cost hierarchy, the density-matrix/partial-trace
route, or the identification of the local factors with individual sub-circuits.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

variable {n : ℕ}

/-! ### Positivity of a local cut rank

The source proof reads the product formula as "a product of positive integers is
one, so every factor is one". For a nonzero local state the cut rank is indeed
positive, and a nonzero family product state has nonzero local factors; the main
theorem below does not need either fact, since divisibility by `1` suffices. -/

/-- **A nonzero state on a block has positive cut rank** at every cut `T ⊆ C` of
that block: some entry of the cut matrix is nonzero. -/
theorem cutRankOn_pos_of_ne_zero {C T : Finset (Fin n)} (hT : T ⊆ C)
    {σ : (↥C → Bool) → ℂ} (hσ : σ ≠ 0) : 0 < cutRankOn C σ T := by
  classical
  -- a nonzero state takes a nonzero value somewhere
  obtain ⟨y, hy⟩ : ∃ y : ↥C → Bool, σ y ≠ 0 := by
    by_contra h
    exact hσ (funext fun y => not_not.mp (not_exists.mp h y))
  -- evaluate the cut matrix at the two pieces of `y`
  unfold cutRankOn
  refine rank_pos_of_exists_ne (M := cutMatrixOn C σ T)
    ⟨fun q : ↥T => y ⟨q.1, hT q.2⟩,
     fun q : ↥(relCompl C T) => y ⟨q.1, (mem_relCompl.mp q.2).1⟩, ?_⟩
  show σ (joinAssign C T (fun q : ↥T => y ⟨q.1, hT q.2⟩)
    (fun q : ↥(relCompl C T) => y ⟨q.1, (mem_relCompl.mp q.2).1⟩)) ≠ 0
  rw [← eq_joinAssign hT y]
  exact hy

/-- **A nonzero family product state has nonzero local factors.** Only this
direction holds: a local factor may vanish at some assignment while the product
state is still nonzero elsewhere. -/
theorem local_factor_ne_zero_of_familyProductState_ne_zero
    {P : Finset (Finset (Fin n))}
    {φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ}
    (h : familyProductState P φ ≠ 0) :
    ∀ b ∈ P, φ b ≠ 0 := by
  classical
  intro b hb hφ
  apply h
  funext x
  rw [familyProductState_apply]
  exact Finset.prod_eq_zero hb (by simp [hφ])

/-! ### The multi-block cut (L5.2) -/

/-- **PAPER v20, Lemma L5.2 (multi-block cut).** Let `P` be a pairwise disjoint
family of blocks covering the register and let `ψ = familyProductState P φ` be a
product of one local factor per block. If `ψ` is a product across the global cut
`C` (a rank-one cut matrix), then every block factor `φ b` is a product across
`C ∩ b` inside `b`: `IsRankOneCutOn b (φ b) (C ∩ b)`.

Only pairwise disjointness of `P` is used by the rank product; the covering
hypothesis is part of the source statement and is kept in the interface. -/
theorem isRankOneCutOn_of_isRankOneCut_familyProductState
    {P : Finset (Finset (Fin n))}
    {φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ} {C : Finset (Fin n)}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (_hcover : P.biUnion id = Finset.univ)
    (hψ : IsRankOneCut (familyProductState P φ) C) :
    ∀ b ∈ P, IsRankOneCutOn b (φ b) (C ∩ b) := by
  classical
  intro b hb
  -- the global cut rank is the product of the local cut ranks
  have hprod : (∏ A ∈ P, cutRankOn A (φ A) (C ∩ A)) = 1 := by
    rw [← cutRank_familyProductState_general P hdisj φ C]
    exact hψ
  -- a factor of a natural-number product equal to one divides one, hence is one
  unfold IsRankOneCutOn
  exact Nat.dvd_one.mp
    (hprod ▸ Finset.dvd_prod_of_mem (fun A => cutRankOn A (φ A) (C ∩ A)) hb)

/-- **L5.2, product form.** Under the hypotheses of
`isRankOneCutOn_of_isRankOneCut_familyProductState`, every block factor splits
into a nonzero factor on `C ∩ b` and a nonzero factor on `b \ C`, evaluated at the
two pieces of an assignment on `b`. This is the amplitude form of
`|ψ_b⟩ = |u_b⟩ ⊗ |v_b⟩` across `C ∩ b`. -/
theorem exists_block_factors_of_isRankOneCut_familyProductState
    {P : Finset (Finset (Fin n))}
    {φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ} {C : Finset (Fin n)}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (hψ : IsRankOneCut (familyProductState P φ) C) :
    ∀ b ∈ P, ∃ (u : (↥(C ∩ b) → Bool) → ℂ)
        (v : (↥(relCompl b (C ∩ b)) → Bool) → ℂ),
      u ≠ 0 ∧ v ≠ 0 ∧ ∀ y : ↥b → Bool,
        φ b y = u (fun q : ↥(C ∩ b) => y ⟨q.1, (Finset.mem_inter.mp q.2).2⟩) *
          v (fun q : ↥(relCompl b (C ∩ b)) => y ⟨q.1, (mem_relCompl.mp q.2).1⟩) := by
  intro b hb
  exact exists_factors_of_cutRankOn_eq_one (C := b) (T := C ∩ b)
    Finset.inter_subset_right
    (isRankOneCutOn_of_isRankOneCut_familyProductState hdisj hcover hψ b hb)

/-- **The converse of L5.2.** If every block factor is a product across `C ∩ b`,
then the global state is a product across `C`. Together with
`isRankOneCutOn_of_isRankOneCut_familyProductState` this says that, for a family
product state, the global cut and all the local cuts `C ∩ b` are product at the
same time. -/
theorem isRankOneCut_familyProductState_of_forall_isRankOneCutOn
    {P : Finset (Finset (Fin n))}
    {φ : (A : Finset (Fin n)) → (↥A → Bool) → ℂ} {C : Finset (Fin n)}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (h : ∀ b ∈ P, IsRankOneCutOn b (φ b) (C ∩ b)) :
    IsRankOneCut (familyProductState P φ) C := by
  show cutRank (familyProductState P φ) C = 1
  rw [cutRank_familyProductState_general P hdisj φ C]
  exact Finset.prod_eq_one fun b hb => h b hb

/-! ### The two-block special case

For two disjoint blocks the global rank identity is `cutRank_twoStrip_general`,
and the same divisibility argument gives the local cuts. This is the `|P| = 2`
instance of L5.2 with the block family written in the `twoStripState` form of
`StripRank.lean`. -/

/-- **L5.2 for two blocks.** If a two-block product state is a product across the
global cut `C`, then each of the two blocks is a product across its part of the
cut. -/
theorem isRankOneCutOn_twoStrip_of_isRankOneCut {R1 R2 : Finset (Fin n)}
    (hdisj : Disjoint R1 R2)
    {φ1 : (↥R1 → Bool) → ℂ} {φ2 : (↥R2 → Bool) → ℂ} {C : Finset (Fin n)}
    (hψ : IsRankOneCut (twoStripState R1 R2 φ1 φ2) C) :
    IsRankOneCutOn R1 φ1 (C ∩ R1) ∧ IsRankOneCutOn R2 φ2 (C ∩ R2) := by
  have hprod : cutRankOn R1 φ1 (C ∩ R1) * cutRankOn R2 φ2 (C ∩ R2) = 1 := by
    rw [← cutRank_twoStrip_general hdisj φ1 φ2 C]
    exact hψ
  constructor
  · exact Nat.dvd_one.mp (hprod ▸ dvd_mul_right _ _)
  · exact Nat.dvd_one.mp (hprod ▸ dvd_mul_left _ _)

/-! ### Non-vacuity of the hypotheses

The constant state on two qubits is a product across every cut and is the family
product state over the two singleton blocks with local factors `1`; the main
theorem therefore applies to it. This only checks that the hypotheses are
simultaneously satisfiable, not that the conclusion is sharp. -/

example :
    IsRankOneCutOn ({0} : Finset (Fin 2)) (fun _ => (1 : ℂ))
      (({0} : Finset (Fin 2)) ∩ {0}) := by
  have hstate : familyProductState
      ({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2)))
      (fun _ _ => (1 : ℂ)) = fun _ : BitString 2 => (1 : ℂ) := by
    funext x
    rw [familyProductState_apply]
    simp
  have hρ : IsRankOneCut (familyProductState
      ({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2)))
      (fun _ _ => (1 : ℂ))) ({0} : Finset (Fin 2)) := by
    rw [hstate]
    exact cutRank_const_one {0}
  exact isRankOneCutOn_of_isRankOneCut_familyProductState
    (P := ({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))))
    (φ := fun _ _ => (1 : ℂ)) (C := ({0} : Finset (Fin 2)))
    (by decide) (by decide) hρ {0} (by simp)

end

end QuantumComplexityTheory.Shallow2DBoundary
