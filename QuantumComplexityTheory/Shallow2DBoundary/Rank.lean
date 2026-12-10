import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic

/-!

# shallow-2d formalization: cut rank under complement, intersection and union

The cut family of a state is indexed by boundary sets `S : Finset (Fin n)`, and
`cutMatrix ψ S` has rows indexed by the assignments on `S` and columns indexed by
the assignments on the complement of `S`. Passing from `S` to `Sᶜ` therefore
swaps the two index sets, i.e. transposes the cut matrix. Since `Matrix.rank` is
invariant under transposition, the cut rank is invariant under complementation
(`cutRank_compl`), and `IsRankOneCut` is closed under complementation
(`isRankOneCut_compl`).

These are the complement and intersection closure properties of P30-1
(the research draft, Theorem P30-1).
This file proves the complement property (`cutRank_compl`, `isRankOneCut_compl`),
the **general intersection** property (`isRankOneCut_inter`), the disjoint union
property (`isRankOneCut_union_of_disjoint`) and, as a corollary of intersection
and complementation, the general union property (`isRankOneCut_union`). The
nested, disjoint and three-qubit-overlap intersection cases are also recorded as
separate lemmas; they are covered by the general statement.

On top of these, the file derives the remaining Boolean operations: set difference
(`isRankOneCut_sdiff`), symmetric difference (`isRankOneCut_symmDiff`) and finite
union (`isRankOneCut_biUnion`, `isRankOneCut_biUnion_of_nonempty`). The resulting
closure laws are packaged as a definition-level structure `IsBooleanCutFamily` and
instantiated for the cut family `cutFamily ψ = {S | IsRankOneCut ψ S}` of a
nonzero state (`isBooleanCutFamily_cutFamily`).

Not claimed here: the block decomposition of P30-1(3), its uniqueness, the
resulting cardinality `|F| = 2^b`, and any use of the Boolean structure beyond
the closure operations listed above.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### Complementing the cut

The two index finsets of `cutMatrix ψ S` are `S` and
`Finset.univ.filter (fun q => q ∉ S)`. For the complementary cut they are `Sᶜ`
and `Finset.univ.filter (fun q => q ∉ Sᶜ)`. The first is `Sᶜ = univ \ S`, an
`SDiff`-based encoding, while `cutMatrix` uses the equivalent `filter`
description; the two are propositionally (not definitionally) equal. We therefore
identify the complementary cut matrix with the transpose of the original one up
to a reindexing by the equivalences induced by these `Finset` equalities.
-/

/-- The complement of a finset is the filter of the elements outside it. -/
lemma compl_eq_filter_notMem {n : ℕ} (S : Finset (Fin n)) :
    Sᶜ = Finset.univ.filter (fun q : Fin n => q ∉ S) := by
  rw [Finset.compl_eq_univ_sdiff, Finset.sdiff_eq_filter]

/-- The elements outside the complement of `S` are exactly the elements of `S`. -/
lemma filter_notMem_compl {n : ℕ} (S : Finset (Fin n)) :
    Finset.univ.filter (fun q : Fin n => q ∉ Sᶜ) = S := by
  ext q
  simp

/-- Families of bits on a finset are equivalent to families on any equal finset. -/
def bitFunEquivOfEq {α : Type*} (A B : Finset α) (h : A = B) :
    (↥A → Bool) ≃ (↥B → Bool) where
  toFun f x := f ⟨x.1, by rw [h]; exact x.2⟩
  invFun f x := f ⟨x.1, by rw [← h]; exact x.2⟩
  left_inv f := by funext x; exact congrArg f (Subtype.ext rfl)
  right_inv f := by funext x; exact congrArg f (Subtype.ext rfl)

@[simp]
lemma bitFunEquivOfEq_apply {α : Type*} {A B : Finset α} (h : A = B)
    (f : ↥A → Bool) (x : ↥B) :
    bitFunEquivOfEq A B h f x = f ⟨x.1, by rw [h]; exact x.2⟩ :=
  rfl

lemma bitFunEquivOfEq_symm_apply {α : Type*} {A B : Finset α} (h : A = B)
    (f : ↥B → Bool) (x : ↥A) :
    (bitFunEquivOfEq A B h).symm f x = f ⟨x.1, h ▸ x.2⟩ :=
  congrArg f (Subtype.ext rfl)

/-- The cut matrix of the complementary cut is the transpose of the cut matrix,
after reindexing the two index sets of the transpose along the identifications
`Finset.univ.filter (fun q => q ∉ S) = Sᶜ` and
`Finset.univ.filter (fun q => q ∉ Sᶜ) = S`. -/
theorem cutMatrix_compl_reindex {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    cutMatrix ψ Sᶜ =
      (cutMatrix ψ S).transpose.reindex
        (bitFunEquivOfEq _ Sᶜ (compl_eq_filter_notMem S).symm)
        (bitFunEquivOfEq _ (Finset.univ.filter (fun q : Fin n => q ∉ Sᶜ))
          (filter_notMem_compl S).symm) := by
  funext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply, cutMatrix]
  congr 1
  funext q
  by_cases hq : q ∈ S
  · rw [dite_eq_right (by simp [hq]), dite_eq_left hq, bitFunEquivOfEq_symm_apply]
  · rw [dite_eq_left (by simp [hq]), dite_eq_right hq, bitFunEquivOfEq_symm_apply]

/-- **The cut rank is invariant under complementation.** -/
theorem cutRank_compl {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    cutRank ψ S = cutRank ψ Sᶜ := by
  unfold cutRank
  rw [cutMatrix_compl_reindex, Matrix.rank_reindex, Matrix.rank_transpose]

/-- **`IsRankOneCut` is closed under complementation.** -/
theorem isRankOneCut_compl {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (h : IsRankOneCut ψ S) : IsRankOneCut ψ Sᶜ := by
  unfold IsRankOneCut at *
  rw [← cutRank_compl]
  exact h

/-- Complementing twice returns the original cut rank. -/
theorem cutRank_compl_compl {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    cutRank ψ Sᶜᶜ = cutRank ψ S :=
  (cutRank_compl ψ Sᶜ).symm.trans (cutRank_compl ψ S).symm

/-- The rank-one cut property is invariant under complementation. -/
theorem isRankOneCut_compl_iff {n : ℕ} {ψ : State n} {S : Finset (Fin n)} :
    IsRankOneCut ψ Sᶜ ↔ IsRankOneCut ψ S :=
  ⟨fun h => by
    have h' : IsRankOneCut ψ Sᶜᶜ := isRankOneCut_compl h
    simpa using h', isRankOneCut_compl⟩

/-! ### Product form of a rank-one cut

A rank-one cut at `S` says exactly that the state is a product state across the
cut `S | Sᶜ` with nonzero factors. This is the "forward" matrix form of Theorem
P30-1(1) and is used below to analyze the intersection property.
-/

/-- The cut matrix at `S` evaluated at the two restrictions of a fixed bit string
reads off the amplitude of that string. -/
lemma cutMatrix_apply_restrict {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (x : BitString n) :
    cutMatrix ψ S (fun q => x q.1)
      (fun q => x q.1) = ψ x := by
  simp only [cutMatrix]
  congr 1
  funext q
  by_cases hq : q ∈ S <;> simp [hq]

/-- An outer product of two nonzero vectors is a nonzero matrix. -/
lemma vecMulVec_ne_zero {m n : Type*} (u : m → ℂ) (v : n → ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0) : Matrix.vecMulVec u v ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hv
  have h0 := congrFun (congrFun h a) b
  simp only [Matrix.vecMulVec_apply] at h0
  exact mul_ne_zero ha hb h0

/-- A rank-one cut is exactly a product state across that cut, with nonzero
factors. -/
theorem isRankOneCut_iff_exists_productState {n : ℕ} (ψ : State n)
    (S : Finset (Fin n)) :
    IsRankOneCut ψ S ↔
      ∃ (u : (↥S → Bool) → ℂ)
        (v : (↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) → ℂ),
        u ≠ 0 ∧ v ≠ 0 ∧ ψ = productState S u v := by
  constructor
  · intro h
    have hrank : (cutMatrix ψ S).rank = 1 := h
    obtain ⟨u, v, huv⟩ := exists_vecMulVec_of_rank_eq_one (cutMatrix ψ S) hrank
    have hMne : Matrix.vecMulVec u v ≠ 0 := by
      rw [← huv]
      intro h0
      rw [h0, Matrix.rank_zero] at hrank
      exact Nat.zero_ne_one hrank
    refine ⟨u, v, ?_, ?_, ?_⟩
    · intro hu
      apply hMne
      rw [hu]
      ext a b
      simp [Matrix.vecMulVec_apply]
    · intro hv
      apply hMne
      rw [hv]
      ext a b
      simp [Matrix.vecMulVec_apply]
    · funext x
      have hx := congrFun (congrFun huv (fun q => x q.1)) (fun q => x q.1)
      rw [cutMatrix_apply_restrict] at hx
      simp only [productState]
      rw [hx, Matrix.vecMulVec_apply]
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact isRankOneCut_productState S u v hu hv

/-- A rank-one cut forces a nonzero state. -/
theorem ne_zero_of_isRankOneCut {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (h : IsRankOneCut ψ S) : ψ ≠ 0 := by
  intro h0
  have hM : cutMatrix ψ S = 0 := by
    funext a b
    simp [cutMatrix, h0]
  rw [IsRankOneCut, cutRank, hM, Matrix.rank_zero] at h
  exact Nat.zero_ne_one h

/-! ### The empty cut

The cut at `∅` is the whole state seen as a single-row matrix, so it has rank one
exactly when the state is nonzero.
-/

/-- Every assignment on the complement of the empty finset is the restriction of a
bit string. -/
lemma emptyAssign_surjective {n : ℕ} :
    Function.Surjective
      (fun b : (↥(Finset.univ.filter (fun q : Fin n => q ∉ (∅ : Finset (Fin n)))) → Bool) =>
        fun q : Fin n => b ⟨q, by simp⟩) := by
  intro x
  exact ⟨fun q => x q.1, by funext q; simp⟩

/-- **The empty cut has rank one for every nonzero state.** -/
theorem cutRank_empty {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) :
    cutRank ψ (∅ : Finset (Fin n)) = 1 := by
  unfold cutRank
  have hM : cutMatrix ψ (∅ : Finset (Fin n)) =
      Matrix.vecMulVec
        (fun _ : (↥(∅ : Finset (Fin n)) → Bool) => (1 : ℂ))
        (fun b : (↥(Finset.univ.filter (fun q : Fin n =>
            q ∉ (∅ : Finset (Fin n)))) → Bool) => ψ (fun q => b ⟨q, by simp⟩)) := by
    funext a b
    simp [cutMatrix, Matrix.vecMulVec_apply]
  rw [hM]
  refine rank_vecMulVec_eq_one _ _ ?_ ?_
  · intro h
    have h0 := congrFun h
      (fun x : ↥(∅ : Finset (Fin n)) => absurd x.2 (Finset.notMem_empty x.1))
    exact one_ne_zero h0
  · intro h
    apply hψ
    funext x
    obtain ⟨b, hb⟩ := emptyAssign_surjective (n := n) x
    have h0 : ψ (fun q => b ⟨q, by simp⟩) = 0 := congrFun h b
    rw [← hb]
    exact h0

/-- **The empty cut is rank one exactly for nonzero states.** -/
theorem isRankOneCut_empty_iff {n : ℕ} (ψ : State n) :
    IsRankOneCut ψ (∅ : Finset (Fin n)) ↔ ψ ≠ 0 :=
  ⟨ne_zero_of_isRankOneCut, cutRank_empty⟩

/-! ### Intersection: special cases

The general intersection statement is proved at the end of this file
(`isRankOneCut_inter`), by an elementary factorization argument that avoids
partial traces. The special cases recorded first are: nested cuts (where `S ∩ T`
is one of the two sets), disjoint cuts (where `S ∩ T = ∅` and the empty-cut
computation applies), and one genuinely overlapping instance on a three-qubit
register. They remain as separate lemmas even though the general theorem covers
them.

Source proof of the general statement (P30-1, §2.1): with the four blocks
`A = S ∩ T`, `B = S \ T`, `C = T \ S`, `D = [n] \ (S ∪ T)`, the cut at `S`
exhibits `ψ = φ_{AB} ⊗ χ_{CD}` and the cut at `T` exhibits `ψ = α_{AC} ⊗ β_{BD}`;
tracing out and using that a tensor product of positive operators is rank one iff
both factors are, gives `ψ = α_A ⊗ α_C ⊗ β_B ⊗ β_D`. That partial-trace route is
not formalized; the proof below reaches the same conclusion by factoring directly
through a nonzero reference column.
-/

/-- **Intersection of nested cuts.** If `T ⊆ S` then `S ∩ T = T`, so the
intersection cut is rank one whenever `T` is. -/
theorem isRankOneCut_inter_of_subset {n : ℕ} {ψ : State n} {S T : Finset (Fin n)}
    (_hS : IsRankOneCut ψ S) (hT : IsRankOneCut ψ T) (hTS : T ⊆ S) :
    IsRankOneCut ψ (S ∩ T) := by
  rwa [Finset.inter_eq_right.mpr hTS]

/-- **Intersection of disjoint cuts.** If `S` and `T` are disjoint then
`S ∩ T = ∅`, and the empty cut is rank one because `ψ ≠ 0`. -/
theorem isRankOneCut_inter_of_disjoint {n : ℕ} {ψ : State n} {S T : Finset (Fin n)}
    (hS : IsRankOneCut ψ S) (_hT : IsRankOneCut ψ T) (hd : Disjoint S T) :
    IsRankOneCut ψ (S ∩ T) := by
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd]
  exact cutRank_empty (ne_zero_of_isRankOneCut hS)

/-- The cut `S` intersected with its complement: an instance of the intersection
property in which the intersection is empty. -/
theorem isRankOneCut_inter_compl {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (h : IsRankOneCut ψ S) : IsRankOneCut ψ (S ∩ Sᶜ) := by
  rw [Finset.inter_compl]
  exact cutRank_empty (ne_zero_of_isRankOneCut h)

/-! #### A three-qubit overlapping instance

The smallest instance of the intersection property in which `S` and `T` are
neither nested nor disjoint is `S = {0,1}`, `T = {1,2}` on a three-qubit
register, with intersection `A = {1}`. In the block notation of P30-1 this is
`A = {1}`, `B = S \ T = {0}`, `C = T \ S = {2}`, `D = ∅`.

Write `u`, `v` for the rank-one factorization of the cut at `S` and `u'`, `v'`
for the one at `T`. Choosing a column `b0` of the `S`-cut with `v b0 ≠ 0` and
writing `y` for the string `x` with coordinate `2` set to the value dictated by
`b0`, the two factorizations of `y` give

`u (x|S) * v b0 = u' (y|T) * v' (x|C)`,

hence `ψ x = u (x|S) * v (x|Sᶜ) = [u' (y|T)] * [v' (x|C) * v (x|Sᶜ) / v b0]`,
which factors `ψ` across the cut `A | Aᶜ` and exhibits it as a product state.
-/

/-- The cut `S = {0, 1}` of the three-qubit register (blocks `A ∪ B`). -/
abbrev cutS : Finset (Fin 3) := {0, 1}

/-- The cut `T = {1, 2}` of the three-qubit register (blocks `A ∪ C`). -/
abbrev cutT : Finset (Fin 3) := {1, 2}

/-- The intersection block `A = {1} = S ∩ T`. -/
abbrev cutA : Finset (Fin 3) := {1}

/-- The block `C = Sᶜ = {2}`. -/
abbrev cutC : Finset (Fin 3) := Finset.univ.filter (fun q : Fin 3 => q ∉ cutS)

/-- The block `B = Tᶜ = {0}`. -/
abbrev cutB : Finset (Fin 3) := Finset.univ.filter (fun q : Fin 3 => q ∉ cutT)

/-- The block `B ∪ C = {0, 2} = Aᶜ`. -/
abbrev cutBC : Finset (Fin 3) := Finset.univ.filter (fun q : Fin 3 => q ∉ cutA)

lemma ne_two_of_mem_cutS {q : Fin 3} (h : q ∈ cutS) : q ≠ 2 := by
  simp only [cutS, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl <;> decide

lemma eq_two_of_mem_cutC {q : Fin 3} (h : q ∈ cutC) : q = 2 := by
  have h' : q ≠ 0 ∧ q ≠ 1 := by simpa [cutC, cutS] using h
  fin_cases q <;> simp_all

lemma eq_zero_of_mem_cutB {q : Fin 3} (h : q ∈ cutB) : q = 0 := by
  have h' : q ≠ 1 ∧ q ≠ 2 := by simpa [cutB, cutT] using h
  fin_cases q <;> simp_all

/-- **Intersection of two overlapping cuts on three qubits.** The cuts
`S = {0,1}` and `T = {1,2}` share the single qubit `1`; both being rank one, so
is their intersection. -/
theorem isRankOneCut_inter_of_overlap (ψ : State 3)
    (hS : IsRankOneCut ψ cutS) (hT : IsRankOneCut ψ cutT) :
    IsRankOneCut ψ (cutS ∩ cutT) := by
  have hI : cutS ∩ cutT = cutA := by decide
  rw [hI, isRankOneCut_iff_exists_productState]
  obtain ⟨u, v, _hu, hv, hψS⟩ := (isRankOneCut_iff_exists_productState ψ cutS).mp hS
  obtain ⟨u', v', _hu', _hv', hψT⟩ := (isRankOneCut_iff_exists_productState ψ cutT).mp hT
  have hSx : ∀ x : BitString 3,
      ψ x = u (fun q : ↥cutS => x q.1) * v (fun q : ↥cutC => x q.1) := by
    intro x
    rw [hψS]
    rfl
  have hTx : ∀ x : BitString 3,
      ψ x = u' (fun q : ↥cutT => x q.1) * v' (fun q : ↥cutB => x q.1) := by
    intro x
    rw [hψT]
    rfl
  -- a nonzero column of the `S`-cut: the reference value of the `C` block
  obtain ⟨b0, hb0⟩ : ∃ b0 : ↥cutC → Bool, v b0 ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hv (funext fun b => hc b)
  set b2 : Bool := b0 ⟨2, by simp [cutC, cutS]⟩ with hb2
  have hb0eq : b0 = fun _ : ↥cutC => b2 := by
    funext q
    rw [hb2]
    congr 1
    exact Subtype.ext (eq_two_of_mem_cutC q.2)
  -- the factor carried by the `A` block, and the one carried by `B ∪ C`
  let fillT : (↥cutA → Bool) → (↥cutT → Bool) :=
    fun a q => if (q : Fin 3) = 1 then a ⟨1, by simp [cutA]⟩ else b2
  let U : (↥cutA → Bool) → ℂ := fun a => u' (fillT a)
  let V : (↥cutBC → Bool) → ℂ :=
    fun b => v' (fun q : ↥cutB => b ⟨0, by simp [cutBC, cutA]⟩) *
      (v (fun q : ↥cutC => b ⟨2, by simp [cutBC, cutA]⟩) / v b0)
  have hUV : ψ = productState cutA U V := by
    funext x
    set y : BitString 3 := Function.update x 2 b2 with hy
    have hA : (fun q : ↥cutS => y q.1) = (fun q : ↥cutS => x q.1) := by
      funext q
      have hq : (q : Fin 3) ≠ 2 := ne_two_of_mem_cutS q.2
      simp [hy, hq]
    have hB : (fun q : ↥cutC => y q.1) = b0 := by
      funext q
      have hq : (q : Fin 3) = 2 := eq_two_of_mem_cutC q.2
      rw [hb0eq]
      simp [hy, hq]
    have hC : (fun q : ↥cutT => y q.1) = fillT (fun q : ↥cutA => x q.1) := by
      funext q
      by_cases hq1 : (q : Fin 3) = 1
      · simp [hy, hq1, fillT]
      · have hmem : (q : Fin 3) = 1 ∨ (q : Fin 3) = 2 := by
          have hmem' : (q : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := q.2
          rw [Finset.mem_insert, Finset.mem_singleton] at hmem'
          exact hmem'
        have hq2 : (q : Fin 3) = 2 := by
          rcases hmem with h | h
          · exact absurd h hq1
          · exact h
        simp [hy, hq2, fillT]
    have hD : (fun q : ↥cutB => y q.1) = (fun q : ↥cutB => x q.1) := by
      funext q
      have hq : (q : Fin 3) = 0 := eq_zero_of_mem_cutB q.2
      have hq2 : (q : Fin 3) ≠ 2 := by rw [hq]; decide
      simp [hy, hq2]
    have hE0 : (fun q : ↥cutB => (fun r : ↥cutBC => x r.1) ⟨0, by simp [cutBC, cutA]⟩)
        = (fun q : ↥cutB => x q.1) := by
      funext q
      have hq : (q : Fin 3) = 0 := eq_zero_of_mem_cutB q.2
      simp [hq]
    have hE2 : (fun q : ↥cutC => (fun r : ↥cutBC => x r.1) ⟨2, by simp [cutBC, cutA]⟩)
        = (fun q : ↥cutC => x q.1) := by
      funext q
      have hq : (q : Fin 3) = 2 := eq_two_of_mem_cutC q.2
      simp [hq]
    calc ψ x = u (fun q : ↥cutS => x q.1) * v (fun q : ↥cutC => x q.1) := hSx x
      _ = (u (fun q : ↥cutS => y q.1) * v (fun q : ↥cutC => y q.1)) *
            (v (fun q : ↥cutC => x q.1) / v b0) := by
          rw [hA, hB]
          field_simp
      _ = ψ y * (v (fun q : ↥cutC => x q.1) / v b0) := by rw [hSx y]
      _ = (u' (fun q : ↥cutT => y q.1) * v' (fun q : ↥cutB => y q.1)) *
            (v (fun q : ↥cutC => x q.1) / v b0) := by rw [hTx y]
      _ = U (fun q : ↥cutA => x q.1) * V (fun q : ↥cutBC => x q.1) := by
          rw [hC, hD, ← hE0, ← hE2]
          simp only [U, V]
          ring
  have hψne : ψ ≠ 0 := ne_zero_of_isRankOneCut hS
  have hU : U ≠ 0 := by
    intro h0
    apply hψne
    rw [hUV]
    funext x
    simp [productState, h0]
  have hV : V ≠ 0 := by
    intro h0
    apply hψne
    rw [hUV]
    funext x
    simp [productState, h0]
  exact ⟨U, V, hU, hV, hUV⟩

/-! ### General intersection, disjoint union and general union

The special cases above are superseded by the following general results. The
proof of `isRankOneCut_inter` uses the product form of a rank-one cut on each of
the two cuts together with a nonzero reference column of the `S`-cut, and avoids
partial traces entirely.

In the block notation `A = S ∩ T`, `B = S \ T`, `C = T \ S`, `D = [n] \ (S ∪ T)`,
the cut at `S` gives `ψ = u_{AB} · v_{CD}` and the cut at `T` gives
`ψ = u'_{AC} · v'_{BD}`.  For a bit string `x`, let `y` agree with `x` on `S` and
with a nonzero column `b0` of the `S`-cut on `Sᶜ`.  Then

`ψ x = ψ y · v(x_{CD}) / v b0 = u'(y_{AC}) · v'(y_{BD}) · v(x_{CD}) / v b0`,

which exhibits `ψ` as a product state across `A | Aᶜ`.  For the disjoint union the
cuts split the register into `S`, `T` and the remainder `R`; a nonzero reference
value `s0` of the `S`-cut combined with the `T`-cut factorization yields
`ψ x = u(x_S) · u'(x_T) · v'(s0, x_R) / u s0`.
-/

/-- The complement positions of a cut, in the `filter` form used by `cutMatrix`. -/
def complFinset {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun q => q ∉ S)

@[simp] lemma mem_complFinset {n : ℕ} {S : Finset (Fin n)} {q : Fin n} :
    q ∈ complFinset S ↔ q ∉ S := by
  simp [complFinset]

lemma mem_complFinset_of_notMem {n : ℕ} {S : Finset (Fin n)} {q : Fin n}
    (h : q ∉ S) : q ∈ complFinset S := by
  simpa only [mem_complFinset]

lemma mem_complFinset_inter_of_notMem_left {n : ℕ} {S T : Finset (Fin n)} {q : Fin n}
    (h : q ∉ T) : q ∈ complFinset (S ∩ T) := by
  simp only [mem_complFinset]
  intro hST
  exact h (Finset.mem_inter.mp hST).2

lemma mem_complFinset_inter_of_notMem_right {n : ℕ} {S T : Finset (Fin n)} {q : Fin n}
    (h : q ∉ S) : q ∈ complFinset (S ∩ T) := by
  simp only [mem_complFinset]
  intro hST
  exact h (Finset.mem_inter.mp hST).1

lemma mem_complFinset_union_of_notMem {n : ℕ} {S T : Finset (Fin n)} {q : Fin n}
    (hS : q ∉ S) (hT : q ∉ T) : q ∈ complFinset (S ∪ T) := by
  simp only [mem_complFinset]
  intro hST
  rcases Finset.mem_union.mp hST with h | h
  · exact hS h
  · exact hT h

/-- Restriction of a bit string to a finset of positions. -/
def restrictBits {n : ℕ} (S : Finset (Fin n)) (x : BitString n) : ↥S → Bool :=
  fun q => x ↑q

/-- `productState` evaluated on a bit string. -/
lemma productState_apply {n : ℕ} (S : Finset (Fin n))
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ) (x : BitString n) :
    productState S u v x = u (restrictBits S x) * v (restrictBits (complFinset S) x) :=
  rfl

/-- A bit string that agrees with `b0` outside `S` and with `x` inside `S`. -/
def fillOutside {n : ℕ} (S : Finset (Fin n)) (x : BitString n)
    (b0 : (↥(complFinset S) → Bool)) : BitString n :=
  fun q => if h : q ∈ S then x q else b0 ⟨q, mem_complFinset_of_notMem h⟩

lemma restrictBits_fillOutside_self {n : ℕ} (S : Finset (Fin n)) (x : BitString n)
    (b0 : (↥(complFinset S) → Bool)) :
    restrictBits S (fillOutside S x b0) = restrictBits S x := by
  funext q
  show (if h : (q : Fin n) ∈ S then x q.1 else b0 ⟨q.1, _⟩) = x q.1
  rw [dite_eq_left q.2]

lemma restrictBits_fillOutside_compl {n : ℕ} (S : Finset (Fin n)) (x : BitString n)
    (b0 : (↥(complFinset S) → Bool)) :
    restrictBits (complFinset S) (fillOutside S x b0) = b0 := by
  funext q
  have hq : (q : Fin n) ∉ S := by simpa only [mem_complFinset] using q.2
  show (if h : (q : Fin n) ∈ S then x q.1 else b0 ⟨q.1, _⟩) = b0 q
  rw [dite_eq_right hq]

/-- A bit string that agrees with `a` inside `S` and with `x` outside `S`. -/
def fillInside {n : ℕ} (S : Finset (Fin n)) (a : (↥S → Bool)) (x : BitString n) :
    BitString n :=
  fun q => if h : q ∈ S then a ⟨q, h⟩ else x q

lemma restrictBits_fillInside_self {n : ℕ} (S : Finset (Fin n)) (a : (↥S → Bool))
    (x : BitString n) :
    restrictBits S (fillInside S a x) = a := by
  funext q
  show (if h : (q : Fin n) ∈ S then a ⟨q.1, h⟩ else x q.1) = a q
  rw [dite_eq_left q.2]

lemma restrictBits_fillInside_compl {n : ℕ} (S : Finset (Fin n)) (a : (↥S → Bool))
    (x : BitString n) :
    restrictBits (complFinset S) (fillInside S a x) = restrictBits (complFinset S) x := by
  funext q
  have hq : (q : Fin n) ∉ S := by simpa only [mem_complFinset] using q.2
  show (if h : (q : Fin n) ∈ S then a ⟨q.1, h⟩ else x q.1) = x q.1
  rw [dite_eq_right hq]

/-- **P30-1: general intersection.** The intersection of two rank-one cuts is a
rank-one cut. -/
theorem isRankOneCut_inter {n : ℕ} {ψ : State n} {S T : Finset (Fin n)}
    (hS : IsRankOneCut ψ S) (hT : IsRankOneCut ψ T) :
    IsRankOneCut ψ (S ∩ T) := by
  classical
  obtain ⟨u, v, _hu, hv, hψS⟩ := (isRankOneCut_iff_exists_productState ψ S).mp hS
  obtain ⟨u', v', _hu', _hv', hψT⟩ := (isRankOneCut_iff_exists_productState ψ T).mp hT
  obtain ⟨b0, hb0⟩ : ∃ b0 : (↥(complFinset S) → Bool), v b0 ≠ 0 := by
    by_contra h
    refine hv (funext fun b => ?_)
    exact not_not.mp (not_exists.mp h b)
  have hψSx : ∀ x : BitString n,
      ψ x = u (restrictBits S x) * v (restrictBits (complFinset S) x) := by
    intro x
    rw [hψS]
    exact productState_apply S u v x
  have hψTx : ∀ x : BitString n,
      ψ x = u' (restrictBits T x) * v' (restrictBits (complFinset T) x) := by
    intro x
    rw [hψT]
    exact productState_apply T u' v' x
  refine (isRankOneCut_iff_exists_productState ψ (S ∩ T)).mpr ?_
  let U : (↥(S ∩ T) → Bool) → ℂ := fun a =>
    u' (fun q : ↥T =>
      if h : (q : Fin n) ∈ S
      then a ⟨q.1, Finset.mem_inter.mpr ⟨h, q.2⟩⟩
      else b0 ⟨q.1, mem_complFinset_of_notMem h⟩)
  let V : (↥(complFinset (S ∩ T)) → Bool) → ℂ := fun b =>
    v' (fun q : ↥(complFinset T) =>
        if h : (q : Fin n) ∈ S
        then b ⟨q.1, mem_complFinset_inter_of_notMem_left (mem_complFinset.mp q.2)⟩
        else b0 ⟨q.1, mem_complFinset_of_notMem h⟩)
      * v (fun q : ↥(complFinset S) =>
          b ⟨q.1, mem_complFinset_inter_of_notMem_right (mem_complFinset.mp q.2)⟩)
      / v b0
  have key : ∀ x : BitString n, U (restrictBits (S ∩ T) x) *
      V (restrictBits (complFinset (S ∩ T)) x) = ψ x := by
    intro x
    have hyS := restrictBits_fillOutside_self S x b0
    have hySc := restrictBits_fillOutside_compl S x b0
    have hU : U (restrictBits (S ∩ T) x) = u' (restrictBits T (fillOutside S x b0)) := by
      rfl
    have hV1 : (fun q : ↥(complFinset T) =>
        if h : (q : Fin n) ∈ S
        then (restrictBits (complFinset (S ∩ T)) x)
          ⟨q.1, mem_complFinset_inter_of_notMem_left (mem_complFinset.mp q.2)⟩
        else b0 ⟨q.1, mem_complFinset_of_notMem h⟩)
        = restrictBits (complFinset T) (fillOutside S x b0) := by
      rfl
    have hV2 : (fun q : ↥(complFinset S) =>
        (restrictBits (complFinset (S ∩ T)) x)
          ⟨q.1, mem_complFinset_inter_of_notMem_right (mem_complFinset.mp q.2)⟩)
        = restrictBits (complFinset S) x := by
      rfl
    have hV : V (restrictBits (complFinset (S ∩ T)) x) =
        v' (restrictBits (complFinset T) (fillOutside S x b0)) *
          v (restrictBits (complFinset S) x) / v b0 := by
      simp only [V, hV1, hV2]
    calc U (restrictBits (S ∩ T) x) * V (restrictBits (complFinset (S ∩ T)) x)
        = u' (restrictBits T (fillOutside S x b0)) *
            (v' (restrictBits (complFinset T) (fillOutside S x b0)) *
              v (restrictBits (complFinset S) x) / v b0) := by
          rw [hU, hV]
      _ = (u' (restrictBits T (fillOutside S x b0)) *
            v' (restrictBits (complFinset T) (fillOutside S x b0))) *
            (v (restrictBits (complFinset S) x) / v b0) := by
          field_simp
      _ = ψ (fillOutside S x b0) * (v (restrictBits (complFinset S) x) / v b0) := by
          rw [hψTx (fillOutside S x b0)]
      _ = (u (restrictBits S x) * v b0) *
            (v (restrictBits (complFinset S) x) / v b0) := by
          rw [hψSx (fillOutside S x b0), hyS, hySc]
      _ = u (restrictBits S x) * v (restrictBits (complFinset S) x) := by
          field_simp
      _ = ψ x := by
          rw [hψSx x]
  have hψne : ψ ≠ 0 := ne_zero_of_isRankOneCut hS
  have hfact : ψ = productState (S ∩ T) U V := by
    funext x
    rw [productState_apply]
    exact (key x).symm
  have hUne : U ≠ 0 := by
    intro h0
    apply hψne
    rw [hfact]
    funext x
    rw [productState_apply, h0]
    simp
  have hVne : V ≠ 0 := by
    intro h0
    apply hψne
    rw [hfact]
    funext x
    rw [productState_apply, h0]
    simp
  exact ⟨U, V, hUne, hVne, hfact⟩

/-- **P30-1: disjoint union.** Two rank-one cuts whose index sets are disjoint
have a rank-one union. -/
theorem isRankOneCut_union_of_disjoint {n : ℕ} {ψ : State n} {S T : Finset (Fin n)}
    (hd : Disjoint S T) (hS : IsRankOneCut ψ S) (hT : IsRankOneCut ψ T) :
    IsRankOneCut ψ (S ∪ T) := by
  classical
  obtain ⟨u, v, hu, _hv, hψS⟩ := (isRankOneCut_iff_exists_productState ψ S).mp hS
  obtain ⟨u', v', _hu', _hv', hψT⟩ := (isRankOneCut_iff_exists_productState ψ T).mp hT
  obtain ⟨s0, hs0⟩ : ∃ s0 : (↥S → Bool), u s0 ≠ 0 := by
    by_contra h
    refine hu (funext fun a => ?_)
    exact not_not.mp (not_exists.mp h a)
  have hψSx : ∀ x : BitString n,
      ψ x = u (restrictBits S x) * v (restrictBits (complFinset S) x) := by
    intro x
    rw [hψS]
    exact productState_apply S u v x
  have hψTx : ∀ x : BitString n,
      ψ x = u' (restrictBits T x) * v' (restrictBits (complFinset T) x) := by
    intro x
    rw [hψT]
    exact productState_apply T u' v' x
  refine (isRankOneCut_iff_exists_productState ψ (S ∪ T)).mpr ?_
  let U : (↥(S ∪ T) → Bool) → ℂ := fun a =>
    u (fun q : ↥S => a ⟨q.1, Finset.mem_union_left T q.2⟩) *
    u' (fun q : ↥T => a ⟨q.1, Finset.mem_union_right S q.2⟩)
  let V : (↥(complFinset (S ∪ T)) → Bool) → ℂ := fun b =>
    v' (fun q : ↥(complFinset T) =>
        if h : (q : Fin n) ∈ S
        then s0 ⟨q.1, h⟩
        else b ⟨q.1, mem_complFinset_union_of_notMem h (by simpa only [mem_complFinset] using q.2)⟩)
      / u s0
  have key : ∀ x : BitString n, U (restrictBits (S ∪ T) x) *
      V (restrictBits (complFinset (S ∪ T)) x) = ψ x := by
    intro x
    have hzS := restrictBits_fillInside_self S s0 x
    have hzSc := restrictBits_fillInside_compl S s0 x
    have hzT : restrictBits T (fillInside S s0 x) = restrictBits T x := by
      funext q
      have hq : (q : Fin n) ∉ S := fun hS' => (Finset.disjoint_left.mp hd hS') q.2
      show (if h : (q : Fin n) ∈ S then s0 ⟨q.1, h⟩ else x q.1) = x q.1
      rw [dite_eq_right hq]
    have hU : U (restrictBits (S ∪ T) x) =
        u (restrictBits S x) * u' (restrictBits T x) := by
      rfl
    have hV1 : (fun q : ↥(complFinset T) =>
        if h : (q : Fin n) ∈ S
        then s0 ⟨q.1, h⟩
        else (restrictBits (complFinset (S ∪ T)) x)
          ⟨q.1, mem_complFinset_union_of_notMem h (by simpa only [mem_complFinset] using q.2)⟩)
        = restrictBits (complFinset T) (fillInside S s0 x) := by
      rfl
    have hV : V (restrictBits (complFinset (S ∪ T)) x) =
        v' (restrictBits (complFinset T) (fillInside S s0 x)) / u s0 := by
      simp only [V, hV1]
    have hTz : u' (restrictBits T x) = u' (restrictBits T (fillInside S s0 x)) := by
      rw [hzT]
    calc U (restrictBits (S ∪ T) x) * V (restrictBits (complFinset (S ∪ T)) x)
        = (u (restrictBits S x) * u' (restrictBits T x)) *
            (v' (restrictBits (complFinset T) (fillInside S s0 x)) / u s0) := by
          rw [hU, hV]
      _ = u (restrictBits S x) *
            (u' (restrictBits T (fillInside S s0 x)) *
              v' (restrictBits (complFinset T) (fillInside S s0 x))) / u s0 := by
          rw [hTz]; field_simp
      _ = u (restrictBits S x) * ψ (fillInside S s0 x) / u s0 := by
          rw [hψTx (fillInside S s0 x)]
      _ = u (restrictBits S x) * (u s0 * v (restrictBits (complFinset S) x)) / u s0 := by
          rw [hψSx (fillInside S s0 x), hzS, hzSc]
      _ = u (restrictBits S x) * v (restrictBits (complFinset S) x) := by
          field_simp
      _ = ψ x := by
          rw [hψSx x]
  have hψne : ψ ≠ 0 := ne_zero_of_isRankOneCut hS
  have hfact : ψ = productState (S ∪ T) U V := by
    funext x
    rw [productState_apply]
    exact (key x).symm
  have hUne : U ≠ 0 := by
    intro h0
    apply hψne
    rw [hfact]
    funext x
    rw [productState_apply, h0]
    simp
  have hVne : V ≠ 0 := by
    intro h0
    apply hψne
    rw [hfact]
    funext x
    rw [productState_apply, h0]
    simp
  exact ⟨U, V, hUne, hVne, hfact⟩

/-- **Union of two rank-one cuts**, derived from intersection and complementation:
`S ∪ T = (Sᶜ ∩ Tᶜ)ᶜ`. -/
theorem isRankOneCut_union {n : ℕ} {ψ : State n} {S T : Finset (Fin n)}
    (hS : IsRankOneCut ψ S) (hT : IsRankOneCut ψ T) :
    IsRankOneCut ψ (S ∪ T) := by
  have h : IsRankOneCut ψ (Sᶜ ∩ Tᶜ) := isRankOneCut_inter (isRankOneCut_compl hS) (isRankOneCut_compl hT)
  have h' : IsRankOneCut ψ (Sᶜ ∩ Tᶜ)ᶜ := isRankOneCut_compl h
  rwa [Finset.compl_inter, compl_compl, compl_compl] at h'

/-! ### Set difference, symmetric difference and finite unions

Intersection, complementation and union already give the cut family its Boolean
closure laws. The remaining operations are derived from them:

* set difference is `S \ T = S ∩ Tᶜ`;
* symmetric difference is `S ∆ T = (S \ T) ∪ (T \ S)`;
* a finite union is handled by induction on the index finset.

For the finite union an extra hypothesis is unavoidable: the empty index finset
gives the empty union `∅`, and `IsRankOneCut ψ ∅` holds exactly for a nonzero
state (`isRankOneCut_empty_iff`), which the vacuous hypothesis over `∅` cannot
supply when `ψ = 0`. Both the form with `ψ ≠ 0` and the form with a nonempty
index finset are recorded.
-/

open scoped symmDiff

/-- **P30-1(2): set difference.** `S \ T = S ∩ Tᶜ`, so the difference of two
rank-one cuts is a rank-one cut. -/
theorem isRankOneCut_sdiff {n : ℕ} {ψ : State n} {S T : Finset (Fin n)}
    (hS : IsRankOneCut ψ S) (hT : IsRankOneCut ψ T) :
    IsRankOneCut ψ (S \ T) := by
  rw [Finset.sdiff_eq_inter_compl]
  exact isRankOneCut_inter hS (isRankOneCut_compl hT)

/-- **P30-1(2): symmetric difference.** `S ∆ T = (S \ T) ∪ (T \ S)` is a union of
two set differences, hence again a rank-one cut. -/
theorem isRankOneCut_symmDiff {n : ℕ} {ψ : State n} {S T : Finset (Fin n)}
    (hS : IsRankOneCut ψ S) (hT : IsRankOneCut ψ T) :
    IsRankOneCut ψ (S ∆ T) := by
  rw [symmDiff_def]
  exact isRankOneCut_union (isRankOneCut_sdiff hS hT) (isRankOneCut_sdiff hT hS)

/-- **P30-1(2): finite union.** If every member of a finite family of cuts is
rank one, so is the union.

The nonzero-state hypothesis is needed for the empty index finset: `∅.biUnion f =
∅` and the empty cut is rank one only for a nonzero state. Without it the
statement is false, e.g. for `ψ = 0` and `s = ∅`, where the hypothesis is
vacuous while `IsRankOneCut 0 ∅` fails. See
`isRankOneCut_biUnion_of_nonempty` for the nonempty-family form, which derives
`ψ ≠ 0` from a member of the family. -/
theorem isRankOneCut_biUnion {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0)
    {α : Type*} (s : Finset α) (f : α → Finset (Fin n))
    (h : ∀ i ∈ s, IsRankOneCut ψ (f i)) :
    IsRankOneCut ψ (s.biUnion f) := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [Finset.biUnion_empty]
      exact cutRank_empty hψ
  | insert a s ha ih =>
      rw [Finset.biUnion_insert]
      exact isRankOneCut_union (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Finite union over a nonempty index finset.** This is the formulation in
which the nonzero-state hypothesis is implicit: a nonempty family of rank-one
cuts already forces `ψ ≠ 0`. -/
theorem isRankOneCut_biUnion_of_nonempty {n : ℕ} {ψ : State n}
    {α : Type*} {s : Finset α} {f : α → Finset (Fin n)}
    (hne : s.Nonempty) (h : ∀ i ∈ s, IsRankOneCut ψ (f i)) :
    IsRankOneCut ψ (s.biUnion f) := by
  obtain ⟨i, hi⟩ := hne
  exact isRankOneCut_biUnion (ne_zero_of_isRankOneCut (h i hi)) s f h

/-- **The full cut is rank one for every nonzero state**, by complementation of
`cutRank_empty`. -/
theorem isRankOneCut_univ {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) :
    IsRankOneCut ψ (Finset.univ : Finset (Fin n)) := by
  have h : IsRankOneCut ψ (∅ : Finset (Fin n))ᶜ := isRankOneCut_compl (cutRank_empty hψ)
  simpa using h

/-- **The full cut is rank one exactly for nonzero states.** -/
theorem isRankOneCut_univ_iff {n : ℕ} (ψ : State n) :
    IsRankOneCut ψ (Finset.univ : Finset (Fin n)) ↔ ψ ≠ 0 := by
  have h : (Finset.univ : Finset (Fin n)) = (∅ : Finset (Fin n))ᶜ := by simp
  rw [h, isRankOneCut_compl_iff, isRankOneCut_empty_iff]

/-! ### The Boolean closure structure of the cut family

The closure laws above say that the family
`cutFamily ψ = {S | IsRankOneCut ψ S}` of rank-one cuts of a nonzero state is a
Boolean subalgebra of the power set of the register, stated at the level of the
closure operations only. This is the closure part of P30-1(3); the block
decomposition, its uniqueness and the resulting cardinality `|F| = 2^b` are not
formalized here.
-/

/-- The family of boundary sets that carry a rank-one cut. -/
def cutFamily {n : ℕ} (ψ : State n) : Set (Finset (Fin n)) :=
  {S | IsRankOneCut ψ S}

@[simp] lemma mem_cutFamily {n : ℕ} {ψ : State n} {S : Finset (Fin n)} :
    S ∈ cutFamily ψ ↔ IsRankOneCut ψ S :=
  Iff.rfl

/-- A family of boundary sets closed under the Boolean operations: empty set,
universe, complement, intersection, union, set difference and symmetric
difference. This packages the closure laws of P30-1(2) as a structure, without
any claim about block decompositions or cardinalities. -/
structure IsBooleanCutFamily {n : ℕ} (G : Set (Finset (Fin n))) : Prop where
  /-- The empty boundary set belongs to the family. -/
  empty_mem : (∅ : Finset (Fin n)) ∈ G
  /-- The full boundary set belongs to the family. -/
  univ_mem : (Finset.univ : Finset (Fin n)) ∈ G
  /-- The family is closed under complementation. -/
  compl_mem : ∀ {S : Finset (Fin n)}, S ∈ G → Sᶜ ∈ G
  /-- The family is closed under binary union. -/
  union_mem : ∀ {S T : Finset (Fin n)}, S ∈ G → T ∈ G → S ∪ T ∈ G
  /-- The family is closed under binary intersection. -/
  inter_mem : ∀ {S T : Finset (Fin n)}, S ∈ G → T ∈ G → S ∩ T ∈ G
  /-- The family is closed under set difference. -/
  sdiff_mem : ∀ {S T : Finset (Fin n)}, S ∈ G → T ∈ G → S \ T ∈ G
  /-- The family is closed under symmetric difference. -/
  symmDiff_mem : ∀ {S T : Finset (Fin n)}, S ∈ G → T ∈ G → S ∆ T ∈ G

/-- A family with the Boolean closure structure is closed under finite unions,
by induction on the index finset (`empty_mem` supplies the empty case). -/
theorem IsBooleanCutFamily.biUnion_mem {n : ℕ} {G : Set (Finset (Fin n))}
    (hG : IsBooleanCutFamily G) {α : Type*} (s : Finset α) (f : α → Finset (Fin n))
    (h : ∀ i ∈ s, f i ∈ G) : s.biUnion f ∈ G := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hG.empty_mem
  | insert a s ha ih =>
      rw [Finset.biUnion_insert]
      exact hG.union_mem (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **P30-1(2): the cut family of a nonzero state has the Boolean closure
structure.** Every field is one of the closure lemmas proved above. -/
theorem isBooleanCutFamily_cutFamily {n : ℕ} {ψ : State n} (hψ : ψ ≠ 0) :
    IsBooleanCutFamily (cutFamily ψ) where
  empty_mem := (isRankOneCut_empty_iff ψ).mpr hψ
  univ_mem := isRankOneCut_univ hψ
  compl_mem hS := isRankOneCut_compl hS
  union_mem hS hT := isRankOneCut_union hS hT
  inter_mem hS hT := isRankOneCut_inter hS hT
  sdiff_mem hS hT := isRankOneCut_sdiff hS hT
  symmDiff_mem hS hT := isRankOneCut_symmDiff hS hT

end

end QuantumComplexityTheory.Shallow2DBoundary
