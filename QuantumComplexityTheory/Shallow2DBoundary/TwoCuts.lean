import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.FamilyProduct
import QuantumComplexityTheory.Shallow2DBoundary.Rank

/-!

# shallow-2d formalization: the two-cut factorization (PAPER v20, Lemma L5.1)

Lemma L5.1 of `PAPER-STRUCTURED-v20.md` §5.1: if a pure state on `A ∪ B ∪ C`
is a product across both `AB | C` and `A | BC`, then it is a product of one local
factor per block, `|Ψ⟩ = |ψ_A⟩ ⊗ |ψ_B⟩ ⊗ |ψ_C⟩`.

The Lean statement is phrased in terms of the cut family of `Basic.lean`:
`IsRankOneCut ψ S` says that the cut matrix across `S | Sᶜ` has rank one. The two
hypotheses are therefore `IsRankOneCut ψ (A ∪ B)` and `IsRankOneCut ψ A`, and the
blocks `A`, `B`, `C` are pairwise disjoint finsets covering the register.

The derivation only uses the Boolean closure laws of `Rank.lean` and the
multi-block factorization of `FamilyProduct.lean`:

* `BC = B ∪ C = Aᶜ`, so `IsRankOneCut ψ (B ∪ C)` follows from complementation
  (`isRankOneCut_compl`);
* `B = (A ∪ B) ∩ (B ∪ C)`, so `IsRankOneCut ψ B` follows from intersection
  (`isRankOneCut_inter`);
* `C = (A ∪ B)ᶜ`, so `IsRankOneCut ψ C` follows from complementation again;
* `exists_familyProductState_of_rankOne` applied to the block family
  `{A, B, C}` then gives the amplitude factorization, and
  `exists_tripleProduct_of_twoCuts` writes it out as an explicit product of three
  local factors.

Not claimed here: the sufficiency direction of Lemma L5.2 (multi-block cuts), the
guillotine theorem `T5.1`, the representation-cost hierarchy, and any statement
about density matrices or about the Schmidt decomposition. The file also does not
relate `IsRankOneCut` to the factorization gap of the source paper beyond the
amplitude form proved here.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

variable {n : ℕ}

/-! ### Set identities for three disjoint covering blocks

The two cuts of L5.1 are `A ∪ B | C` and `A | B ∪ C`. Recovering the three blocks
from the two cuts is pure finset bookkeeping; the hypotheses are that `A`, `B`,
`C` are pairwise disjoint and that their union is the whole register. -/

/-- With `A`, `B`, `C` pairwise disjoint and covering, the complement of `A` is
`B ∪ C`. -/
lemma compl_eq_union_of_disjoint_cover {A B C : Finset (Fin n)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hcover : A ∪ B ∪ C = Finset.univ) :
    Aᶜ = B ∪ C := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_union]
  constructor
  · intro hx
    have hxuniv : x ∈ A ∪ B ∪ C := by rw [hcover]; exact Finset.mem_univ x
    simp only [Finset.mem_union] at hxuniv
    rcases hxuniv with (hA | hB) | hC
    · exact absurd hA hx
    · exact Or.inl hB
    · exact Or.inr hC
  · rintro (hB | hC)
    · exact fun hA => Finset.disjoint_left.mp hAB hA hB
    · exact fun hA => Finset.disjoint_left.mp hAC hA hC

/-- With `A`, `B`, `C` pairwise disjoint and covering, the complement of `A ∪ B`
is `C`. -/
lemma compl_union_eq_of_disjoint_cover {A B C : Finset (Fin n)}
    (_hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcover : A ∪ B ∪ C = Finset.univ) :
    (A ∪ B)ᶜ = C := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_union]
  constructor
  · intro hx
    have hxuniv : x ∈ A ∪ B ∪ C := by rw [hcover]; exact Finset.mem_univ x
    simp only [Finset.mem_union] at hxuniv
    rcases hxuniv with (hA | hB) | hC
    · exact absurd (Or.inl hA) hx
    · exact absurd (Or.inr hB) hx
    · exact hC
  · intro hC
    rintro (hA | hB)
    · exact Finset.disjoint_left.mp hAC hA hC
    · exact Finset.disjoint_left.mp hBC hB hC

/-- With `A`, `C` disjoint, the intersection `(A ∪ B) ∩ (B ∪ C)` is `B`. -/
lemma inter_union_eq {A B C : Finset (Fin n)} (hAC : Disjoint A C) :
    (A ∪ B) ∩ (B ∪ C) = B := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h₁, hB | hC⟩
    · exact hB
    · rcases h₁ with hA | hB
      · exact absurd hA (fun hA => Finset.disjoint_left.mp hAC hA hC)
      · exact hB
  · intro hB
    exact ⟨Or.inr hB, Or.inl hB⟩

/-! ### Recovering the three blocks as rank-one cuts

Each block is a Boolean combination of the two given cuts, so each is a rank-one
cut by the closure laws of `Rank.lean`. -/

/-- **L5.1, first step.** If `A` is a rank-one cut and the three blocks are
pairwise disjoint and cover the register, then `BC = B ∪ C` is a rank-one cut. -/
theorem isRankOneCut_union_right {ψ : State n} {A B C : Finset (Fin n)}
    (hA : IsRankOneCut ψ A) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hcover : A ∪ B ∪ C = Finset.univ) : IsRankOneCut ψ (B ∪ C) := by
  have h : IsRankOneCut ψ Aᶜ := isRankOneCut_compl hA
  rwa [compl_eq_union_of_disjoint_cover hAB hAC hcover] at h

/-- **L5.1, second step.** `B = (A ∪ B) ∩ (B ∪ C)` is the intersection of the
two given cuts, hence a rank-one cut. -/
theorem isRankOneCut_middle {ψ : State n} {A B C : Finset (Fin n)}
    (hAB : IsRankOneCut ψ (A ∪ B)) (hBC : IsRankOneCut ψ (B ∪ C))
    (hAC : Disjoint A C) : IsRankOneCut ψ B := by
  have h : IsRankOneCut ψ ((A ∪ B) ∩ (B ∪ C)) := isRankOneCut_inter hAB hBC
  rwa [inter_union_eq hAC] at h

/-- **L5.1, third step.** `C = (A ∪ B)ᶜ` is the complement of the `AB | C` cut,
hence a rank-one cut. -/
theorem isRankOneCut_last {ψ : State n} {A B C : Finset (Fin n)}
    (hAB : IsRankOneCut ψ (A ∪ B)) (hABd : Disjoint A B) (hAC : Disjoint A C)
    (hBCd : Disjoint B C) (hcover : A ∪ B ∪ C = Finset.univ) :
    IsRankOneCut ψ C := by
  have h : IsRankOneCut ψ (A ∪ B)ᶜ := isRankOneCut_compl hAB
  rwa [compl_union_eq_of_disjoint_cover hABd hAC hBCd hcover] at h

/-! ### The two-cut factorization (L5.1) -/

/-- **PAPER v20, Lemma L5.1 (two cuts).** Let `A`, `B`, `C` be pairwise disjoint
finsets covering the register. If the state `ψ` is a product across `A ∪ B | C`
and across `A | B ∪ C`, then `ψ` is a family product state over the three blocks:
the amplitude of every bit string is the product of one local factor per block.

This is the amplitude form of `|Ψ⟩ = |ψ_A⟩ ⊗ |ψ_B⟩ ⊗ |ψ_C⟩`. -/
theorem exists_familyProductState_of_twoCuts {ψ : State n} {A B C : Finset (Fin n)}
    (hABd : Disjoint A B) (hACd : Disjoint A C) (hBCd : Disjoint B C)
    (hcover : A ∪ B ∪ C = Finset.univ)
    (hAB : IsRankOneCut ψ (A ∪ B)) (hA : IsRankOneCut ψ A) :
    ∃ φ : (X : Finset (Fin n)) → (↥X → Bool) → ℂ,
      ψ = familyProductState ({A, B, C} : Finset (Finset (Fin n))) φ := by
  classical
  have hBC : IsRankOneCut ψ (B ∪ C) := isRankOneCut_union_right hA hABd hACd hcover
  have hB : IsRankOneCut ψ B := isRankOneCut_middle hAB hBC hACd
  have hC : IsRankOneCut ψ C := isRankOneCut_last hAB hABd hACd hBCd hcover
  refine exists_familyProductState_of_rankOne (P := ({A, B, C} : Finset (Finset (Fin n))))
    ⟨A, by simp⟩ ?_ ?_ ?_
  · intro X hX Y hY hXY
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
    · exact absurd rfl hXY
    · exact hABd
    · exact hACd
    · exact hABd.symm
    · exact absurd rfl hXY
    · exact hBCd
    · exact hACd.symm
    · exact hBCd.symm
    · exact absurd rfl hXY
  · have h : (({A, B, C} : Finset (Finset (Fin n)))).biUnion id = A ∪ B ∪ C := by
      simp [Finset.biUnion_insert]
    rw [h]
    exact hcover
  · intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    exacts [hA, hB, hC]

/-- **L5.1 in product form.** Under the same hypotheses, and with the three
blocks nonempty, the state is an explicit product of three local factors:
`ψ(x) = u_A(x|A) · u_B(x|B) · u_C(x|C)` for every bit string `x`.

The nonemptiness of the blocks makes them pairwise distinct, so `{A, B, C}`
really has three members; it is the natural reading of the two cuts of L5.1,
which split a pure state into two nonempty parts. -/
theorem exists_tripleProduct_of_twoCuts {ψ : State n} {A B C : Finset (Fin n)}
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hCne : C.Nonempty)
    (hABd : Disjoint A B) (hACd : Disjoint A C) (hBCd : Disjoint B C)
    (hcover : A ∪ B ∪ C = Finset.univ)
    (hAB : IsRankOneCut ψ (A ∪ B)) (hA : IsRankOneCut ψ A) :
    ∃ (uA : (↥A → Bool) → ℂ) (uB : (↥B → Bool) → ℂ) (uC : (↥C → Bool) → ℂ),
      ∀ x : BitString n,
        ψ x = uA (restrictBits A x) * uB (restrictBits B x) * uC (restrictBits C x) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_familyProductState_of_twoCuts hABd hACd hBCd hcover hAB hA
  have hABne : A ≠ B := by
    rintro rfl
    obtain ⟨x, hx⟩ := hAne
    exact Finset.disjoint_left.mp hABd hx hx
  have hACne : A ≠ C := by
    rintro rfl
    obtain ⟨x, hx⟩ := hAne
    exact Finset.disjoint_left.mp hACd hx hx
  have hBCne : B ≠ C := by
    rintro rfl
    obtain ⟨x, hx⟩ := hBne
    exact Finset.disjoint_left.mp hBCd hx hx
  refine ⟨φ A, φ B, φ C, fun x => ?_⟩
  have hAni : A ∉ ({B, C} : Finset (Finset (Fin n))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hABne, hACne⟩
  have hBni : B ∉ ({C} : Finset (Finset (Fin n))) := by
    simp only [Finset.mem_singleton]
    exact hBCne
  rw [hφ, familyProductState_apply]
  rw [show ({A, B, C} : Finset (Finset (Fin n))) = insert A (insert B {C}) from rfl]
  rw [Finset.prod_insert hAni, Finset.prod_insert hBni, Finset.prod_singleton]
  ring

/-! ### Non-vacuity of the hypotheses

The constant state on three qubits is a product across every cut, so it satisfies
both hypotheses of L5.1 for `A = {0}`, `B = {1}`, `C = {2}`; the theorem then
returns an explicit triple product. This only checks that the hypotheses are
simultaneously satisfiable, not that the conclusion is sharp. -/

example :
    ∃ (uA : (↥({0} : Finset (Fin 3)) → Bool) → ℂ)
      (uB : (↥({1} : Finset (Fin 3)) → Bool) → ℂ)
      (uC : (↥({2} : Finset (Fin 3)) → Bool) → ℂ),
      ∀ x : BitString 3,
        (1 : ℂ) = uA (restrictBits {0} x) * uB (restrictBits {1} x) *
          uC (restrictBits {2} x) := by
  have hconst : ∀ S : Finset (Fin 3),
      (fun _ : BitString 3 => (1 : ℂ)) =
        productState S (fun _ => 1) (fun _ => 1) := by
    intro S
    funext x
    simp [productState]
  have hone : ∀ S : Finset (Fin 3),
      IsRankOneCut (fun _ : BitString 3 => (1 : ℂ)) S := by
    intro S
    rw [hconst S]
    refine isRankOneCut_productState S _ _ ?_ ?_
    · intro h
      have := congrFun h (fun _ => false)
      simp at this
    · intro h
      have := congrFun h (fun _ => false)
      simp at this
  exact exists_tripleProduct_of_twoCuts (A := {0}) (B := {1}) (C := {2})
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (hone _) (hone _)

end

end QuantumComplexityTheory.Shallow2DBoundary
