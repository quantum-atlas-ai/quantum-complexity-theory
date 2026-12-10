/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.RhoMarginal
import QuantumComplexityTheory.Shallow2DBoundary.TensorWitness

set_option autoImplicit false

/-!

# Upper closure of the correlation predicate (P9.113, source P31-1)

The correlation predicate `corr(A, B)` says that the reduced state on `A ∪ B` is **not**
a single Kronecker product `X ⊗ Y` across the cut (`CorrPair`). The source states that it is
**upward closed**: if `A ⊆ A'` and `B ⊆ B'` then `corr(A, B) ⇒ corr(A', B')`. Hence the set of
witnesses is an upper set, minimal witnesses exist, and searching by increasing support misses
nothing.

The proof is the partial-trace computation: if `ρ_{A' ∪ B'} = X ⊗ Y` then

`ρ_{A ∪ B} = ∑_{z₁, z₂} X(· z₁) ⊗ Y(· z₂) = (∑_{z₁} X(· z₁)) ⊗ (∑_{z₂} Y(· z₂))`,

the sums running over the sites of `A' \ A` and of `B' \ B`.

## Contents

* bookkeeping of assignments off a set: `complAssignSplit`, `glueBits_complAssignFold`;
* `rho_eq_sum_patched`: **the marginal of a marginal is the marginal**, read on full bit strings;
* `rhoUnionSplit_eq_kron_of_subset`: **the key step**, a product on `(A', B')` restricts to a
  product on every sub-pair `(A, B)`;
* `corrPair_mono` (**P9.113**): upper closure of `corr(A, B)`;
* `exists_minimal_corrPair`, `exists_minimalCorrPair`: minimal witnesses exist;
* `minimalCorrPair_antichain`, `corrPair_top_of_corrPair`: the minimal witnesses form an antichain
  and the top pair `(S, Sᶜ)` is correlated as soon as any pair is.

Scope. Only the upper closure of `corr` and its consequences are proved. No bound on
`t_×` is proved and `TensorWitness.tx` is not touched; no complexity of any search is claimed.
The source's first sentence (`ρ_{A'B'} = ρ_{A'} ⊗ ρ_{B'} ⇒ ρ_{AB} = ρ_A ⊗ ρ_B` with the reduced
states themselves) is not stated separately: what is proved is the equivalent, more general form
with arbitrary factors `X ⊗ Y`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### Assignments off a set, split at a superset -/

/-- `relCompl Y X` is the difference `Y \ X`. -/
lemma relCompl_eq_sdiff {n : ℕ} (Y X : Finset (Fin n)) : relCompl Y X = Y \ X := by
  rw [relCompl, Finset.sdiff_eq_filter]

/-- **Splitting an assignment on `Y` at `X ⊆ Y`.** -/
def subsetBitSplitEquiv {n : ℕ} {X Y : Finset (Fin n)} (hXY : X ⊆ Y) :
    ((↥X → Bool) × (↥(relCompl Y X) → Bool)) ≃ (↥Y → Bool) where
  toFun p := joinAssign Y X p.1 p.2
  invFun y := (fun q => y ⟨q.1, hXY q.2⟩, fun q => y ⟨q.1, (mem_relCompl.mp q.2).1⟩)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · show (fun q : ↥X => joinAssign Y X p.1 p.2 ⟨q.1, hXY q.2⟩) = p.1
      exact joinAssign_restrict_left hXY p.1 p.2
    · exact joinAssign_restrict_right p.1 p.2
  right_inv y := (eq_joinAssign hXY y).symm

/-- The forward map of `subsetBitSplitEquiv` is the join of the two pieces. -/
@[simp]
lemma bitSplitEquiv_apply {n : ℕ} {X Y : Finset (Fin n)} (hXY : X ⊆ Y)
    (p : (↥X → Bool) × (↥(relCompl Y X) → Bool)) :
    subsetBitSplitEquiv hXY p = joinAssign Y X p.1 p.2 :=
  rfl

/-- **Folding an assignment off `X`.** Given the part `z` of an assignment on `Y \ X` and
the part `c'` of an assignment off `Y`, produce an assignment off `X`. -/
def complAssignFold {n : ℕ} (X Y : Finset (Fin n)) (z : ↥(relCompl Y X) → Bool)
    (c' : ComplAssign Y) : ComplAssign X :=
  fun q =>
    if h : (q : Fin n) ∈ relCompl Y X then z ⟨q.1, h⟩
    else c' ⟨q.1, mem_complFilter.mpr (fun hqY => h (mem_relCompl.mpr ⟨hqY, mem_complFilter.mp q.2⟩))⟩

/-- On a site of `Y \ X`, the fold reads the first piece. -/
@[simp]
lemma complAssignFold_apply_mem {n : ℕ} {X Y : Finset (Fin n)}
    (z : ↥(relCompl Y X) → Bool) (c' : ComplAssign Y) {q : Fin n} (hqX : q ∉ X)
    (hq : q ∈ relCompl Y X) :
    complAssignFold X Y z c' ⟨q, mem_complFilter.mpr hqX⟩ = z ⟨q, hq⟩ := by
  rw [complAssignFold, dite_eq_left hq]

/-- Off `Y \ X`, the fold reads the second piece. -/
@[simp]
lemma complAssignFold_apply_not_mem {n : ℕ} {X Y : Finset (Fin n)}
    (z : ↥(relCompl Y X) → Bool) (c' : ComplAssign Y) {q : Fin n} (hqX : q ∉ X)
    (hq : q ∉ relCompl Y X) :
    complAssignFold X Y z c' ⟨q, mem_complFilter.mpr hqX⟩ =
      c' ⟨q, mem_complFilter.mpr
        (fun hqY => hq (mem_relCompl.mpr ⟨hqY, hqX⟩))⟩ := by
  rw [complAssignFold, dite_eq_right hq]

/-- **Splitting an assignment off `X`.** For `X ⊆ Y`, an assignment off `X` is a
pair "on `Y \ X`" and "off `Y`". -/
def complAssignSplit {n : ℕ} {X Y : Finset (Fin n)} (hXY : X ⊆ Y) :
    ComplAssign X ≃ (↥(relCompl Y X) → Bool) × ComplAssign Y where
  toFun c :=
    (fun q => c ⟨q.1, mem_complFilter.mpr (fun hqX => (mem_relCompl.mp q.2).2 hqX)⟩,
      fun q => c ⟨q.1, mem_complFilter.mpr (fun hqX => mem_complFilter.mp q.2 (hXY hqX))⟩)
  invFun p := complAssignFold X Y p.1 p.2
  left_inv c := by
    funext q
    by_cases h : (q : Fin n) ∈ relCompl Y X
    · simp only [complAssignFold, dite_eq_left h]
    · simp only [complAssignFold, dite_eq_right h]
  right_inv p := by
    obtain ⟨z, c'⟩ := p
    refine Prod.ext ?_ ?_
    · funext q
      exact complAssignFold_apply_mem z c' (mem_relCompl.mp q.2).2 q.2
    · funext q
      exact complAssignFold_apply_not_mem z c'
        (fun hqX => mem_complFilter.mp q.2 (hXY hqX))
        (fun h => mem_complFilter.mp q.2 (mem_relCompl.mp h).1)

/-- The inverse of `complAssignSplit` is the fold. -/
@[simp]
lemma complAssignSplit_symm_apply {n : ℕ} {X Y : Finset (Fin n)} (hXY : X ⊆ Y)
    (p : (↥(relCompl Y X) → Bool) × ComplAssign Y) :
    (complAssignSplit hXY).symm p = complAssignFold X Y p.1 p.2 :=
  rfl

/-- **The glued bit string only depends on the split pieces.** -/
theorem glueBits_complAssignFold {n : ℕ} {X Y : Finset (Fin n)} (hXY : X ⊆ Y)
    (a : ↥X → Bool) (z : ↥(relCompl Y X) → Bool) (c' : ComplAssign Y) :
    glueBits X a (complAssignFold X Y z c') = glueBits Y (joinAssign Y X a z) c' := by
  funext i
  by_cases hiX : i ∈ X
  · rw [glueBits, dite_eq_left hiX, glueBits, dite_eq_left (hXY hiX), joinAssign,
      dite_eq_left hiX]
  · by_cases hiY : i ∈ Y
    · have hrel : i ∈ relCompl Y X := mem_relCompl.mpr ⟨hiY, hiX⟩
      rw [glueBits, dite_eq_right hiX,
        complAssignFold_apply_mem z c' hiX hrel,
        glueBits, dite_eq_left hiY, joinAssign, dite_eq_right hiX]
    · have hrel : i ∉ relCompl Y X := fun h => hiY (mem_relCompl.mp h).1
      rw [glueBits, dite_eq_right hiX,
        complAssignFold_apply_not_mem z c' hiX hrel,
        glueBits, dite_eq_right hiY]

/-- **Splitting the sum defining `rho`.** Summing over the assignments off `X` is the same as
first summing over the assignments off `Y` and then over the assignments on `Y \ X`. -/
theorem sum_glueBits_eq_sum_rho {n : ℕ} {X Y : Finset (Fin n)} (hXY : X ⊆ Y)
    (ψ : State n) (a b : ↥X → Bool) :
    (∑ c : ComplAssign X, ψ (glueBits X a c) * star (ψ (glueBits X b c))) =
      ∑ z : ↥(relCompl Y X) → Bool, ∑ c' : ComplAssign Y,
        ψ (glueBits Y (joinAssign Y X a z) c') *
          star (ψ (glueBits Y (joinAssign Y X b z) c')) := by
  rw [← Equiv.sum_comp (complAssignSplit hXY).symm
    (fun c => ψ (glueBits X a c) * star (ψ (glueBits X b c)))]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun c' _ => ?_))
  rw [complAssignSplit_symm_apply, glueBits_complAssignFold hXY a z c',
    glueBits_complAssignFold hXY b z c']

/-! ### Reading `rho` on full bit strings -/

/-- The values of a full bit string on a region `T`. -/
def bitsOn {n : ℕ} (T : Finset (Fin n)) (x : BitString n) : ↥T → Bool := fun i => x i.1

/-- A full bit string extending an assignment on `T` (arbitrary, `false`, off `T`). -/
def extOf {n : ℕ} (T : Finset (Fin n)) (a : ↥T → Bool) : BitString n :=
  fun i => if h : i ∈ T then a ⟨i, h⟩ else false

/-- Overwrite a full bit string on a region `T` by an assignment on `T`. -/
def patched {n : ℕ} (T : Finset (Fin n)) (z : ↥T → Bool) (x : BitString n) : BitString n :=
  fun i => if h : i ∈ T then z ⟨i, h⟩ else x i

@[simp] lemma bitsOn_extends {n : ℕ} (T : Finset (Fin n)) (a : ↥T → Bool) :
    bitsOn T (extOf T a) = a := by
  funext i
  exact dite_eq_left i.2

/-- The patched string reads off the joined assignment. -/
lemma bitsOn_patched {n : ℕ} {X Y : Finset (Fin n)} (_hXY : X ⊆ Y)
    (z : ↥(relCompl Y X) → Bool) (x : BitString n) :
    bitsOn Y (patched (relCompl Y X) z x) = joinAssign Y X (bitsOn X x) z := by
  funext q
  simp only [bitsOn, patched, joinAssign]
  by_cases hX : (q : Fin n) ∈ X
  · rw [dite_eq_left hX, dite_eq_right (fun h => (mem_relCompl.mp h).2 hX)]
  · rw [dite_eq_right hX, dite_eq_left (mem_relCompl.mpr ⟨q.2, hX⟩)]

/-- **The marginal of a marginal is the marginal**, read on full bit strings. For `X ⊆ Y`,
the reduced state on `X` is the sum of the one on `Y` over the assignments on `Y \ X`. -/
lemma rho_eq_sum_patched {n : ℕ} {ψ : State n} {X Y : Finset (Fin n)} (hXY : X ⊆ Y)
    (x y : BitString n) :
    rho ψ X (bitsOn X x) (bitsOn X y) =
      ∑ z : ↥(relCompl Y X) → Bool,
        rho ψ Y (bitsOn Y (patched (relCompl Y X) z x)) (bitsOn Y (patched (relCompl Y X) z y)) := by
  rw [rho_apply, sum_glueBits_eq_sum_rho hXY ψ (bitsOn X x) (bitsOn X y)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [rho_apply, bitsOn_patched hXY z x, bitsOn_patched hXY z y]

/-! ### From Kronecker products to formulas on full bit strings -/

/-- The reindexing of `A ∪ B`, applied to the restrictions of a full bit string. -/
lemma unionRhoRowEquiv_symm_bitsOn {n : ℕ} {S A B : Finset (Fin n)} (hA : A ⊆ S)
    (hB : B ⊆ complFinset S) (hdisj : Disjoint A B) (x : BitString n) :
    (unionRhoRowEquiv hA hB hdisj).symm (bitsOn A x, bitsOn B x) = bitsOn (A ∪ B) x := by
  funext q
  by_cases h : (q : Fin n) ∈ A
  · rw [unionRhoRowEquiv_symm_left hA hB hdisj (bitsOn A x) (bitsOn B x) h]
    exact rfl
  · have hB' : (q : Fin n) ∈ B := (Finset.mem_union.mp q.2).resolve_left h
    rw [unionRhoRowEquiv_symm_right hA hB hdisj (bitsOn A x) (bitsOn B x) hB']
    exact rfl

/-- **A Kronecker product on `(A, B)` is a formula on full bit strings.** -/
lemma kron_of_rhoUnionSplit_apply {n : ℕ} {ψ : State n} {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    {X : Matrix (↥A → Bool) (↥A → Bool) ℂ} {Y : Matrix (↥B → Bool) (↥B → Bool) ℂ}
    (h : rhoUnionSplit ψ S A B hA hB hdisj = kron X Y) (x y : BitString n) :
    rho ψ (A ∪ B) (bitsOn (A ∪ B) x) (bitsOn (A ∪ B) y) =
      X (bitsOn A x) (bitsOn A y) * Y (bitsOn B x) (bitsOn B y) := by
  have h1 : rhoUnionSplit ψ S A B hA hB hdisj (bitsOn A x, bitsOn B x) (bitsOn A y, bitsOn B y) =
      rho ψ (A ∪ B) (bitsOn (A ∪ B) x) (bitsOn (A ∪ B) y) := by
    simp only [rhoUnionSplit, Matrix.submatrix_apply, unionRhoRowEquiv_symm_bitsOn hA hB hdisj]
  rw [← h1, h, kron_apply]

lemma bitsOn_extends_unionLeft {n : ℕ} {S A B : Finset (Fin n)} (hA : A ⊆ S)
    (hB : B ⊆ complFinset S) (hdisj : Disjoint A B) (p : ↥A → Bool) (q : ↥B → Bool) :
    bitsOn A (extOf (A ∪ B) ((unionRhoRowEquiv hA hB hdisj).symm (p, q))) = p := by
  funext i
  rw [bitsOn, extOf, dite_eq_left (Finset.mem_union_left B i.2),
    unionRhoRowEquiv_symm_left hA hB hdisj p q i.2]

lemma bitsOn_extends_unionRight {n : ℕ} {S A B : Finset (Fin n)} (hA : A ⊆ S)
    (hB : B ⊆ complFinset S) (hdisj : Disjoint A B) (p : ↥A → Bool) (q : ↥B → Bool) :
    bitsOn B (extOf (A ∪ B) ((unionRhoRowEquiv hA hB hdisj).symm (p, q))) = q := by
  funext i
  rw [bitsOn, extOf, dite_eq_left (Finset.mem_union_right A i.2),
    unionRhoRowEquiv_symm_right hA hB hdisj p q i.2]

/-- **Conversely, a formula on full bit strings gives a Kronecker product.** -/
lemma kron_of_apply {n : ℕ} {ψ : State n} {S A B : Finset (Fin n)} (hA : A ⊆ S)
    (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    {X : Matrix (↥A → Bool) (↥A → Bool) ℂ} {Y : Matrix (↥B → Bool) (↥B → Bool) ℂ}
    (h : ∀ x y : BitString n, rho ψ (A ∪ B) (bitsOn (A ∪ B) x) (bitsOn (A ∪ B) y) =
      X (bitsOn A x) (bitsOn A y) * Y (bitsOn B x) (bitsOn B y)) :
    rhoUnionSplit ψ S A B hA hB hdisj = kron X Y := by
  classical
  refine Matrix.ext fun p q => ?_
  obtain ⟨p₁, q₁⟩ := p
  obtain ⟨p₂, q₂⟩ := q
  have hx : bitsOn (A ∪ B) (extOf (A ∪ B) ((unionRhoRowEquiv hA hB hdisj).symm (p₁, q₁))) =
      (unionRhoRowEquiv hA hB hdisj).symm (p₁, q₁) := bitsOn_extends _ _
  have hy : bitsOn (A ∪ B) (extOf (A ∪ B) ((unionRhoRowEquiv hA hB hdisj).symm (p₂, q₂))) =
      (unionRhoRowEquiv hA hB hdisj).symm (p₂, q₂) := bitsOn_extends _ _
  simp only [rhoUnionSplit, Matrix.submatrix_apply]
  rw [kron_apply, ← hx, ← hy, h _ _,
    bitsOn_extends_unionLeft hA hB hdisj p₁ q₁, bitsOn_extends_unionLeft hA hB hdisj p₂ q₂,
    bitsOn_extends_unionRight hA hB hdisj p₁ q₁, bitsOn_extends_unionRight hA hB hdisj p₂ q₂]

/-! ### The key step: restricting a product to a sub-pair -/

section Subpair

variable {n : ℕ} {A B A' B' : Finset (Fin n)}

/-- On `A'`, the patched string only sees the `A' \ A` part of the assignment on the rest. -/
lemma bitsOn_patch_join_left (_hA : A ⊆ A') (hB : B ⊆ B') (hdisj' : Disjoint A' B')
    (z₁ : ↥(relCompl A' A) → Bool)
    (z₂ : ↥(relCompl (relCompl (A' ∪ B') (A ∪ B)) (relCompl A' A)) → Bool)
    (x : BitString n) :
    bitsOn A' (patched (relCompl (A' ∪ B') (A ∪ B))
        (joinAssign (relCompl (A' ∪ B') (A ∪ B)) (relCompl A' A) z₁ z₂) x) =
      bitsOn A' (patched (relCompl A' A) z₁ x) := by
  funext i
  simp only [bitsOn, patched, joinAssign]
  by_cases hA0 : (i : Fin n) ∈ A
  · have hR : (i : Fin n) ∉ relCompl (A' ∪ B') (A ∪ B) := fun h =>
      (mem_relCompl.mp h).2 (Finset.mem_union_left B hA0)
    have hR1 : (i : Fin n) ∉ relCompl A' A := fun h => (mem_relCompl.mp h).2 hA0
    simp only [dite_eq_right hR, dite_eq_right hR1]
  · have hB0 : (i : Fin n) ∉ B := fun h => Finset.disjoint_left.mp hdisj' i.2 (hB h)
    have hR : (i : Fin n) ∈ relCompl (A' ∪ B') (A ∪ B) :=
      mem_relCompl.mpr ⟨Finset.mem_union_left B' i.2, fun hx => by
        rcases Finset.mem_union.mp hx with h | h
        · exact hA0 h
        · exact hB0 h⟩
    have hR1 : (i : Fin n) ∈ relCompl A' A := mem_relCompl.mpr ⟨i.2, hA0⟩
    simp only [dite_eq_left hR, dite_eq_left hR1]

/-- On `B'`, the patched string only sees the rest of the assignment on the rest. -/
lemma bitsOn_patch_join_right (hA : A ⊆ A') (_hB : B ⊆ B') (hdisj' : Disjoint A' B')
    (z₁ : ↥(relCompl A' A) → Bool)
    (z₂ : ↥(relCompl (relCompl (A' ∪ B') (A ∪ B)) (relCompl A' A)) → Bool)
    (x : BitString n) :
    bitsOn B' (patched (relCompl (A' ∪ B') (A ∪ B))
        (joinAssign (relCompl (A' ∪ B') (A ∪ B)) (relCompl A' A) z₁ z₂) x) =
      bitsOn B' (patched (relCompl (relCompl (A' ∪ B') (A ∪ B)) (relCompl A' A)) z₂ x) := by
  funext i
  simp only [bitsOn, patched, joinAssign]
  have hA'0 : (i : Fin n) ∉ A' := fun h => Finset.disjoint_left.mp hdisj' h i.2
  have hR1 : (i : Fin n) ∉ relCompl A' A := fun h => hA'0 (mem_relCompl.mp h).1
  by_cases hB0 : (i : Fin n) ∈ B
  · have hR : (i : Fin n) ∉ relCompl (A' ∪ B') (A ∪ B) := fun h =>
      (mem_relCompl.mp h).2 (Finset.mem_union_right A hB0)
    have hR2 : (i : Fin n) ∉ relCompl (relCompl (A' ∪ B') (A ∪ B)) (relCompl A' A) := fun h => hR (mem_relCompl.mp h).1
    simp only [dite_eq_right hR, dite_eq_right hR2]
  · have hR : (i : Fin n) ∈ relCompl (A' ∪ B') (A ∪ B) :=
      mem_relCompl.mpr ⟨Finset.mem_union_right A' i.2, fun hx => by
        rcases Finset.mem_union.mp hx with h | h
        · exact Finset.disjoint_left.mp hdisj' (hA h) i.2
        · exact hB0 h⟩
    have hR2 : (i : Fin n) ∈ relCompl (relCompl (A' ∪ B') (A ∪ B)) (relCompl A' A) :=
      mem_relCompl.mpr ⟨hR, hR1⟩
    simp only [dite_eq_left hR, dite_eq_left hR2, dite_eq_right hR1]

/-- On `A'`, the patched string does not depend on the values of `x` off `A`. -/
lemma bitsOn_patched_extends_left (_hA : A ⊆ A') (z₁ : ↥(relCompl A' A) → Bool)
    (x : BitString n) :
    bitsOn A' (patched (relCompl A' A) z₁ x) =
      bitsOn A' (patched (relCompl A' A) z₁ (extOf A (bitsOn A x))) := by
  funext i
  simp only [bitsOn, patched, extOf]
  by_cases h : (i : Fin n) ∈ relCompl A' A
  · simp only [dite_eq_left h]
  · have hiA : (i : Fin n) ∈ A := Classical.byContradiction fun h0 => h (mem_relCompl.mpr ⟨i.2, h0⟩)
    simp only [dite_eq_right h, dite_eq_left hiA]

/-- On `B'`, the patched string does not depend on the values of `x` off `B`. -/
lemma bitsOn_patched_extends_right (hA : A ⊆ A') (hdisj' : Disjoint A' B')
    (z₂ : ↥(relCompl (relCompl (A' ∪ B') (A ∪ B)) (relCompl A' A)) → Bool)
    (x : BitString n) :
    bitsOn B' (patched (relCompl (relCompl (A' ∪ B') (A ∪ B)) (relCompl A' A)) z₂ x) =
      bitsOn B' (patched (relCompl (relCompl (A' ∪ B') (A ∪ B)) (relCompl A' A)) z₂
        (extOf B (bitsOn B x))) := by
  funext i
  simp only [bitsOn, patched, extOf]
  by_cases h : (i : Fin n) ∈ relCompl (relCompl (A' ∪ B') (A ∪ B)) (relCompl A' A)
  · simp only [dite_eq_left h]
  · have hA'0 : (i : Fin n) ∉ A' := fun hh => Finset.disjoint_left.mp hdisj' hh i.2
    have hiB : (i : Fin n) ∈ B := by
      by_contra h0
      have hR : (i : Fin n) ∈ relCompl (A' ∪ B') (A ∪ B) :=
        mem_relCompl.mpr ⟨Finset.mem_union_right A' i.2, fun hx => by
          rcases Finset.mem_union.mp hx with hh | hh
          · exact Finset.disjoint_left.mp hdisj' (hA hh) i.2
          · exact h0 hh⟩
      have hR1 : (i : Fin n) ∉ relCompl A' A := fun hh => hA'0 (mem_relCompl.mp hh).1
      exact h (mem_relCompl.mpr ⟨hR, hR1⟩)
    simp only [dite_eq_right h, dite_eq_left hiB]

/-- **The key step of `P9.113`.** If the reduced state is a single Kronecker product on
`(A', B')`, it is a single Kronecker product on every sub-pair `(A, B)` with `A ⊆ A'`, `B ⊆ B'`. -/
theorem rhoUnionSplit_eq_kron_of_subset {ψ : State n} {S' : Finset (Fin n)}
    (hA : A ⊆ A') (hB : B ⊆ B') (hA' : A' ⊆ S')
    (hB' : B' ⊆ complFinset S') (hdisj' : Disjoint A' B') (hdisj : Disjoint A B)
    {X : Matrix (↥A' → Bool) (↥A' → Bool) ℂ} {Y : Matrix (↥B' → Bool) (↥B' → Bool) ℂ}
    (h : rhoUnionSplit ψ S' A' B' hA' hB' hdisj' = kron X Y) :
    ∃ X' : Matrix (↥A → Bool) (↥A → Bool) ℂ, ∃ Y' : Matrix (↥B → Bool) (↥B → Bool) ℂ,
      rhoUnionSplit ψ S' A B (hA.trans hA') (hB.trans hB') hdisj = kron X' Y' := by
  classical
  -- the sites traced out split into the `A' \ A` part and the `B' \ B` part
  have hR1R : relCompl A' A ⊆ relCompl (A' ∪ B') (A ∪ B) := by
    intro i hi
    rw [mem_relCompl] at hi
    exact mem_relCompl.mpr ⟨Finset.mem_union_left B' hi.1, fun hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hi.2 hx
      · exact Finset.disjoint_left.mp hdisj' hi.1 (hB hx)⟩
  -- the two factors: the sums over the sites of `A' \ A` and of `B' \ B`
  set X' : Matrix (↥A → Bool) (↥A → Bool) ℂ := fun p p' => ∑ z₁ : ↥(relCompl A' A) → Bool,
      X (bitsOn A' (patched (relCompl A' A) z₁ (extOf A p)))
        (bitsOn A' (patched (relCompl A' A) z₁ (extOf A p'))) with hX'
  set Y' : Matrix (↥B → Bool) (↥B → Bool) ℂ := fun q q' =>
      ∑ z₂ : ↥(relCompl (relCompl (A' ∪ B') (A ∪ B)) (relCompl A' A)) → Bool,
      Y (bitsOn B' (patched (relCompl (relCompl (A' ∪ B') (A ∪ B)) (relCompl A' A)) z₂ (extOf B q)))
        (bitsOn B' (patched (relCompl (relCompl (A' ∪ B') (A ∪ B)) (relCompl A' A)) z₂
          (extOf B q'))) with hY'
  have main : ∀ x y : BitString n, rho ψ (A ∪ B) (bitsOn (A ∪ B) x) (bitsOn (A ∪ B) y) =
      X' (bitsOn A x) (bitsOn A y) * Y' (bitsOn B x) (bitsOn B y) := by
    intro x y
    rw [rho_eq_sum_patched (Finset.union_subset_union hA hB) x y,
      Finset.sum_congr rfl (fun w _ => kron_of_rhoUnionSplit_apply hA' hB' hdisj' h _ _)]
    rw [← Fintype.sum_equiv (subsetBitSplitEquiv hR1R)
      (fun p : ((↥(relCompl A' A) → Bool) ×
          (↥(relCompl (relCompl (A' ∪ B') (A ∪ B)) (relCompl A' A)) → Bool)) =>
        X (bitsOn A' (patched (relCompl A' A) p.1 (extOf A (bitsOn A x))))
          (bitsOn A' (patched (relCompl A' A) p.1 (extOf A (bitsOn A y)))) *
        Y (bitsOn B' (patched (relCompl (relCompl (A' ∪ B') (A ∪ B)) (relCompl A' A)) p.2
            (extOf B (bitsOn B x))))
          (bitsOn B' (patched (relCompl (relCompl (A' ∪ B') (A ∪ B)) (relCompl A' A)) p.2
            (extOf B (bitsOn B y)))))
      (fun w : ↥(relCompl (A' ∪ B') (A ∪ B)) → Bool =>
        X (bitsOn A' (patched (relCompl (A' ∪ B') (A ∪ B)) w x))
          (bitsOn A' (patched (relCompl (A' ∪ B') (A ∪ B)) w y)) *
        Y (bitsOn B' (patched (relCompl (A' ∪ B') (A ∪ B)) w x))
          (bitsOn B' (patched (relCompl (A' ∪ B') (A ∪ B)) w y)))
      (fun p => by
        simp only [bitSplitEquiv_apply]
        rw [bitsOn_patch_join_left hA hB hdisj' p.1 p.2 x,
          bitsOn_patch_join_left hA hB hdisj' p.1 p.2 y,
          bitsOn_patch_join_right hA hB hdisj' p.1 p.2 x,
          bitsOn_patch_join_right hA hB hdisj' p.1 p.2 y,
          bitsOn_patched_extends_left hA p.1 x, bitsOn_patched_extends_left hA p.1 y,
          bitsOn_patched_extends_right hA hdisj' p.2 x, bitsOn_patched_extends_right hA hdisj' p.2 y])]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
  exact ⟨X', Y', kron_of_apply _ _ _ main⟩

end Subpair

/-! ### Upper closure and minimal witnesses -/

/-- Two sets on the two sides of a cut are disjoint. -/
lemma disjoint_of_subset_cut {n : ℕ} {S A B : Finset (Fin n)} (hA : A ⊆ S)
    (hB : B ⊆ complFinset S) : Disjoint A B :=
  Finset.disjoint_left.mpr fun _ haA hbB =>
    Finset.disjoint_left.mp (disjoint_complFinset S) (hA haA) (hB hbB)

/-- **`P9.113`: `corr(A, B)` is upward closed.** If `A ⊆ A'` and `B ⊆ B'` then
`corr(A, B) ⇒ corr(A', B')`. -/
theorem corrPair_mono {n : ℕ} {ψ : State n} {S A B A' B' : Finset (Fin n)}
    (hA : A ⊆ A') (hB : B ⊆ B') (hA' : A' ⊆ S) (hB' : B' ⊆ complFinset S)
    (h : CorrPair ψ S A B) : CorrPair ψ S A' B' := by
  obtain ⟨hA0, hB0, hd, hc⟩ := (corrPair_iff ψ S A B).mp h
  refine (corrPair_iff ψ S A' B').mpr
    ⟨hA', hB', disjoint_of_subset_cut hA' hB', ?_⟩
  rintro ⟨X, Y, hXY⟩
  apply hc
  obtain ⟨X', Y', h'⟩ := rhoUnionSplit_eq_kron_of_subset hA hB hA' hB'
    (disjoint_of_subset_cut hA' hB') hd hXY
  exact ⟨X', Y', h'⟩

/-- **Minimal witnesses exist.** Every correlated pair contains one that is correlated and has
no strictly smaller correlated sub-pair. -/
theorem exists_minimal_corrPair {n : ℕ} {ψ : State n} {S A B : Finset (Fin n)}
    (h : CorrPair ψ S A B) :
    ∃ A₀ B₀ : Finset (Fin n), A₀ ⊆ A ∧ B₀ ⊆ B ∧ CorrPair ψ S A₀ B₀ ∧
      ∀ A₁ B₁, A₁ ⊆ A₀ → B₁ ⊆ B₀ → CorrPair ψ S A₁ B₁ → A₁ = A₀ ∧ B₁ = B₀ := by
  classical
  set W : Finset (Finset (Fin n) × Finset (Fin n)) :=
    ((A.powerset ×ˢ B.powerset).filter (fun p => CorrPair ψ S p.1 p.2)) with hW
  have hmem : (A, B) ∈ W := by
    simp only [hW, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    exact ⟨⟨subset_rfl, subset_rfl⟩, h⟩
  obtain ⟨p₀, hp₀W, hmin⟩ := Finset.exists_min_image W (fun p => p.1.card + p.2.card) ⟨(A, B), hmem⟩
  simp only [hW, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp₀W
  obtain ⟨⟨hA₀, hB₀⟩, hc₀⟩ := hp₀W
  refine ⟨p₀.1, p₀.2, hA₀, hB₀, hc₀, ?_⟩
  rintro A₁ B₁ hA₁ hB₁ hc₁
  have hmem₁ : (A₁, B₁) ∈ W := by
    simp only [hW, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    exact ⟨⟨hA₁.trans hA₀, hB₁.trans hB₀⟩, hc₁⟩
  have h₁ := Finset.card_le_card hA₁
  have h₂ := Finset.card_le_card hB₁
  have hle : A₁.card + B₁.card = p₀.1.card + p₀.2.card :=
    le_antisymm (Nat.add_le_add (Finset.card_le_card hA₁) (Finset.card_le_card hB₁))
      (hmin (A₁, B₁) hmem₁)
  exact ⟨Finset.eq_of_subset_of_card_le hA₁ (by omega),
    Finset.eq_of_subset_of_card_le hB₁ (by omega)⟩

/-- A **minimal witness**: a correlated pair with no strictly smaller correlated sub-pair. -/
def MinimalCorrPair {n : ℕ} (ψ : State n) (S A B : Finset (Fin n)) : Prop :=
  CorrPair ψ S A B ∧ ∀ A₁ B₁, A₁ ⊆ A → B₁ ⊆ B → CorrPair ψ S A₁ B₁ → A₁ = A ∧ B₁ = B

/-- Every correlated pair contains a minimal witness. -/
theorem exists_minimalCorrPair {n : ℕ} {ψ : State n} {S A B : Finset (Fin n)}
    (h : CorrPair ψ S A B) :
    ∃ A₀ B₀ : Finset (Fin n), A₀ ⊆ A ∧ B₀ ⊆ B ∧ MinimalCorrPair ψ S A₀ B₀ :=
  exists_minimal_corrPair h

/-- **Minimal witnesses form an antichain**: two minimal witnesses that are comparable coincide. -/
theorem minimalCorrPair_antichain {n : ℕ} {ψ : State n} {S A₀ B₀ A₁ B₁ : Finset (Fin n)}
    (h₀ : MinimalCorrPair ψ S A₀ B₀) (h₁ : MinimalCorrPair ψ S A₁ B₁)
    (hA : A₀ ⊆ A₁) (hB : B₀ ⊆ B₁) : A₀ = A₁ ∧ B₀ = B₁ :=
  h₁.2 A₀ B₀ hA hB h₀.1

/-- **The top pair `(S, Sᶜ)` is correlated as soon as any pair is.** -/
theorem corrPair_top_of_corrPair {n : ℕ} {ψ : State n} {S A B : Finset (Fin n)}
    (h : CorrPair ψ S A B) : CorrPair ψ S S (complFinset S) := by
  obtain ⟨hA, hB, hd, hc⟩ := (corrPair_iff ψ S A B).mp h
  exact corrPair_mono hA hB subset_rfl subset_rfl ((corrPair_iff ψ S A B).mpr ⟨hA, hB, hd, hc⟩)

end

end QuantumComplexityTheory.Shallow2DBoundary
