/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.Block
import QuantumComplexityTheory.Shallow2DBoundary.CorrUpperClosure
import QuantumComplexityTheory.Shallow2DBoundary.AllCutExactness
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!

# P9.115: the literal block-localisation claim of `P31-5(i)` is **false**

Source: `RANK1-VERIFY2-P31.md`, proposition P31-5(i) (inventory label P9.115): "if `corr(A, B)` holds
then `A ∪ B` is contained in a single finest block of the state `. The source's proof only shows that
pairs inside *different* blocks factorise; the stated conclusion is stronger and false.

**Counterexample (3 sites).** Let `|ψ⟩ = |Bell_{01}⟩ ⊗ |0_2⟩` (amplitudes `1` when `x₀ = x₁`). Its
finest blocks are `{0,1}` and `{2}`. Take the cut `S = {0}` and the witness

`A = {0} ⊆ S`,  `B = {1,2} ⊆ Sᶜ`.

Then `A ∪ B = {0,1,2}` spans both blocks, yet `corr(A,B)` holds: the reindexed reduced state is not a
single Kronecker product. Indeed, writing `X` for the `A`-factor and `Y` for the `B`-factor of a
hypothetical decomposition, the four diagonal entries at the assignments
`(A = 0/1) × (B = 00/10)` read

`X(a0,a0)Y(b,b) = 1, 0, 0, 1`  for  `(a0, b) = (0,00), (1,00), (0,10), (1,10)`,

and the first two force `X(0,0) ≠ 0`, `X(1,1) = 0`, the third forces `Y(10,10) = 0`, and the fourth
then gives `1 = X(1,1)Y(10,10) = 0` — a contradiction.

**What is formalised.** The counterexample: the state (`psi`), its finest blocks (`{0,1}`, `{2}`), the
correlated pair (`corrPair_exists`) and the fact that no single block contains `A ∪ B`
(`not_contained_in_block`), packaged as `literal_claim_false`.

**Not formalised.** The true replacement of P31-5(i) (`t_×` in terms of cut blocks) and P31-5(ii)/(iii);
also the *converse* claim that a block containing both `A` and `B` is needed is not stated here.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.WitnessBlockLocalization

open QuantumComplexityTheory.Shallow2DBoundary
open scoped BigOperators ComplexConjugate

/-- The Bell amplitudes on the sites `{0,1}`. -/
def uBell : (↥({0, 1} : Finset (Fin 3)) → Bool) → ℂ :=
  fun a => if a ⟨0, by decide⟩ = a ⟨1, by decide⟩ then 1 else 0

/-- The trivial factor `1` on the complement of `{0,1}` (i.e. `|0⟩` on site `2`). -/
def vOne : (↥(Finset.univ.filter (fun q : Fin 3 => q ∉ ({0, 1} : Finset (Fin 3)))) → Bool) → ℂ :=
  fun _ => 1

/-- The 3-site state `|Bell_{01}⟩ ⊗ |0_2⟩`. -/
def psi : State 3 := productState ({0, 1} : Finset (Fin 3)) uBell vOne

/-- The amplitudes of `psi`: `1` when `x₀ = x₁`, else `0`. -/
lemma psi_apply (x : BitString 3) : psi x = if x 0 = x 1 then 1 else 0 := by
  simp [psi, productState, uBell, vOne]

/-- `psi` is nonzero. -/
lemma psi_ne_zero : psi ≠ 0 := by
  intro h
  have hx := congrFun h (fun _ => false)
  simp [psi_apply] at hx

/-- The cut `{0,1}` is rank one (`psi` factorises across it by construction). -/
lemma isRankOneCut_01 : IsRankOneCut psi ({0, 1} : Finset (Fin 3)) := by
  rw [isRankOneCut_iff_exists_productState]
  refine ⟨uBell, vOne, ?_, ?_, rfl⟩
  · intro h
    have hx := congrFun h (fun _ => false)
    simp [uBell] at hx
  · intro h
    have hx := congrFun h (fun _ => false)
    simp [vOne] at hx

/-- The complement factor of `psi` over the cut `{2}`: the Bell amplitudes on `{0,1}`. -/
def wBell : (↥(Finset.univ.filter (fun q : Fin 3 => q ∉ ({2} : Finset (Fin 3)))) → Bool) → ℂ :=
  fun a => if a ⟨0, by decide⟩ = a ⟨1, by decide⟩ then 1 else 0

/-- The cut `{2}` is rank one: `psi` also factorises as `1(x₂) · Bell(x₀,x₁)`. -/
lemma isRankOneCut_2 : IsRankOneCut psi ({2} : Finset (Fin 3)) := by
  rw [isRankOneCut_iff_exists_productState]
  refine ⟨(fun _ => (1 : ℂ)), wBell, ?_, ?_, ?_⟩
  · intro h
    have hx := congrFun h (fun _ => true)
    simp at hx
  · intro h
    have hx := congrFun h (fun _ => false)
    simp [wBell] at hx
  · funext x
    rw [psi_apply]
    simp [productState, wBell]

/-- **The block of site 0 is `{0,1}`-contained**: every block containing `0` lies inside the rank-one
cut `{0,1}`. -/
lemma blockOf_zero_subset : blockOf psi 0 ⊆ ({0, 1} : Finset (Fin 3)) :=
  blockOf_subset_of_mem_cutFamily (by decide) (mem_cutFamily.mpr isRankOneCut_01)

/-- Similarly for site `1`. -/
lemma blockOf_one_subset : blockOf psi 1 ⊆ ({0, 1} : Finset (Fin 3)) :=
  blockOf_subset_of_mem_cutFamily (by decide) (mem_cutFamily.mpr isRankOneCut_01)

/-- The block of site `2` lies inside `{2}`. -/
lemma blockOf_two_subset : blockOf psi 2 ⊆ ({2} : Finset (Fin 3)) :=
  blockOf_subset_of_mem_cutFamily (by decide) (mem_cutFamily.mpr isRankOneCut_2)

/-! ### The witness `S = {0}`, `A = {0}`, `B = {1,2}` -/

/-- The four bit strings used in the contradiction: `x₀ = 0/1` with `x₁ = 0/1` (and `x₂ = 0`). -/
def x000 : BitString 3 := fun _ => false
def x100 : BitString 3 := fun i => if i = 0 then true else false
def x010 : BitString 3 := fun i => if i = 1 then true else false
def x110 : BitString 3 := fun i => if i = 0 then true else if i = 1 then true else false

/-- The entry of the full reduced state on `univ` is `ψ x · conj (ψ x)`. -/
lemma rho_univ_diag (x : BitString 3) :
    rho psi (Finset.univ : Finset (Fin 3)) (bitsOn Finset.univ x) (bitsOn Finset.univ x) =
      psi x * star (psi x) := by
  rw [rho_univ_eq_vecMulVec]
  simp only [Matrix.vecMulVec_apply, glueBits_univ_apply]
  have h1 : (fun q : Fin 3 =>
      (bitsOn (Finset.univ : Finset (Fin 3)) x) ⟨q, Finset.mem_univ q⟩ : BitString 3) = x := by
    funext q
    rfl
  simp only [h1]

/-- A purely algebraic contradiction: four diagonal equations of a Kronecker product cannot all
hold (it is the `2 × 2` identity seen through two different `Y`-diagonal entries). -/
lemma kron_diag_contradiction {p q r s : ℂ}
    (h0 : (1 : ℂ) = p * r) (h1 : (0 : ℂ) = q * r)
    (h2 : (0 : ℂ) = p * s) (h3 : (1 : ℂ) = q * s) : False := by
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, mul_zero] at h0
    exact one_ne_zero h0
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, zero_mul] at h0
    exact one_ne_zero h0
  have hq0 : q = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h hr0
  have hs0 : s = 0 := by
    rcases mul_eq_zero.mp h2.symm with h | h
    · exact absurd h hp0
    · exact h
  rw [hq0, hs0, mul_zero] at h3
  exact one_ne_zero h3

/-- **`corr(A,B)` holds for `S = {0}`, `A = {0}`, `B = {1,2}`.** -/
theorem corrPair_exists :
    CorrPair psi ({0} : Finset (Fin 3)) ({0} : Finset (Fin 3))
      (({1, 2} : Finset (Fin 3))) := by
  refine (corrPair_iff psi _ _ _).mpr ?_
  have hA : ({0} : Finset (Fin 3)) ⊆ ({0} : Finset (Fin 3)) := subset_rfl
  have hB : ({1, 2} : Finset (Fin 3)) ⊆ complFinset ({0} : Finset (Fin 3)) := by decide
  have hdisj : Disjoint ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) := by decide
  refine ⟨hA, hB, hdisj, ?_⟩
  rintro ⟨X, Y, hk⟩
  -- the union is the full set
  have hAUB : ({0} : Finset (Fin 3)) ∪ {1, 2} = Finset.univ := by decide
  -- the entry formula at a pair of equal full strings
  have key : ∀ x : BitString 3,
      psi x * star (psi x) = X (bitsOn ({0} : Finset (Fin 3)) x) (bitsOn ({0} : Finset (Fin 3)) x) *
        Y (bitsOn ({1, 2} : Finset (Fin 3)) x) (bitsOn ({1, 2} : Finset (Fin 3)) x) := by
    intro x
    have h := kron_of_rhoUnionSplit_apply hA hB hdisj hk x x
    rw [hAUB] at h
    rwa [rho_univ_diag] at h
  -- diagonal entries at the four assignments, with the amplitudes evaluated
  have e0 := key x000
  have e1 := key x100
  have e2 := key x010
  have e3 := key x110
  have h000 : psi x000 * star (psi x000) = (1 : ℂ) := by simp [psi_apply, x000]
  have h100 : psi x100 * star (psi x100) = (0 : ℂ) := by simp [psi_apply, x100]
  have h010 : psi x010 * star (psi x010) = (0 : ℂ) := by simp [psi_apply, x010]
  have h110 : psi x110 * star (psi x110) = (1 : ℂ) := by simp [psi_apply, x110]
  rw [h000] at e0
  rw [h100] at e1
  rw [h010] at e2
  rw [h110] at e3
  -- the A-assignments of x000 and x010 coincide, of x100 and x110 coincide
  have hA00 : bitsOn ({0} : Finset (Fin 3)) x000 = bitsOn ({0} : Finset (Fin 3)) x010 := by
    funext i
    have hi : (i : Fin 3) = 0 := Finset.mem_singleton.mp i.2
    simp [bitsOn, hi, x000, x010]
  have hA11 : bitsOn ({0} : Finset (Fin 3)) x100 = bitsOn ({0} : Finset (Fin 3)) x110 := by
    funext i
    have hi : (i : Fin 3) = 0 := Finset.mem_singleton.mp i.2
    simp [bitsOn, hi, x100, x110]
  -- the B-assignments of x000 and x100 coincide, of x010 and x110 coincide
  have hB00 : bitsOn ({1, 2} : Finset (Fin 3)) x000 = bitsOn ({1, 2} : Finset (Fin 3)) x100 := by
    funext i
    have hi : (i : Fin 3) = 1 ∨ (i : Fin 3) = 2 := by
      have := i.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this
    rcases hi with hi | hi <;> simp [bitsOn, hi, x000, x100]
  have hB11 : bitsOn ({1, 2} : Finset (Fin 3)) x010 = bitsOn ({1, 2} : Finset (Fin 3)) x110 := by
    funext i
    have hi : (i : Fin 3) = 1 ∨ (i : Fin 3) = 2 := by
      have := i.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this
    rcases hi with hi | hi <;> simp [bitsOn, hi, x010, x110]
  -- the four diagonal equations in factored form
  have e0' : (1 : ℂ) = X (bitsOn ({0} : Finset (Fin 3)) x000) (bitsOn ({0} : Finset (Fin 3)) x000) *
      Y (bitsOn ({1, 2} : Finset (Fin 3)) x000) (bitsOn ({1, 2} : Finset (Fin 3)) x000) := e0
  have e1' : (0 : ℂ) = X (bitsOn ({0} : Finset (Fin 3)) x100) (bitsOn ({0} : Finset (Fin 3)) x100) *
      Y (bitsOn ({1, 2} : Finset (Fin 3)) x000) (bitsOn ({1, 2} : Finset (Fin 3)) x000) := by
    rw [← hB00] at e1
    exact e1
  have e2' : (0 : ℂ) = X (bitsOn ({0} : Finset (Fin 3)) x000) (bitsOn ({0} : Finset (Fin 3)) x000) *
      Y (bitsOn ({1, 2} : Finset (Fin 3)) x010) (bitsOn ({1, 2} : Finset (Fin 3)) x010) := by
    rw [← hA00] at e2
    exact e2
  have e3' : (1 : ℂ) = X (bitsOn ({0} : Finset (Fin 3)) x100) (bitsOn ({0} : Finset (Fin 3)) x100) *
      Y (bitsOn ({1, 2} : Finset (Fin 3)) x010) (bitsOn ({1, 2} : Finset (Fin 3)) x010) := by
    rw [← hA11, ← hB11] at e3
    exact e3
  exact kron_diag_contradiction e0' e1' e2' e3'

/-- **No single block contains `A ∪ B`.** -/
theorem not_contained_in_block :
    ∀ x : Fin 3, ¬ (({0} : Finset (Fin 3)) ∪ {1, 2} ⊆ blockOf psi x) := by
  have hAUB : ({0} : Finset (Fin 3)) ∪ {1, 2} = Finset.univ := by decide
  intro x hx
  fin_cases x
  · have h := blockOf_zero_subset
    have hmem : (2 : Fin 3) ∈ blockOf psi 0 := hx (by rw [hAUB]; exact Finset.mem_univ 2)
    have : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := h hmem
    simp at this
  · have h := blockOf_one_subset
    have hmem : (2 : Fin 3) ∈ blockOf psi 1 := hx (by rw [hAUB]; exact Finset.mem_univ 2)
    have : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := h hmem
    simp at this
  · have h := blockOf_two_subset
    have hmem : (0 : Fin 3) ∈ blockOf psi 2 := hx (by rw [hAUB]; exact Finset.mem_univ 0)
    have : (0 : Fin 3) ∈ ({2} : Finset (Fin 3)) := h hmem
    simp at this

/-- **P9.115, the refutation**: there is a state, a cut and a witness `corr(A,B)` with `A ∪ B`
spanning two different finest blocks — the literal statement of `P31-5(i)` is false. -/
theorem literal_claim_false :
    ∃ (S A B : Finset (Fin 3)), CorrPair psi S A B ∧ A ∪ B = Finset.univ ∧
      ∀ x : Fin 3, ¬ (A ∪ B ⊆ blockOf psi x) :=
  ⟨{0}, {0}, {1, 2}, corrPair_exists, by decide, not_contained_in_block⟩

end QuantumComplexityTheory.Shallow2DBoundary.WitnessBlockLocalization
