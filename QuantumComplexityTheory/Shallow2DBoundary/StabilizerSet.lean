/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.StabilizerClassify

set_option autoImplicit false

/-!

# The stabilizer set as a finite set

The 32 stabilizers of the even-parity state form the finite set
`codeStabilizers`; the classification says this is exactly the stabilizer set.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

deriving instance DecidableEq for PauliString

/-- The even-weight subsets of `Fin 5`. -/
def evenSets : Finset (Finset (Fin 5)) :=
  Finset.univ.filter (fun A => Even A.card)

/-- The 32 Pauli stabilizers of the even-parity state. -/
def codeStabilizers : Finset (PauliString 5) :=
  (evenSets.image (fun A => (⟨A, ∅⟩ : PauliString 5))) ∪
    (evenSets.image (fun A => (⟨A, Finset.univ⟩ : PauliString 5)))

lemma card_evenSets : evenSets.card = 16 := by
  decide

lemma card_codeStabilizers : codeStabilizers.card = 32 := by
  decide

/-- Membership in `codeStabilizers` is exactly the classification condition. -/
lemma mem_codeStabilizers_iff (P : PauliString 5) :
    P ∈ codeStabilizers ↔ Even P.xset.card ∧ (P.zset = ∅ ∨ P.zset = Finset.univ) := by
  constructor
  · intro h
    simp only [codeStabilizers, Finset.mem_union, Finset.mem_image, evenSets,
      Finset.mem_filter, Finset.mem_univ, true_and] at h
    rcases h with ⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩
    · exact ⟨hA, Or.inl rfl⟩
    · exact ⟨hA, Or.inr rfl⟩
  · rintro ⟨hA, hz | hz⟩
    · refine Finset.mem_union.mpr (Or.inl ?_)
      exact Finset.mem_image.mpr ⟨P.xset, by simpa [evenSets] using hA, by cases P; simp_all⟩
    · refine Finset.mem_union.mpr (Or.inr ?_)
      exact Finset.mem_image.mpr ⟨P.xset, by simpa [evenSets] using hA, by cases P; simp_all⟩

/-- **The stabilizer set is exactly `codeStabilizers`.** -/
theorem stabilizes_iff_mem (P : PauliString 5) :
    pauliApply P evenState = evenState ↔ P ∈ codeStabilizers := by
  constructor
  · intro h
    exact mem_codeStabilizers_iff P |>.mpr (stabilizer_classification P h)
  · intro h
    obtain ⟨hA, hz | hz⟩ := mem_codeStabilizers_iff P |>.mp h
    · have hP : P = (⟨P.xset, ∅⟩ : PauliString 5) := by cases P; simp_all
      rw [hP]
      exact pauliApply_X_even P.xset hA
    · have hP : P = (⟨P.xset, Finset.univ⟩ : PauliString 5) := by cases P; simp_all
      rw [hP]
      have h := pauliApply_stabilizer P.xset hA true
      simpa using h

end QuantumComplexityTheory.Shallow2DBoundary
