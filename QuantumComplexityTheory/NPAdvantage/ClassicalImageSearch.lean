import QuantumComplexityTheory.NPAdvantage.ImageSearchModel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Basic
/-! Correctness of the actual finite-list classical image scan.

The candidate list and the public lift are inputs.  The coverage assumption
concerns every assignment's evaluated syndrome, so the returned value is a
globally optimal assignment, rather than just an optimal syndrome value.
Neither certificate generation nor a machine-time bound is asserted here.
-/
set_option autoImplicit false

namespace QuantumComplexityTheory.NPAdvantage

/-- Processing candidates never increases the initial score. -/
theorem scanMin_le_initial {X : Type*} (score : X → ℕ)
    (initial : X) (candidates : List X) :
    score (scanMin score initial candidates) ≤ score initial := by
  induction candidates generalizing initial with
  | nil => exact le_rfl
  | cons candidate rest ih =>
      change score (scanMin score
        (if score candidate ≤ score initial then candidate else initial) rest) ≤
          score initial
      refine (ih _).trans ?_
      split_ifs with h
      · exact h
      · exact le_rfl

/-- The value actually returned by the fold has no larger score than any
candidate that occurs in its input list. -/
theorem scanMin_le_of_mem {X : Type*} (score : X → ℕ)
    (initial : X) (candidates : List X) (candidate : X)
    (hmem : candidate ∈ candidates) :
    score (scanMin score initial candidates) ≤ score candidate := by
  induction candidates generalizing initial with
  | nil => simp at hmem
  | cons first rest ih =>
      change score (scanMin score
        (if score first ≤ score initial then first else initial) rest) ≤
          score candidate
      rcases List.mem_cons.mp hmem with hfirst | hrest
      · subst candidate
        refine (scanMin_le_initial score _ rest).trans ?_
        split_ifs with h
        · exact le_rfl
        · exact Nat.le_of_lt (Nat.lt_of_not_ge h)
      · exact ih _ hrest

/-- G2a: an explicit complete coefficient scan and an image-covering public
lift return an assignment of globally least residual Hamming score. -/
theorem imageSearch_optimal
    (K ι κ ρ : Type*) [Zero K] [Fintype κ] [DecidableEq K]
    (evaluate : (ι → K) → (κ → K)) (lift : (ρ → K) → (ι → K))
    (target : κ → K) (candidates : List (ρ → K))
    (hcomplete : ∀ z, z ∈ candidates)
    (hcovers : ∀ x, ∃ z, evaluate (lift z) = evaluate x) :
    ∀ x, residualScore evaluate target
      (imageSearch evaluate lift target candidates) ≤
      residualScore evaluate target x := by
  intro x
  obtain ⟨z, hz⟩ := hcovers x
  calc
    residualScore evaluate target (imageSearch evaluate lift target candidates) ≤
        residualScore evaluate target (lift z) :=
      scanMin_le_of_mem (fun z => residualScore evaluate target (lift z))
        0 candidates z (hcomplete z)
    _ = residualScore evaluate target x := by
      unfold residualScore
      rw [hz]

/-- G2b: the complete duplicate-free coefficient list has exactly q^r entries.
This counts the actual scan inputs and does not construct a rank certificate. -/
theorem coefficientEnumeration_length
    (K : Type*) [Fintype K] [DecidableEq K] (r : ℕ)
    (candidates : List (Fin r → K))
    (hnodup : candidates.Nodup) (hcomplete : ∀ z, z ∈ candidates) :
    candidates.length = Fintype.card K ^ r := by
  have huniv : candidates.toFinset = Finset.univ := by
    ext z
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hcomplete z
  calc
    candidates.length = candidates.toFinset.card :=
      (List.toFinset_card_of_nodup hnodup).symm
    _ = Fintype.card (Fin r → K) := by rw [huniv, Finset.card_univ]
    _ = Fintype.card K ^ r := by rw [Fintype.card_fun, Fintype.card_fin]

end QuantumComplexityTheory.NPAdvantage
