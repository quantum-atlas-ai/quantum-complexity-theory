module

public import Mathlib.Data.Fintype.BigOperators

/-!

Legal prefix routes and capacity obstruction for East absorption blocks.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumComplexityTheory.EastTerminalGlassRelaxation

@[expose] public section

/-- Set the first `k` sites to vacancies and retain the remaining sites. -/
def prefixFilled {h : ℕ} (x : Fin h → Bool) (k : ℕ) (i : Fin h) : Bool :=
  if i.val < k then true else x i

/-- A boundary-legal single-site refresh, with all other sites fixed. -/
def eastUpdate {h : ℕ} (x y : Fin h → Bool) (i : Fin h) : Prop :=
  (∀ j : Fin h, j.val + 1 = i.val → x j = true) ∧
  (∀ j : Fin h, j ≠ i → x j = y j)

/-- Each left-to-right fill step is a legal East refresh. -/
theorem east_fill {h : ℕ} (x : Fin h → Bool) (i : Fin h) :
    eastUpdate (prefixFilled x i.val) (prefixFilled x (i.val + 1)) i := by
  constructor
  · intro j hj
    have hj' : j.val < i.val := by omega
    simp [prefixFilled, hj']
  · intro j hj
    have hne : j.val ≠ i.val := fun he => hj (Fin.ext he)
    by_cases hlt : j.val < i.val
    · have hlt' : j.val < i.val + 1 := by omega
      simp [prefixFilled, hlt, hlt']
    · have hlt' : ¬j.val < i.val + 1 := by omega
      simp [prefixFilled, hlt, hlt']

/-- Each right-to-left restore step is a legal East refresh. -/
theorem east_restore {h : ℕ} (y : Fin h → Bool) (i : Fin h) :
    eastUpdate (prefixFilled y (i.val + 1)) (prefixFilled y i.val) i := by
  obtain ⟨_, hagree⟩ := east_fill y i
  constructor
  · intro j hj
    have hj' : j.val < i.val + 1 := by omega
    simp [prefixFilled, hj']
  · intro j hj
    exact (hagree j hj).symm

/-- A block with fewer than `2^h` prefixes omits a target of the fill-restore schedule. -/
theorem east_omitted_prefix {h : ℕ} (block : Finset (Fin h → Bool))
    (hsize : block.card < 2 ^ h) : ∃ y : Fin h → Bool, y ∉ block := by
  classical
  by_contra! hfull
  have huniv : (Finset.univ : Finset (Fin h → Bool)) ⊆ block := fun x _ => hfull x
  have hcard := Finset.card_le_card huniv
  have hpow : (Finset.univ : Finset (Fin h → Bool)).card = 2 ^ h := by
    rw [Finset.card_univ, Fintype.card_fun]
    simp
  omega

end

end QuantumComplexityTheory.EastTerminalGlassRelaxation
