module

public import QuantumComplexityTheory.EastTerminalGlassRelaxation.Round3

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open QuantumComplexityTheory.EastTerminalGlassRelaxation

@[expose] public section

example {h : ℕ} (x : Fin h → Bool) (i : Fin h) :
    eastUpdate (prefixFilled x i.val) (prefixFilled x (i.val + 1)) i :=
  east_fill x i

example {h : ℕ} (y : Fin h → Bool) (i : Fin h) :
    eastUpdate (prefixFilled y (i.val + 1)) (prefixFilled y i.val) i :=
  east_restore y i

example {h : ℕ} (block : Finset (Fin h → Bool))
    (hsize : block.card < 2 ^ h) : ∃ y : Fin h → Bool, y ∉ block :=
  east_omitted_prefix block hsize

-- For an actual starting prefix and a capacity bound, the omitted target
-- has a legal restore route and the given prefix has a legal fill route.
example {h : ℕ} (x : Fin h → Bool) (block : Finset (Fin h → Bool))
    (hsize : block.card < 2 ^ h) :
    ∃ y : Fin h → Bool, y ∉ block ∧
      (∀ i : Fin h, eastUpdate (prefixFilled x i.val) (prefixFilled x (i.val + 1)) i) ∧
      (∀ i : Fin h, eastUpdate (prefixFilled y (i.val + 1)) (prefixFilled y i.val) i) := by
  obtain ⟨y, hy⟩ := east_omitted_prefix block hsize
  exact ⟨y, hy, east_fill x, east_restore y⟩

#print axioms QuantumComplexityTheory.EastTerminalGlassRelaxation.east_fill
#print axioms QuantumComplexityTheory.EastTerminalGlassRelaxation.east_restore
#print axioms QuantumComplexityTheory.EastTerminalGlassRelaxation.east_omitted_prefix

end
