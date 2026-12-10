import QuantumComplexityTheory.Shallow2DBoundary.DistanceSegments
import QuantumComplexityTheory.Shallow2DBoundary.ConeStrip
import QuantumComplexityTheory.Shallow2DBoundary.ConeBlocks

/- Both providers are existing non-module files. Keep their two column
interfaces available together through ordinary imports. -/

open QuantumComplexityTheory.Shallow2DBoundary

namespace QuantumComplexityTheoryTests.Shallow2DColumnNamespaceRegression

#check (colSet : {W : Nat} → Finset (Fin W) → Finset Nat)
#check (coneColumnVertices : (W H c : Nat) → Finset (GridV W H))

example {W : Nat} (C : Finset (Fin W)) : colSet C = C.image Fin.val := rfl

example (W H c : Nat) :
    coneColumnVertices W H c = Finset.univ.filter (fun v : GridV W H => v.1.val = c) := rfl

example {W : Nat} {C : Finset (Fin W)} {i : Nat} :
    i ∈ colSet C ↔ ∃ c ∈ C, c.val = i := mem_colSet

example {W H c : Nat} {v : GridV W H} :
    v ∈ coneColumnVertices W H c ↔ v.1.val = c := mem_coneColumnVertices

end QuantumComplexityTheoryTests.Shallow2DColumnNamespaceRegression
