import QuantumComplexityTheory.Shallow2DBoundary.MarginalProd2

set_option autoImplicit false

/-!

# `L9.52` (two-block case): additivity of the CMI over two independent blocks

Inventory row `L9.52` (source `P20-5`) states that for a product distribution
`p = ⊗_j p_j` whose components are labelled by a partition `Q_j` of the sites, the CMI
adds over the components:

`I_p(A : C | B) = ∑_j I_{p_j}(A_j : C_j | B_j)`.

This file proves the **two-block special case**: the sites are split into two disjoint
blocks `Q0`, `Q1` covering everything, `q0`, `q1` are normalised distributions on the
blocks, and `prod2 Q0 Q1 q0 q1` is their product on all sites (`MarginalProd2.lean`).
Then for all regions `A`, `B`, `C`:

`gCMI (prod2 q0 q1) A B C = gCMI q0 (A∩Q0) (B∩Q0) (C∩Q0) + gCMI q1 (A∩Q1) (B∩Q1) (C∩Q1)`,

where `partIn Q0 A` is the transcription of `A ∩ Q0` to the block's own index type.

The proof is the expansion of `gCMI` into four region entropies, the factorisation
`gRegionEntropy_prod2` of each of them over the two blocks, and the distribution of
`partIn` over unions (`partIn_union`); what remains is a rearrangement of the two
resulting `gCMI` expressions, closed by `ring`.

Scope. Two blocks only.  This does **not** prove the general finite-partition `L9.52`,
and it says nothing about the shallow-2d problem.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (Q0 Q1 : Finset ι)

/-- **Additivity of the CMI over two independent blocks** (two-block case of `L9.52`).

If `Q0`, `Q1` are disjoint and cover the sites, `q0`, `q1` are normalised distributions
on the blocks, and `prod2 Q0 Q1 q0 q1` is their product distribution on all sites, then
the CMI of the product is the sum of the CMIs of the two blocks, each taken on its own
part of the regions. -/
theorem gCMI_prod2 (hunion : Q0 ∪ Q1 = Finset.univ) (hdisj : Disjoint Q0 Q1)
    (q0 : Conf ↥Q0 → ℝ) (q1 : Conf ↥Q1 → ℝ)
    (hq0 : ∑ z, q0 z = 1) (hq1 : ∑ z, q1 z = 1) (A B C : Finset ι) :
    gCMI (prod2 Q0 Q1 q0 q1) A B C
      = gCMI q0 (partIn Q0 A) (partIn Q0 B) (partIn Q0 C)
        + gCMI q1 (partIn Q1 A) (partIn Q1 B) (partIn Q1 C) := by
  have hS := gRegionEntropy_prod2 Q0 Q1 hunion hdisj q0 q1 hq0 hq1
  simp only [gCMI, hS, partIn_union]
  ring

end

end QuantumComplexityTheory.Shallow2DBoundary
