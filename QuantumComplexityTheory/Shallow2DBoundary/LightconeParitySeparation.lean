/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.LightconeDistanceThree

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.122, supplement: which pairs at column distance 3 are separated

`LightconeSingleSite.lean` proves that two single sites at column distance `≥ 4` have disjoint backward cones, so
that their `ZZ` correlation factorises.  `LightconeDistanceThree.lean` gives an exact counterexample at distance 3,
for a left site in an **odd** column and a right site in an **even** column.  This module closes the gap between the
two and works for arbitrary single-site Pauli operators, not only `Z`.

* `singleConeUpper c` and `singleConeLower c` are the column bounds of the backward cone of a site in column `c`:
  `≤ c+1` and `≥ c-2` for even `c`, `≤ c+2` and `≥ c-1` for odd `c` (`single_cone_colLe`, `single_cone_colGe`).
* `cones_disjoint_of_colSep`: whenever `singleConeUpper c1 < singleConeLower c2`, the cones of the two sites are
  disjoint — for every gate list of the family.
* `pauli_expectation_mul_of_cones_disjoint`: disjoint cones imply that the expectation of a product of Pauli
  operators living on the two sites is the product of the expectations.
* `colSep_of_distance_ge_four` (distance `≥ 4`) and `colSep_distance_three_iff_left_even` (at distance 3 the
  criterion holds exactly when the left column is even).
* `pauli_factorisation_distance_three_left_even`: so at distance 3 with an even left column the correlation
  factorises, for every gate list of the family.
* `distance_three_left_odd_can_fail`: at distance 3 with an odd left column it can fail — the example of
  `LightconeDistanceThree.lean`.

So within the family the distance-3 pairs at which factorisation can fail are exactly those with an odd left
column, and there it does fail.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.LightconeParitySeparation

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.ConeSeparation
open QuantumComplexityTheory.Shallow2DBoundary.LightconeSingleSite
open QuantumComplexityTheory.Shallow2DBoundary.LightconeDistanceThree

noncomputable section

/-- The upper column bound of the backward cone of a site in column `c` (`single_cone_colLe`). -/
def singleConeUpper (c : ℕ) : ℕ := if c % 2 = 0 then c + 1 else c + 2

/-- The lower column bound of the backward cone of a site in column `c` (`single_cone_colGe`). -/
def singleConeLower (c : ℕ) : ℕ := if c % 2 = 0 then c - 2 else c - 1

/-! ### The two bounds as plain arithmetic -/

/-- The upper bound is `c + 1` for even `c` and `c + 2` for odd `c`. -/

lemma singleConeUpper_eq (c : ℕ) : singleConeUpper c = c + 1 + c % 2 := by
  unfold singleConeUpper
  split_ifs
  all_goals omega

/-- The lower bound is `c - 2` for even `c` and `c - 1` for odd `c`: pad `c` to the next even number and
subtract `2` (with the truncation of subtraction in `ℕ`, which gives `0` for `c ≤ 1`). -/
lemma singleConeLower_eq (c : ℕ) : singleConeLower c = (c + c % 2) - 2 := by
  unfold singleConeLower
  split_ifs
  all_goals omega

/-! ### Disjoint cones -/

/-- **The separation criterion.**  If the upper column bound of the left site is below the lower column bound of
the right site, the two backward cones are disjoint, for every gate list of the family. -/
theorem cones_disjoint_of_colSep {W : ℕ} (gs : List (Gate (W * 2))) (hgs : IsP40Gates gs)
    {c1 c2 : Fin W} {h1 h2 : Fin 2} (hsep : singleConeUpper c1.val < singleConeLower c2.val) :
    Disjoint (bcone {qsite W c1 h1} gs) (bcone {qsite W c2 h2} gs) := by
  have h1le := single_cone_colLe gs hgs c1 h1
  have h2ge := single_cone_colGe gs hgs c2 h2
  refine Finset.disjoint_left.mpr ?_
  intro v hv1 hv2
  have hv1' : col v ≤ (if c1.val % 2 = 0 then c1.val + 1 else c1.val + 2) := h1le v hv1
  have hv2' : (if c2.val % 2 = 0 then c2.val - 2 else c2.val - 1) ≤ col v := h2ge v hv2
  have hsep' : (if c1.val % 2 = 0 then c1.val + 1 else c1.val + 2) <
      (if c2.val % 2 = 0 then c2.val - 2 else c2.val - 1) := hsep
  omega

/-- **Disjoint cones factorise every single-site Pauli correlation.**  If the backward cones of the sites
`u = (c1,h1)` and `v = (c2,h2)` are disjoint, then for Pauli operators `P` on `u` and `Q` on `v`, the
expectation of the product is the product of the expectations. -/
theorem pauli_expectation_mul_of_cones_disjoint {W : ℕ} (gs : List (Gate (W * 2)))
    {c1 c2 : Fin W} {h1 h2 : Fin 2}
    (hb : Disjoint (bcone {qsite W c1 h1} gs) (bcone {qsite W c2 h2} gs))
    (P Q : PauliString (W * 2)) (hP : pauliSupport P ⊆ {qsite W c1 h1})
    (hQ : pauliSupport Q ⊆ {qsite W c2 h2}) :
    pauliExpectation (applyGates gs (allZeroState (W * 2))) (pauliMul P Q) =
      pauliExpectation (applyGates gs (allZeroState (W * 2))) P *
        pauliExpectation (applyGates gs (allZeroState (W * 2))) Q := by
  have hdisj : Disjoint ({qsite W c1 h1} : Finset (Fin (W * 2))) {qsite W c2 h2} :=
    disjoint_of_subset_bcone hb
  have hB : ({qsite W c2 h2} : Finset (Fin (W * 2))) ⊆ complFinset {qsite W c1 h1} :=
    subset_complFinset_of_disjoint_right hdisj
  have hX : rhoUnionSplit (applyGates gs (allZeroState (W * 2)))
      {qsite W c1 h1} {qsite W c1 h1} {qsite W c2 h2} (subset_refl _) hB hdisj =
      kron (rho (applyGates gs (allZeroState (W * 2))) {qsite W c1 h1})
        (rho (applyGates gs (allZeroState (W * 2))) {qsite W c2 h2}) := by
    have hk := rho_union_eq_kron_of_bcone_disjoint gs {qsite W c1 h1} {qsite W c2 h2} hb
    rw [rhoUnionSplit]
    exact hk.symm
  have htrace : Matrix.trace (rho (applyGates gs (allZeroState (W * 2)))
      ({qsite W c1 h1} ∪ {qsite W c2 h2})) = 1 := rho_trace_one_circuit gs _
  exact pauliExpectation_pauliMul_of_rhoUnionSplit_eq_kron (subset_refl _) hB hdisj P Q hP hQ _ _ hX htrace

/-- **The separated case.**  Pauli operators on two sites whose column bounds separate: the expectation of the
product is the product of the expectations, for every gate list of the family. -/
theorem pauli_factorisation_of_colSep {W : ℕ} (gs : List (Gate (W * 2))) (hgs : IsP40Gates gs)
    {c1 c2 : Fin W} {h1 h2 : Fin 2} (hsep : singleConeUpper c1.val < singleConeLower c2.val)
    (P Q : PauliString (W * 2)) (hP : pauliSupport P ⊆ {qsite W c1 h1})
    (hQ : pauliSupport Q ⊆ {qsite W c2 h2}) :
    pauliExpectation (applyGates gs (allZeroState (W * 2))) (pauliMul P Q) =
      pauliExpectation (applyGates gs (allZeroState (W * 2))) P *
        pauliExpectation (applyGates gs (allZeroState (W * 2))) Q :=
  pauli_expectation_mul_of_cones_disjoint gs (cones_disjoint_of_colSep gs hgs hsep) P Q hP hQ

/-! ### When the column bounds separate -/

/-- At column distance `≥ 4` the bounds always separate. -/
theorem colSep_of_distance_ge_four {c1 c2 : ℕ} (hd : c1 + 4 ≤ c2) :
    singleConeUpper c1 < singleConeLower c2 := by
  rw [singleConeUpper_eq, singleConeLower_eq]
  omega

/-- At column distance 3 the bounds separate exactly when the left column is even. -/
theorem colSep_distance_three_iff_left_even (c : ℕ) :
    singleConeUpper c < singleConeLower (c + 3) ↔ c % 2 = 0 := by
  rw [singleConeUpper_eq, singleConeLower_eq]
  omega

/-- **Distance 3 with an even left column: the correlation factorises**, for every gate list of the family and
for arbitrary single-site Pauli operators. -/
theorem pauli_factorisation_distance_three_left_even {W : ℕ} (gs : List (Gate (W * 2)))
    (hgs : IsP40Gates gs) {c1 c2 : Fin W} {h1 h2 : Fin 2} (hd : c2.val = c1.val + 3)
    (hc1 : c1.val % 2 = 0) (P Q : PauliString (W * 2)) (hP : pauliSupport P ⊆ {qsite W c1 h1})
    (hQ : pauliSupport Q ⊆ {qsite W c2 h2}) :
    pauliExpectation (applyGates gs (allZeroState (W * 2))) (pauliMul P Q) =
      pauliExpectation (applyGates gs (allZeroState (W * 2))) P *
        pauliExpectation (applyGates gs (allZeroState (W * 2))) Q := by
  refine pauli_factorisation_of_colSep gs hgs (c1 := c1) (h1 := h1) (c2 := c2) (h2 := h2) ?_ P Q hP hQ
  rwa [hd, colSep_distance_three_iff_left_even]

/-- **Beyond distance 2, the only pairs that are not covered by the separation criterion** are those at
distance 3 with an odd left column. -/
theorem pauli_factorisation_of_not_left_odd_distance_three {W : ℕ} (gs : List (Gate (W * 2)))
    (hgs : IsP40Gates gs) {c1 c2 : Fin W} {h1 h2 : Fin 2} (hd : c1.val + 3 ≤ c2.val)
    (h : c1.val + 4 ≤ c2.val ∨ c1.val % 2 = 0) (P Q : PauliString (W * 2))
    (hP : pauliSupport P ⊆ {qsite W c1 h1}) (hQ : pauliSupport Q ⊆ {qsite W c2 h2}) :
    pauliExpectation (applyGates gs (allZeroState (W * 2))) (pauliMul P Q) =
      pauliExpectation (applyGates gs (allZeroState (W * 2))) P *
        pauliExpectation (applyGates gs (allZeroState (W * 2))) Q := by
  refine pauli_factorisation_of_colSep gs hgs (c1 := c1) (h1 := h1) (c2 := c2) (h2 := h2) ?_ P Q hP hQ
  rcases h with h4 | hc
  · exact colSep_of_distance_ge_four h4
  · by_cases hd3 : c2.val = c1.val + 3
    · rw [hd3]
      exact (colSep_distance_three_iff_left_even c1.val).mpr hc
    · exact colSep_of_distance_ge_four (by omega)

/-! ### Sharpness -/

/-- **Distance 3 with an odd left column: factorisation can fail**, already for `Z` operators — the explicit
circuit of `LightconeDistanceThree.lean` on the `5 × 2` strip. -/
theorem distance_three_left_odd_can_fail :
    ∃ (W : ℕ) (gs : List (Gate (W * 2))) (c1 c2 : Fin W) (h1 h2 : Fin 2),
      IsP40Gates gs ∧ c2.val = c1.val + 3 ∧ c1.val % 2 = 1 ∧
      pauliExpectation (applyGates gs (allZeroState (W * 2)))
          (pauliMul (ZString (qsite W c1 h1)) (ZString (qsite W c2 h2))) ≠
        pauliExpectation (applyGates gs (allZeroState (W * 2))) (ZString (qsite W c1 h1)) *
          pauliExpectation (applyGates gs (allZeroState (W * 2))) (ZString (qsite W c2 h2)) :=
  ⟨5, exampleGates, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, exampleGates_isP40,
    by decide, by decide, zz_correlation_not_factorised_distance_three⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.LightconeParitySeparation
