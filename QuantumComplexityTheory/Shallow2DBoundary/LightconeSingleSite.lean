/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ConeSeparation
import QuantumComplexityTheory.Shallow2DBoundary.BackwardConeIndependence
import QuantumComplexityTheory.Shallow2DBoundary.ProductRhoExpectation
import QuantumComplexityTheory.Shallow2DBoundary.CMI
import QuantumComplexityTheory.Shallow2DBoundary.LightconeIndependence
import QuantumComplexityTheory.Shallow2DBoundary.PauliSupport
import QuantumComplexityTheory.Shallow2DBoundary.GraphPauliProd

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!

# P9.122, single-site correlations vanish beyond the light cone (corrected form)

Source: `DELTA2D3-P32.md` §5 (inventory: P9.122). The source states that single-site correlations of
the depth-3 `H,V,H` family vanish for **column distance `≥ 3`**; the source's own correction records
that the distance-3 `ZZ` term is measured at `2.61 × 10^-2`, so exact vanishing only holds from
column distance `≥ 4`.

**What is formalised (the corrected direction).**

* `single_cone_colLe` / `single_cone_colGe`: the backward cone of a **single site** stays inside the
  columns `[c-2, c+2]`-type window (the exact bounds are `≤ c+1` for even `c`, `≤ c+2` for odd `c`,
  and dually for the lower end);
* `single_site_cones_disjoint`: sites with `col v ≥ col u + 4` have **disjoint backward cones** under
  any `IsP40Gates` gate list;
* `zz_correlation_zero`: consequently the `ZZ` connected correlation of two single-site Pauli `Z`
  operators at column distance `≥ 4` vanishes (via the general P9.50 machinery and the Pauli
  factorisation theorem `pauliExpectation_pauliMul_of_rhoUnionSplit_eq_kron`).

**The other direction** is in `LightconeDistanceThree.lean`: an exact counterexample showing that the
**literal** distance-3 statement fails (left site in an odd column, right site in an even column).  Which
distance-3 pairs are separated is settled in `LightconeParitySeparation.lean`: the correlation factorises
at distance 3 whenever the left column is even.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.LightconeSingleSite

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.ConeSeparation

noncomputable section

/-- The strip site `(c,h)` as an index in `Fin (W*2)`. -/
def qsite (W : ℕ) (c : Fin W) (h : Fin 2) : Fin (W * 2) :=
  site W c h

@[simp] lemma col_qsite (W : ℕ) (c : Fin W) (h : Fin 2) :
    col (qsite W c h) = c.val := by
  simp [qsite, col_site]

/-! ### Column bounds for the backward cone of a single site -/

/-- **Upper column bound of a single-site cone.** For a site in column `c` the cone stays in
columns `≤ c+1` when `c` is even and `≤ c+2` when `c` is odd. -/
theorem single_cone_colLe {W : ℕ} (gs : List (Gate (W * 2))) (hgs : IsP40Gates gs)
    (c : Fin W) (h : Fin 2) :
    ColLe (bcone {qsite W c h} gs) (if c.val % 2 = 0 then c.val + 1 else c.val + 2) := by
  obtain ⟨hOdd, hV, hEven, rfl, hOddP, hVP, hEvenP⟩ := hgs
  rw [List.append_assoc, bcone_append, bcone_append]
  -- the even intermediate bound `b₁`
  have hb1even : (if c.val % 2 = 0 then c.val else c.val + 1) % 2 = 0 := by
    split_ifs with hc <;> omega
  have hinit : ColLe ({qsite W c h} : Finset (Fin (W * 2)))
      (if c.val % 2 = 0 then c.val else c.val + 1) := by
    intro v hv
    rw [Finset.mem_singleton] at hv
    subst hv
    rw [col_qsite]
    split_ifs with hc <;> omega
  have h1 : ColLe (bcone {qsite W c h} hOdd) (if c.val % 2 = 0 then c.val else c.val + 1) :=
    hOddBlock_colLe _ hb1even hOdd hOddP _ hinit
  have h2 : ColLe (bcone (bcone {qsite W c h} hOdd) hV)
      (if c.val % 2 = 0 then c.val else c.val + 1) :=
    vBlock_colLe _ hV hVP _ h1
  have h3 : ColLe (bcone (bcone (bcone {qsite W c h} hOdd) hV) hEven)
      ((if c.val % 2 = 0 then c.val else c.val + 1) + 1) := by
    refine hEvenBlock_colLe _ (by omega) hEven hEvenP _ ?_
    exact ColLe.mono h2 (Nat.le_succ _)
  have hgoal : (if c.val % 2 = 0 then c.val + 1 else c.val + 2) =
      (if c.val % 2 = 0 then c.val else c.val + 1) + 1 := by
    split_ifs <;> omega
  rwa [hgoal]

/-- **Lower column bound of a single-site cone.** For a site in column `c` the cone stays in
columns `≥ c-2` when `c` is even and `≥ c-1` when `c` is odd (with `0` on the left boundary). -/
theorem single_cone_colGe {W : ℕ} (gs : List (Gate (W * 2))) (hgs : IsP40Gates gs)
    (c : Fin W) (h : Fin 2) :
    ColGe (bcone {qsite W c h} gs) (if c.val % 2 = 0 then c.val - 2 else c.val - 1) := by
  by_cases h0 : c.val = 0
  · -- the bound is `0`, which is trivial
    rw [ite_eq_left (by omega : c.val % 2 = 0)]
    rw [h0]
    intro v _
    omega
  obtain ⟨hOdd, hV, hEven, rfl, hOddP, hVP, hEvenP⟩ := hgs
  rw [List.append_assoc, bcone_append, bcone_append]
  -- odd intermediate bound `a₁ = if c odd then c else c-1`
  have ha1odd : (if c.val % 2 = 1 then c.val else c.val - 1) % 2 = 1 := by
    split_ifs with hc <;> omega
  have hinit : ColGe ({qsite W c h} : Finset (Fin (W * 2)))
      (if c.val % 2 = 1 then c.val else c.val - 1) := by
    intro v hv
    rw [Finset.mem_singleton] at hv
    subst hv
    rw [col_qsite]
    split_ifs with hc <;> omega
  have h1 : ColGe (bcone {qsite W c h} hOdd) (if c.val % 2 = 1 then c.val else c.val - 1) :=
    hOddBlock_colGe _ ha1odd hOdd hOddP _ hinit
  have h2 : ColGe (bcone (bcone {qsite W c h} hOdd) hV)
      (if c.val % 2 = 1 then c.val else c.val - 1) :=
    vBlock_colGe _ hV hVP _ h1
  have h3 : ColGe (bcone (bcone (bcone {qsite W c h} hOdd) hV) hEven)
      ((if c.val % 2 = 1 then c.val else c.val - 1) - 1) := by
    refine hEvenBlock_colGe _ (by omega) hEven hEvenP _ ?_
    exact ColGe.mono h2 (by split_ifs <;> omega)
  have hgoal : (if c.val % 2 = 0 then c.val - 2 else c.val - 1) =
      (if c.val % 2 = 1 then c.val else c.val - 1) - 1 := by
    split_ifs <;> omega
  rwa [hgoal]

/-! ### Cone separation for two single sites at column distance `≥ 4` -/

/-- **P9.122, the geometric core (corrected)**: two single sites at column distance `≥ 4` have
disjoint backward cones. -/
theorem single_site_cones_disjoint {W : ℕ} (gs : List (Gate (W * 2))) (hgs : IsP40Gates gs)
    {c1 c2 : Fin W} {h1 h2 : Fin 2} (hd : c1.val + 4 ≤ c2.val) :
    Disjoint (bcone {qsite W c1 h1} gs) (bcone {qsite W c2 h2} gs) := by
  have h1le := single_cone_colLe gs hgs c1 h1
  have h2ge := single_cone_colGe gs hgs c2 h2
  have hsep : (if c1.val % 2 = 0 then c1.val + 1 else c1.val + 2) <
      (if c2.val % 2 = 0 then c2.val - 2 else c2.val - 1) := by
    split_ifs <;> omega
  refine Finset.disjoint_left.mpr ?_
  intro v hv1 hv2
  have hv1' : col v ≤ (if c1.val % 2 = 0 then c1.val + 1 else c1.val + 2) := h1le v hv1
  have hv2' : (if c2.val % 2 = 0 then c2.val - 2 else c2.val - 1) ≤ col v := h2ge v hv2
  omega

/-! ### The Pauli `Z` string and the correlation -/

/-- The single-site Pauli `Z` operator at site `i`. -/
def ZString {n : ℕ} (i : Fin n) : PauliString n := ⟨∅, {i}⟩

lemma pauliSupport_ZString {n : ℕ} (i : Fin n) : pauliSupport (ZString i) = {i} := by
  simp [ZString, pauliSupport]

/-- The reduced state of a gate-list state has trace one. -/
lemma rho_trace_one_circuit {n : ℕ} (gs : List (Gate n)) (S : Finset (Fin n)) :
    (rho (applyGates gs (allZeroState n)) S).trace = 1 := by
  apply QuantumComplexityTheory.Shallow2DBoundary.rho_trace_eq_one_of_norm
  show normSq (applyGates gs (allZeroState n)) = 1
  rw [normSq_applyGates, normSq_allZeroState]

/-- **P9.122, the `ZZ` correlation**: at column distance `≥ 4` the connected correlation
`⟨Z_u Z_v⟩ - ⟨Z_u⟩⟨Z_v⟩` vanishes — equivalently the expectation of the product equals the product
of the expectations. -/
theorem zz_correlation_zero {W : ℕ} (gs : List (Gate (W * 2))) (hgs : IsP40Gates gs)
    {c1 c2 : Fin W} {h1 h2 : Fin 2} (hd : c1.val + 4 ≤ c2.val) :
    pauliExpectation (applyGates gs (allZeroState (W * 2)))
        (pauliMul (ZString (qsite W c1 h1)) (ZString (qsite W c2 h2))) =
      pauliExpectation (applyGates gs (allZeroState (W * 2))) (ZString (qsite W c1 h1)) *
        pauliExpectation (applyGates gs (allZeroState (W * 2))) (ZString (qsite W c2 h2)) := by
  have hb := single_site_cones_disjoint gs hgs (c1 := c1) (h1 := h1) (c2 := c2) (h2 := h2) hd
  have hne : qsite W c1 h1 ≠ qsite W c2 h2 := by
    intro h
    have hcol := congrArg col h
    rw [col_qsite, col_qsite] at hcol
    omega
  have hdisj : Disjoint ({qsite W c1 h1} : Finset (Fin (W * 2))) {qsite W c2 h2} := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_singleton] at hx hy
    exact hne (hx.symm.trans hy)
  have hB : ({qsite W c2 h2} : Finset (Fin (W * 2))) ⊆ complFinset {qsite W c1 h1} :=
    subset_complFinset_of_disjoint_right (disjoint_of_subset_bcone hb)
  have hX : rhoUnionSplit (applyGates gs (allZeroState (W * 2)))
      {qsite W c1 h1} {qsite W c1 h1} {qsite W c2 h2} (subset_refl _) hB
      (disjoint_of_subset_bcone hb) =
      kron (rho (applyGates gs (allZeroState (W * 2))) {qsite W c1 h1})
        (rho (applyGates gs (allZeroState (W * 2))) {qsite W c2 h2}) := by
    have hk := rho_union_eq_kron_of_bcone_disjoint gs {qsite W c1 h1} {qsite W c2 h2} hb
    rw [rhoUnionSplit]
    exact hk.symm
  have htrace : Matrix.trace (rho (applyGates gs (allZeroState (W * 2)))
      ({qsite W c1 h1} ∪ {qsite W c2 h2})) = 1 := rho_trace_one_circuit gs _
  have hPA : pauliSupport (ZString (qsite W c1 h1)) ⊆ {qsite W c1 h1} := by
    rw [pauliSupport_ZString]
  have hQB : pauliSupport (ZString (qsite W c2 h2)) ⊆ {qsite W c2 h2} := by
    rw [pauliSupport_ZString]
  exact pauliExpectation_pauliMul_of_rhoUnionSplit_eq_kron (subset_refl _) hB
    (disjoint_of_subset_bcone hb) _ _ hPA hQB _ _ hX htrace

/-- **P9.122, the summary**: (i) sites at column distance `≥ 4` have disjoint backward cones;
(ii) their `ZZ` correlations vanish. The literal distance-3 statement fails; the counterexample is in
`LightconeDistanceThree.lean`. -/
theorem lightcone_single_site_summary {W : ℕ} (gs : List (Gate (W * 2))) (hgs : IsP40Gates gs)
    {c1 c2 : Fin W} {h1 h2 : Fin 2} (hd : c1.val + 4 ≤ c2.val) :
    (Disjoint (bcone {qsite W c1 h1} gs) (bcone {qsite W c2 h2} gs)) ∧
      (pauliExpectation (applyGates gs (allZeroState (W * 2)))
          (pauliMul (ZString (qsite W c1 h1)) (ZString (qsite W c2 h2))) =
        pauliExpectation (applyGates gs (allZeroState (W * 2))) (ZString (qsite W c1 h1)) *
          pauliExpectation (applyGates gs (allZeroState (W * 2))) (ZString (qsite W c2 h2))) :=
  ⟨single_site_cones_disjoint gs hgs hd, zz_correlation_zero gs hgs hd⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.LightconeSingleSite
