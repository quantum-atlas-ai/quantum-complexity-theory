/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ValtLayers
import QuantumComplexityTheory.Shallow2DBoundary.DeterminantalStratum
import QuantumComplexityTheory.Shallow2DBoundary.RankMinorCriterion
import QuantumComplexityTheory.Shallow2DBoundary.FieldPhaseInvariance
import QuantumComplexityTheory.Shallow2DBoundary.PolynomialZeroMeasure
import QuantumComplexityTheory.Shallow2DBoundary.CutRankGeneratorBound
import QuantumComplexityTheory.Shallow2DBoundary.CutRankCounterexample

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.134: the determinantal strata of the `V_alt` circuit, for every rank bound `r`

Source: `VALT-CLASS-P34.md` §2.3, proposition P34-3.  With the one-qubit gates `U ∈ U(2)^{4n}` as real
parameters and a cut `S`, the source states:

1. `U ↦ B_S(U)` is polynomial, so `Θ_r(S) = {U : rank B_S(U) ≤ r}` is the determinantal variety of the
   `(r+1)`-minors;
2. for a cut crossed by a perfect matching the rank at some point is at least `2`, so `Θ_1(S)` is a proper
   subvariety with empty interior (the source adds a general-`r` sentence, see below);
3. on the diagonal subfamily the rank depends only on the support, so `Θ_r(S)` contains the subfamily or
   misses it.

**What is formalised, for the `V_alt` circuit itself** (the family
`CircuitOverRing.cutFamily su2Poly (valtLayers W H)` of `CircuitOverRing.lean`, i.e. the circuit
`L₃ · CZ(H₁) · L₂ · CZ(V_alt) · L₁ · CZ(H₀) · L₀`):

* `theta W H S r` is `Θ_r(S)`.  `mem_theta_iff`: it is exactly the set of parameters at which the cut matrix
  has rank at most `r`; `isClosed_theta`: it is closed.
* `rank_at_p₀`: at the point `p₀ = (i · Hadamard, identity, identity, identity)` the cut matrix has rank
  `2 ^ ρ(S)`, where `ρ(S) = f2Rank (gAltEdgeFinset W H) S` is the `F₂`-rank of the crossing matrix of `G_alt`.
  Hence `theta_ne_univ_of_lt` and `interior_theta_eq_empty_of_lt`: for every `r < 2 ^ ρ(S)`, `Θ_r(S)` is a
  proper closed subset with empty interior.  For `r = 1` this needs nothing about `S` but `S ≠ ∅, ⊤`
  (`theta_one_proper`).
* `graphCutRank_eq_card`: when in the crossing matrix every row has exactly one entry and no column has
  two (a cut crossed by a perfect matching covering it, with no other crossing edge), `ρ(S) = |S|`.  For the
  first column of the `4 × 2` grid this gives `ρ = |S|`, an instance where the source's sentence
  "`r < min(2 ^ |S|, 2 ^ |Sᶜ|)`" holds as stated (`theta_columnZero_of_lt`).
* `rank_eq_two_pow_f2Rank_of_mem_diagonalSubfamily`: on the diagonal subfamily (invertible gates, the gates of
  the layers `1` and `2` diagonal, the layer `0` preparing a fully supported product state) the cut rank is
  `2 ^ ρ(S)`, for every choice of angles.  So `Θ_r(S)` contains the whole subfamily or none of it
  (`theta_diagonal`).

**Two corrections of the source, recorded.**

* The source evaluates the rank at the all-`Hadamard` point `U_H` and uses that the state there is
  `CZ₂ CZ₁ CZ₀ |+⟩^{⊗n}`.  With all four layers equal to `H` this is not the circuit state once `H₁` is
  non-empty (`BrickworkSpecializes.lean`).  The rank is `2 ^ ρ(S)` at the point `p₀` above, which is what the
  proofs use.
* The sentence "`Θ_r(S)` is proper for all `r < min(2 ^ |S|, 2 ^ |Sᶜ|)`" does not follow for a general cut
  crossed by a perfect matching: at `p₀` the rank is `2 ^ ρ(S)` and `ρ(S)` can be smaller than `|S|`.  For the
  source's own example (`W = 4`, `S` = columns `0, 1`) only the cells of column `1` have a crossing edge, so
  `ρ(S) = H` there, not `2H` — which agrees with the rank `2 ^ H` the source records for that cut.  What is
  proved is the exact statement "`r < 2 ^ ρ(S)`", plus `ρ(S) = |S|` in the case where every cell of `S` is
  matched across the cut.  (Numerically, a probe script: `ρ = H` on that cut for the grids `4 × 2`,
  `4 × 3`, `5 × 2`; and on the `4 × 2` grid the cut rank of that cut is `4 = 2 ^ H` at random generic
  parameter points as well, so there the sentence fails from `r = 4 = 2 ^ H` on.  This last point is a
  numeric observation, not formalised.)

`DeterminantalStratum.lean` and `RankMinorCriterion.lean` contain the model-level algebra; this module
instantiates it for the circuit and adds the two inputs it needs (the rank at `p₀`, the rank on the
diagonal subfamily).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.DeterminantalStratumValt

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.CircuitOverRing
open QuantumComplexityTheory.Shallow2DBoundary.BrickworkSpecializes
open QuantumComplexityTheory.Shallow2DBoundary.ValtLayers
open QuantumComplexityTheory.Shallow2DBoundary.DeterminantalStratum
open QuantumComplexityTheory.Shallow2DBoundary.RankMinorCriterion
open QuantumComplexityTheory.Shallow2DBoundary.GenericPointDecision
open QuantumComplexityTheory.Shallow2DBoundary.GenericPromiseAlgorithm
open QuantumComplexityTheory.Shallow2DBoundary.PolynomialZeroMeasure
open QuantumComplexityTheory.Shallow2DBoundary.RankOneMeasureZero

noncomputable section

variable (W H : ℕ)

/-! ### The strata -/

/-- The one-qubit gates of the `V_alt` circuit on the `W × H` grid at the parameter point `p`. -/
def gatesAt (p : Fin (16 * (W * H)) → ℝ) (k : Fin 4) (q : Fin (W * H)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (su2Poly k q).map (evalAt p)

lemma gatesAt_eq (p : Fin (16 * (W * H)) → ℝ) :
    gatesAt W H p = circuitAt p su2Poly (valtLayers W H) := rfl

/-- **`Θ_r(S)`**: the determinantal stratum of the cut `S` in the parameter space of the `V_alt` circuit —
the parameters at which every `(r+1)`-minor of the cut matrix vanishes. -/
def theta (S : Finset (Fin (W * H))) (r : ℕ) : Set (Fin (16 * (W * H)) → ℝ) :=
  stratum (CircuitOverRing.cutFamily su2Poly (valtLayers W H) S) r

/-- **Part 1 of the proposition**: `Θ_r(S)` is exactly the set of parameters at which the cut matrix of the
circuit has rank at most `r`. -/
theorem mem_theta_iff (S : Finset (Fin (W * H))) (r : ℕ) (p : Fin (16 * (W * H)) → ℝ) :
    p ∈ theta W H S r ↔
      cutRank (brickworkR (circuitAt p su2Poly (valtLayers W H)) (valtLayers W H)
        (initStateR (W * H) ℂ)) S ≤ r := by
  rw [theta, mem_stratum_iff_rank_le, rank_polyMat_cutFamily]

/-- **`Θ_r(S)` is closed**: it is defined by the vanishing of finitely many polynomials. -/
theorem isClosed_theta (S : Finset (Fin (W * H))) (r : ℕ) : IsClosed (theta W H S r) := by
  have hset : theta W H S r =
      ⋂ rc : ((Fin (r + 1) → Fin (2 ^ (W * H))) × (Fin (r + 1) → Fin (2 ^ (W * H)))),
        {p : Fin (16 * (W * H)) → ℝ |
          evalAt p (minorDet (CircuitOverRing.cutFamily su2Poly (valtLayers W H) S) rc.1 rc.2) = 0} := by
    ext p
    unfold theta stratum
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h i
      exact h i.1 i.2
    · intro h a b
      exact h (a, b)
  rw [hset]
  exact isClosed_iInter_of_fintype _ (fun rc => isClosed_zeroLocus _)

/-! ### The rank at the graph-state point -/

/-- At the point `p₀ = (i · Hadamard, identity, identity, identity)` the circuit state is the graph state of
`G_alt` (`BrickworkSpecializes.lean`), so the cut matrix has rank `2 ^ ρ(S)`. -/
theorem rank_at_p₀ (S : Finset (Fin (W * H))) :
    (polyMat (CircuitOverRing.cutFamily su2Poly (valtLayers W H) S) p₀).rank = 2 ^ f2Rank (gAltEdgeFinset W H) S := by
  rw [SpecializesTo_cutFamily (valtLayers W H) (disjoint_layerH0_layerV W H)
    (disjoint_layerH0_layerH1 W H) (disjoint_layerV_layerH1 W H) S, union_valtLayers,
    cutRank_gAltGraph_eq_two_pow_f2Rank]

/-- **Part 2 of the proposition, general `r`**: if `r < 2 ^ ρ(S)`, then `Θ_r(S)` is a proper subset of the
parameter space. -/
theorem theta_ne_univ_of_lt (S : Finset (Fin (W * H))) (r : ℕ)
    (h : r < 2 ^ f2Rank (gAltEdgeFinset W H) S) : theta W H S r ≠ Set.univ := by
  unfold theta
  exact stratum_proper_of_rank _ _ ⟨p₀, by rw [rank_at_p₀ W H S]; exact h⟩

/-- Under the same condition `Θ_r(S)` has empty interior. -/
theorem interior_theta_eq_empty_of_lt (S : Finset (Fin (W * H))) (r : ℕ)
    (h : r < 2 ^ f2Rank (gAltEdgeFinset W H) S) : interior (theta W H S r) = ∅ := by
  unfold theta
  exact stratum_interior_empty_of_rank _ _ ⟨p₀, by rw [rank_at_p₀ W H S]; exact h⟩

/-- Under the same condition `Θ_r(S)` misses the graph-state point. -/
theorem p₀_not_mem_theta_of_lt (S : Finset (Fin (W * H))) (r : ℕ)
    (h : r < 2 ^ f2Rank (gAltEdgeFinset W H) S) : p₀ ∉ theta W H S r := by
  intro hmem
  have hle := (mem_theta_iff W H S r p₀).mp hmem
  rw [← rank_polyMat_cutFamily, rank_at_p₀ W H S] at hle
  omega

/-- For `W, H ≥ 2` every non-trivial cut of `G_alt` has `ρ(S) ≥ 1`. -/
theorem two_le_two_pow_f2Rank (hW : 2 ≤ W) (hH : 2 ≤ H) (S : Finset (Fin (W * H)))
    (hS : S ∈ nontrivialCuts (n := W * H)) : 2 ≤ 2 ^ f2Rank (gAltEdgeFinset W H) S := by
  have hS' := (mem_nontrivialCuts_iff S).mp hS
  have h2 := two_le_cutRank_gAltGraph W H hW hH S hS'.1 hS'.2
  rwa [cutRank_gAltGraph_eq_two_pow_f2Rank] at h2

/-- **Part 2 of the proposition, `r = 1`, every non-trivial cut**: `Θ_1(S)` is a proper closed subset with
empty interior, and it misses the graph-state point. -/
theorem theta_one_proper (hW : 2 ≤ W) (hH : 2 ≤ H) (S : Finset (Fin (W * H)))
    (hS : S ∈ nontrivialCuts (n := W * H)) :
    theta W H S 1 ≠ Set.univ ∧ interior (theta W H S 1) = ∅ ∧ p₀ ∉ theta W H S 1 :=
  ⟨theta_ne_univ_of_lt W H S 1 (by have := two_le_two_pow_f2Rank W H hW hH S hS; omega),
   interior_theta_eq_empty_of_lt W H S 1 (by have := two_le_two_pow_f2Rank W H hW hH S hS; omega),
   p₀_not_mem_theta_of_lt W H S 1 (by have := two_le_two_pow_f2Rank W H hW hH S hS; omega)⟩

/-! ### Cuts crossed by a perfect matching -/

section Matching

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Field R]

omit [DecidableEq n] in
/-- A matrix `A` with `A Aᵀ = 1` has full row rank. -/
theorem rank_eq_card_of_mul_transpose_eq_one (A : Matrix m n R) (h : A * A.transpose = 1) :
    A.rank = Fintype.card m := by
  apply le_antisymm
  · exact le_of_eq_of_le (Matrix.rank_transpose A).symm (Matrix.rank_le_card_width A.transpose)
  · have h1 : (A * A.transpose).rank ≤ A.transpose.rank := Matrix.rank_mul_le_right _ _
    rw [h, Matrix.rank_one, Matrix.rank_transpose A] at h1
    exact h1

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- If every row of the crossing matrix has an entry, no row has two, and no column has two, then the
crossing matrix is a partial permutation matrix: `M Mᵀ = 1`. -/
theorem cutMat_mul_transpose_eq_one (G : Finset (α × α)) (S : Finset α)
    (hrow : ∀ u ∈ S, ∃ v, v ∉ S ∧ GraphAdj G u v)
    (hrowuniq : ∀ u ∈ S, ∀ v ∉ S, ∀ v' ∉ S, GraphAdj G u v → GraphAdj G u v' → v = v')
    (hcol : ∀ u ∈ S, ∀ u' ∈ S, ∀ v ∉ S, GraphAdj G u v → GraphAdj G u' v → u = u') :
    cutMat G S * (cutMat G S).transpose = 1 := by
  ext u u'
  by_cases huu' : u = u'
  · subst huu'
    obtain ⟨v₀, hv₀, hadj⟩ := hrow u u.2
    have hv₀c : v₀ ∈ Sᶜ := Finset.mem_compl.mpr hv₀
    rw [Matrix.mul_apply, Finset.sum_eq_single (⟨v₀, hv₀c⟩ : ↥Sᶜ)]
    · simp [cutMat, hadj]
    · intro v _ hne
      have hvne : v.1 ≠ v₀ := fun hcon => hne (Subtype.ext hcon)
      have hna : ¬ GraphAdj G u.1 v.1 := fun h =>
        hvne (hrowuniq u u.2 v.1 (Finset.mem_compl.mp v.2) v₀ hv₀ h hadj)
      simp [cutMat, hna]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have huu : (u : α) ≠ u' := fun hcon => huu' (Subtype.ext hcon)
    rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_right huu']
    apply Finset.sum_eq_zero
    intro v _
    by_cases h1 : GraphAdj G u.1 v.1
    · by_cases h2 : GraphAdj G u'.1 v.1
      · exact absurd (hcol u u.2 u' u'.2 v.1 (Finset.mem_compl.mp v.2) h1 h2) huu
      · simp [cutMat, h2]
    · simp [cutMat, h1]

/-- **The perfect-matching case**: if every cell of `S` has a crossing neighbour, no cell has two, and no
cell outside `S` has two neighbours in `S`, then `ρ(S) = |S|`. -/
theorem graphCutRank_eq_card (G : Finset (α × α)) (S : Finset α)
    (hrow : ∀ u ∈ S, ∃ v, v ∉ S ∧ GraphAdj G u v)
    (hrowuniq : ∀ u ∈ S, ∀ v ∉ S, ∀ v' ∉ S, GraphAdj G u v → GraphAdj G u v' → v = v')
    (hcol : ∀ u ∈ S, ∀ u' ∈ S, ∀ v ∉ S, GraphAdj G u v → GraphAdj G u' v → u = u') :
    graphCutRank G S = S.card := by
  unfold graphCutRank
  rw [rank_eq_card_of_mul_transpose_eq_one _ (cutMat_mul_transpose_eq_one G S hrow hrowuniq hcol)]
  simp

end Matching

/-- The adjacency of a finite edge set is decidable; this lets `decide` check small instances. -/
local instance {α : Type*} [DecidableEq α] (G : Finset (α × α)) : DecidableRel (GraphAdj G) :=
  fun _ _ => by unfold GraphAdj; infer_instance

/-- The first column of the `4 × 2` grid: the cells `(0,0)` and `(0,1)`. -/
def columnZero : Finset (Fin (4 * 2)) := {0, 1}

local instance (u : Fin (4 * 2)) :
    DecidablePred (fun v : Fin (4 * 2) => v ∉ columnZero ∧ GraphAdj (gAltEdgeFinset 4 2) u v) :=
  fun _ => by unfold GraphAdj; infer_instance

/-- On the first column of the `4 × 2` grid each cell has exactly one crossing neighbour (its partner in
column `1`), so the crossing matrix is a permutation matrix and `ρ = |S|`. -/
theorem f2Rank_columnZero : f2Rank (gAltEdgeFinset 4 2) columnZero = columnZero.card := by
  rw [f2Rank_eq_graphCutRank]
  exact graphCutRank_eq_card _ _ (by decide) (by decide) (by decide)

/-- So on this cut the rank at `p₀` is `min(2 ^ |S|, 2 ^ |Sᶜ|)`: the source's general-`r` sentence holds as
stated. -/
theorem two_pow_f2Rank_columnZero :
    2 ^ f2Rank (gAltEdgeFinset 4 2) columnZero =
      min (2 ^ columnZero.card) (2 ^ (Fintype.card (Fin (4 * 2)) - columnZero.card)) := by
  rw [f2Rank_columnZero]
  norm_num [columnZero]

/-- **The general-`r` statement on that cut**: for every `r < min(2 ^ |S|, 2 ^ |Sᶜ|) = 4` the stratum
`Θ_r(S)` is a proper closed subset with empty interior. -/
theorem theta_columnZero_of_lt {r : ℕ}
    (hr : r < min (2 ^ columnZero.card) (2 ^ (Fintype.card (Fin (4 * 2)) - columnZero.card))) :
    theta 4 2 columnZero r ≠ Set.univ ∧ interior (theta 4 2 columnZero r) = ∅ :=
  ⟨theta_ne_univ_of_lt 4 2 columnZero r (by rwa [two_pow_f2Rank_columnZero]),
   interior_theta_eq_empty_of_lt 4 2 columnZero r (by rwa [two_pow_f2Rank_columnZero])⟩

/-! ### The diagonal subfamily -/

section Diagonal

/-- A one-qubit gate that is diagonal in the computational basis. -/
def IsDiagonal1q (U : Matrix (Fin 2) (Fin 2) ℂ) : Prop := U 0 1 = 0 ∧ U 1 0 = 0

/-- A one-qubit gate whose image of `|0⟩` has both amplitudes nonzero. -/
def FullSupport1q (U : Matrix (Fin 2) (Fin 2) ℂ) : Prop := ∀ b : Bool, U (bitIdx b) 0 ≠ 0

/-- **The diagonal subfamily** of the `V_alt` family: every gate is invertible, the gates of the layers `1`
and `2` are diagonal, and the layer `0` prepares a product state with full support. -/
def diagonalSubfamily : Set (Fin (16 * (W * H)) → ℝ) :=
  {p | (∀ k q, IsUnit (gatesAt W H p k q).det) ∧
       (∀ k q, k = 1 ∨ k = 2 → IsDiagonal1q (gatesAt W H p k q)) ∧
       (∀ q, FullSupport1q (gatesAt W H p 0 q))}

variable {n : ℕ}

/-- One step of a layer of one-qubit gates. -/
lemma applyAllOnes_cons {R : Type*} [CommRing R] (i : Fin n) (v : Fin n → Matrix (Fin 2) (Fin 2) R)
    (ψ : BitString n → R) (l : List (Fin n)) :
    applyAllOnes (i :: l) v ψ = applyOne i (v i) (applyAllOnes l v ψ) := rfl

lemma sum_bool_eq (f : Bool → ℂ) : ∑ b : Bool, f b = f false + f true := by
  rw [show (Finset.univ : Finset Bool) = {false, true} by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton]

open Classical in
/-- One-qubit gates on a list without repetitions, applied to the zero state: the amplitude of `x` is the
product of the `|0⟩`-amplitudes of the gates if `x` is `false` outside the list, and `0` otherwise. -/
lemma applyAllOnes_initStateR (l : List (Fin n)) (hl : l.Nodup) (v : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ x : BitString n, applyAllOnes l v (initStateR n ℂ) x =
      if FalseOutside l x then (l.map (fun i => v i (bitIdx (x i)) 0)).prod else 0 := by
  induction l with
  | nil =>
    intro x
    simp [applyAllOnes, initStateR, FalseOutside]
  | cons i l ih =>
    have hnil : i ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    intro x
    show applyOne i (v i) (applyAllOnes l v (initStateR n ℂ)) x = _
    unfold applyOne
    rw [sum_bool_eq]
    simp only [ih hl', ite_eq_right (falseOutside_update_true hnil x), mul_zero, add_zero,
      falseOutside_update_false_iff hnil x]
    have hmap : ∀ l' : List (Fin n), i ∉ l' →
        l'.map (fun t => v t (bitIdx (Function.update x i false t)) 0) = l'.map (fun t => v t (bitIdx (x t)) 0) := by
      intro l'
      induction l' with
      | nil => intro _; rfl
      | cons t l' ih' =>
        intro hmem
        rw [List.map_cons, List.map_cons,
          Function.update_of_ne (fun hcon => hmem (by rw [hcon]; exact List.mem_cons_self ..)),
          ih' (fun hcon => hmem (List.mem_cons_of_mem _ hcon))]
    rw [hmap l hnil, List.map_cons, List.prod_cons, bitIdx_false]
    by_cases hc : FalseOutside (i :: l) x
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]

/-- The layer `0` prepares the product state with the single-qubit amplitudes of `|0⟩`. -/
lemma applyAllOnes_finRange_initStateR (v : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    applyAllOnes (List.finRange n) v (initStateR n ℂ) =
      productAmplitude (fun q b => v q (bitIdx b) 0) := by
  funext x
  have hout : FalseOutside (List.finRange n) x := fun j hj => absurd (List.mem_finRange j) hj
  rw [applyAllOnes_initStateR (List.finRange n) (List.nodup_finRange n) v x, ite_eq_left hout,
    productAmplitude_apply, Fin.prod_univ_def]

/-- A diagonal one-qubit gate multiplies the amplitude by its diagonal entry. -/
lemma applyOne_of_isDiagonal1q (i : Fin n) {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : IsDiagonal1q U)
    (ψ : State n) (x : BitString n) : applyOne i U ψ x = U (bitIdx (x i)) (bitIdx (x i)) * ψ x := by
  have hoff : ∀ a b : Fin 2, a ≠ b → U a b = 0 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [IsDiagonal1q]
  unfold applyOne
  rw [sum_bool_eq]
  cases hx : x i with
  | false =>
    simp only [bitIdx_false, bitIdx_true]
    rw [hoff 0 1 (by decide), zero_mul, add_zero, Function.update_eq_self_iff.mpr hx.symm]
  | true =>
    simp only [bitIdx_false, bitIdx_true]
    rw [hoff 1 0 (by decide), zero_mul, zero_add, Function.update_eq_self_iff.mpr hx.symm]

/-- A layer of diagonal gates multiplies the amplitude by the product of its diagonal entries. -/
lemma applyAllOnes_of_isDiagonal1q (l : List (Fin n)) (v : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hv : ∀ i, IsDiagonal1q (v i)) (ψ : State n) (x : BitString n) :
    applyAllOnes l v ψ x = (l.map (fun i => v i (bitIdx (x i)) (bitIdx (x i)))).prod * ψ x := by
  induction l with
  | nil => simp [applyAllOnes]
  | cons i l ih =>
    rw [applyAllOnes_cons, applyOne_of_isDiagonal1q i (hv i), ih, List.map_cons, List.prod_cons]
    ring

/-- A layer of invertible one-qubit gates does not change the cut rank. -/
lemma cutRank_applyAllOnes_eq (l : List (Fin n)) (v : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hv : ∀ i ∈ l, IsUnit (v i).det) (ψ : State n) (S : Finset (Fin n)) :
    cutRank (applyAllOnes l v ψ) S = cutRank ψ S := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [applyAllOnes_cons, applyOne_eq_apply1q,
      cutRank_apply1q_eq _ _ _ _ (hv i (List.mem_cons_self ..)),
      ih (fun j hj => hv j (List.mem_cons_of_mem _ hj))]

/-- The diagonal entries of an invertible diagonal gate are nonzero. -/
lemma isDiagonal1q_diag_ne_zero {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : IsDiagonal1q U)
    (hdet : IsUnit U.det) (b : Bool) : U (bitIdx b) (bitIdx b) ≠ 0 := by
  have hdet' : U.det = U 0 0 * U 1 1 := by rw [Matrix.det_fin_two, hU.1, hU.2]; ring
  have hprod : IsUnit (U 0 0 * U 1 1) := hdet' ▸ hdet
  have h0 : U 0 0 ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hprod
    exact not_isUnit_zero hprod
  have h1 : U 1 1 ≠ 0 := fun h1 => by
    rw [h1, mul_zero] at hprod
    exact not_isUnit_zero hprod
  cases b with
  | false => exact h0
  | true => exact h1

lemma czPhase_union_of_disjoint {A B : Finset (Fin n × Fin n)} (h : Disjoint A B) (x : BitString n) :
    czPhase (A ∪ B) x = czPhase A x * czPhase B x := Finset.prod_union h

/-- Two diagonal layers between three `CZ` layers, on top of a product state: the amplitudes are the
product amplitudes times the diagonal entries, times the `CZ` phase of the union of the layers. -/
lemma diagonal_layers (u : Fin 4 → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hu1 : ∀ q, IsDiagonal1q (u 1 q)) (hu2 : ∀ q, IsDiagonal1q (u 2 q))
    (E : Fin 3 → Finset (Fin n × Fin n))
    (h01 : Disjoint (E 0) (E 1)) (h02 : Disjoint (E 0) (E 2)) (h12 : Disjoint (E 1) (E 2))
    (f : Fin n → Bool → ℂ) (x : BitString n) :
    applyCZLayer (E 2) (applyAllOnes (List.finRange n) (u 2)
      (applyCZLayer (E 1) (applyAllOnes (List.finRange n) (u 1)
        (applyCZLayer (E 0) (productAmplitude f))))) x =
      czPhase (E 0 ∪ E 1 ∪ E 2) x *
        ∏ i, (f i (x i) * u 1 i (bitIdx (x i)) (bitIdx (x i)) * u 2 i (bitIdx (x i)) (bitIdx (x i))) := by
  have h1 := applyAllOnes_of_isDiagonal1q (List.finRange n) (u 1) hu1
    (applyCZLayer (E 0) (productAmplitude f)) x
  have h2 := applyAllOnes_of_isDiagonal1q (List.finRange n) (u 2) hu2
    (applyCZLayer (E 1) (applyAllOnes (List.finRange n) (u 1) (applyCZLayer (E 0) (productAmplitude f)))) x
  have hdisj : Disjoint (E 0 ∪ E 1) (E 2) := Finset.disjoint_union_left.mpr ⟨h02, h12⟩
  simp only [applyCZLayer, productAmplitude_apply, h2, h1, ← Fin.prod_univ_def, ← Fin.prod_univ_def,
    czPhase_union_of_disjoint hdisj, czPhase_union_of_disjoint h01, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib]
  ring

lemma applyCZLayer_eq_czState (E : Finset (Fin n × Fin n)) (ψ : State n) :
    applyCZLayer E ψ = czState E ψ := by
  funext x
  simp [applyCZLayer, czState, czPhase, mul_comm]

variable (W H : ℕ)

/-- The product amplitudes of the state obtained on the diagonal subfamily before the last `CZ` layer. -/
def diagAmp (p : Fin (16 * (W * H)) → ℝ) (q : Fin (W * H)) (b : Bool) : ℂ :=
  gatesAt W H p 0 q (bitIdx b) 0 * gatesAt W H p 1 q (bitIdx b) (bitIdx b) *
    gatesAt W H p 2 q (bitIdx b) (bitIdx b)

/-- **Part 3 of the proposition**: on the diagonal subfamily the cut rank is `2 ^ ρ(S)`, whatever the angles. -/
theorem rank_eq_two_pow_f2Rank_of_mem_diagonalSubfamily {p : Fin (16 * (W * H)) → ℝ}
    (hp : p ∈ diagonalSubfamily W H) (S : Finset (Fin (W * H))) :
    (polyMat (CircuitOverRing.cutFamily su2Poly (valtLayers W H) S) p).rank =
      2 ^ f2Rank (gAltEdgeFinset W H) S := by
  obtain ⟨hunit, hdiag, hfull⟩ := hp
  have hu1 : ∀ q, IsDiagonal1q (gatesAt W H p 1 q) := fun q => hdiag 1 q (Or.inl rfl)
  have hu2 : ∀ q, IsDiagonal1q (gatesAt W H p 2 q) := fun q => hdiag 2 q (Or.inr rfl)
  rw [rank_polyMat_cutFamily]
  unfold brickworkR
  rw [← gatesAt_eq W H p]
  rw [cutRank_applyAllOnes_eq _ _ (fun q _ => hunit 3 q), applyAllOnes_finRange_initStateR]
  have hf : ∀ q b, diagAmp W H p q b ≠ 0 := by
    intro q b
    unfold diagAmp
    have hd1 := isDiagonal1q_diag_ne_zero (hdiag 1 q (Or.inl rfl)) (hunit 1 q) b
    have hd2 := isDiagonal1q_diag_ne_zero (hdiag 2 q (Or.inr rfl)) (hunit 2 q) b
    exact mul_ne_zero (mul_ne_zero (hfull q b) hd1) hd2
  have hstate : applyCZLayer (valtLayers W H 2)
      (applyAllOnes (List.finRange (W * H)) (gatesAt W H p 2)
        (applyCZLayer (valtLayers W H 1) (applyAllOnes (List.finRange (W * H)) (gatesAt W H p 1)
          (applyCZLayer (valtLayers W H 0)
            (productAmplitude (fun q b => gatesAt W H p 0 q (bitIdx b) 0)))))) =
      applyCZLayer (gAltEdgeFinset W H) (productAmplitude (diagAmp W H p)) := by
    funext x
    rw [diagonal_layers (gatesAt W H p) hu1 hu2 (valtLayers W H) (disjoint_layerH0_layerV W H)
      (disjoint_layerH0_layerH1 W H) (disjoint_layerV_layerH1 W H) _ x, union_valtLayers]
    simp [applyCZLayer, productAmplitude_apply, diagAmp]
  simp only [applyCZLayerR_eq]
  rw [hstate, applyCZLayer_eq_czState, cutRank_czState_productAmplitude_eq_graphState _ _ hf,
    cutRank_gAltGraph_eq_two_pow_f2Rank]

/-- **So on the diagonal subfamily the stratum is either everything or nothing**: all continuous angles are
invisible. -/
theorem theta_diagonal (S : Finset (Fin (W * H))) (r : ℕ) :
    (diagonalSubfamily W H ⊆ theta W H S r ∧ 2 ^ f2Rank (gAltEdgeFinset W H) S ≤ r) ∨
      (diagonalSubfamily W H ∩ theta W H S r = ∅ ∧ r < 2 ^ f2Rank (gAltEdgeFinset W H) S) := by
  unfold theta
  exact stratum_on_subfamily_of_constant_rank _ r _ _
    (fun p hp => rank_eq_two_pow_f2Rank_of_mem_diagonalSubfamily W H hp S)

end Diagonal

/-! ### Summary -/

/-- **Proposition P34-3 for the `V_alt` circuit.**  (1) `Θ_r(S)` is the set of parameters at which the cut
matrix has rank at most `r`, and it is closed.  (2) If `r < 2 ^ ρ(S)` then `Θ_r(S)` is proper with empty
interior and misses `p₀`; for `W, H ≥ 2` this covers `r = 1` on every non-trivial cut.  (3) On the diagonal
subfamily the rank is `2 ^ ρ(S)`, so `Θ_r(S)` contains that subfamily or misses it. -/
theorem determinantal_strata_valt_summary (hW : 2 ≤ W) (hH : 2 ≤ H) (S : Finset (Fin (W * H)))
    (hS : S ∈ nontrivialCuts (n := W * H)) :
    (∀ p : Fin (16 * (W * H)) → ℝ, ∀ r : ℕ, p ∈ theta W H S r ↔
      cutRank (brickworkR (circuitAt p su2Poly (valtLayers W H)) (valtLayers W H)
        (initStateR (W * H) ℂ)) S ≤ r) ∧
    (∀ r : ℕ, IsClosed (theta W H S r)) ∧
    (∀ r : ℕ, r < 2 ^ f2Rank (gAltEdgeFinset W H) S →
      theta W H S r ≠ Set.univ ∧ interior (theta W H S r) = ∅ ∧ p₀ ∉ theta W H S r) ∧
    (theta W H S 1 ≠ Set.univ ∧ interior (theta W H S 1) = ∅ ∧ p₀ ∉ theta W H S 1) ∧
    (∀ p ∈ diagonalSubfamily W H,
      (polyMat (CircuitOverRing.cutFamily su2Poly (valtLayers W H) S) p).rank = 2 ^ f2Rank (gAltEdgeFinset W H) S) :=
  ⟨fun p r => mem_theta_iff W H S r p, fun r => isClosed_theta W H S r,
   fun r hr => ⟨theta_ne_univ_of_lt W H S r hr, interior_theta_eq_empty_of_lt W H S r hr,
     p₀_not_mem_theta_of_lt W H S r hr⟩,
   theta_one_proper W H hW hH S hS,
   fun _ hp => rank_eq_two_pow_f2Rank_of_mem_diagonalSubfamily W H hp S⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.DeterminantalStratumValt
