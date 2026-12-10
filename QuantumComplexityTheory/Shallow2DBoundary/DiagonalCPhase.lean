/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CPhaseLayer
import QuantumComplexityTheory.Shallow2DBoundary.FieldPhaseInvariance
import QuantumComplexityTheory.Shallow2DBoundary.GraphStateCutMatrix

set_option autoImplicit false

/-!

# shallow-2d formalization: the diagonal / Ising subfamily with arbitrary `CPhase`

Source: the research draft,
proposition P9.107 (inventory line `P9.107`, source doc P30-3):

> **Proposition P9.107 (diagonal / Ising subfamily; arbitrary `CPhase`).** Input a
> fully supported product state, then arbitrary depth of diagonal layers
> (`CZ`/`CPhase` layers plus arbitrary diagonal one-qubit gates). For `CZ` the cut
> rank is `2 ^ rk_{F₂} M_cross`, so `rank1` holds iff there is no crossing edge
> iff `S` is a union of effective-graph components, and the criterion is
> independent of every continuous parameter. For arbitrary `CPhase`, `rank1` holds
> iff **every crossing edge carries a cumulative phase `≡ 0 (mod 2π)`**.

`FieldPhaseInvariance.lean` proves the `CZ` case: for a product input whose
amplitudes are all nonzero, a `CZ` layer and a unit-determinant single-qubit layer,
the cut rank is `2 ^ f2Rank E S`, so it is one exactly when `S` is a union of
connected components of `E`.

This file proves the **arbitrary `CPhase`** half of P9.107 at the level of a single
accumulated phase diagonal, and then for literal layer lists:

* §1 the phase bookkeeping: the bit weight `bitWeight`, the one-edge phase
  `cphaseEdgeKernel θ x y = exp (i θ x y)` (bits read as `0/1`), and the phase
  diagonal `phaseDiagonal E w` of a finite edge set `E` with per-edge angles `w`;
* §2 the **phase decomposition** `cutMatrix_phaseDiagonal_productAmplitude_eq`: for
  a fully supported product input, the cut matrix of the accumulated phase
  diagonal is a nonzero row diagonal times the crossing phase matrix
  `phaseMatrix E S w` times a nonzero column diagonal, where the entries of
  `phaseMatrix` are products of `exp (i θ_e x_u y_v)` over the crossing edges;
* §3 the **rank identity** `cutRank_phaseDiagonal_productAmplitude_eq`: the two
  diagonals are invertible, so the cut rank is the rank of `phaseMatrix`;
* §4 the **rank-one criterion** `phaseMatrix_rank_eq_one_iff`: the crossing phase
  matrix has rank one exactly when every crossing edge carries a trivial angle
  `θ ≡ 0 (mod 2π)`.  The necessity direction exhibits the `2 × 2` minor
  `!![1, 1; 1, e^{iθ}]` of the marked crossing edge: a rank-one matrix has
  proportional rows, hence `e^{iθ} = 1`;
* §5 the layer statements: `cutRank_applyCPhaseLayerE_eq_one_iff` (per-edge
  angles, the literal form of P4.1/P9.107) and
  `cutRank_applyCPhaseLayer_eq_one_iff` (one uniform angle per layer), together
  with the general rank identity for a `CPhase` layer;
* §6 the **multi-layer accumulation**: `totalPhase Ls e` sums the angles that the
  edge `e` receives over the layer list `Ls`, and
  `cutRank_applyCPhaseCircuit_eq_one_iff` states that the cut rank of the whole
  circuit is one exactly when every crossing edge has a trivial cumulative phase.
  The proof composes layers as phase diagonals
  (`applyCPhaseLayerE_add`, `applyCPhaseLayerE_eq_of_subset`) and then applies §4.

**Boundary.**  The input is the product amplitude `productAmplitude f` with all
amplitudes nonzero (`hf`); this is the "fully supported product state" of P9.107.
`Z` diagonal one-qubit layers (arbitrary `RZ`) are **not** included: a general
diagonal one-qubit layer leaves the amplitude support unchanged but changes the
row and column diagonals beyond scalar rescaling, so the criterion would have to
track its phases separately; this is not done here.  The layer statement is stated
for layers whose edges are stored with a single orientation, `e.1 ∈ S` and
`e.2 ∉ S` (`hcross`), the same convention as `CPhaseLayer.lean` (P4.1) and
`GeneralStripping.lean`; a `CPhase` is symmetric in its two endpoints, but if a
layer list stores both orientations of the same unordered edge the two gates
compose and the criterion changes (their angles add), which is why the hypothesis
is kept.  No existing module is modified, and `QuantumComplexityTheory.lean` and
`verification/` are untouched.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped Matrix BigOperators

variable {n : ℕ}

/-! ## 1. Phase bookkeeping: bit weights, one-edge phases, phase diagonals -/

/-- The `0/1` weight of a bit, so that the conjunction `x ∧ y` becomes the product
`x · y` in the phase `e^{i θ x y}`. -/
def bitWeight (b : Bool) : ℝ := if b then 1 else 0

/-- **The `CPhase` phase of one edge** whose endpoints carry the bits `x` and `y`:
`exp (i θ x y)`, with the bits read as `0/1`.  This is `1` unless both bits are
one, in which case it is `e^{iθ}` (`cphaseEdgeKernel_eq_ite`). -/
def cphaseEdgeKernel (θ : ℝ) (x y : Bool) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I * ((bitWeight x * bitWeight y : ℝ) : ℂ))

/-- The one-edge phase is the usual `CPhase` phase on `|11⟩` and one elsewhere. -/
lemma cphaseEdgeKernel_eq_ite (θ : ℝ) (x y : Bool) :
    cphaseEdgeKernel θ x y =
      if x = true ∧ y = true then Complex.exp ((θ : ℂ) * Complex.I) else 1 := by
  cases x <;> cases y <;> simp [cphaseEdgeKernel, bitWeight]

/-- At angle zero the one-edge phase is one. -/
@[simp] lemma cphaseEdgeKernel_zero (x y : Bool) : cphaseEdgeKernel 0 x y = 1 := by
  simp [cphaseEdgeKernel]

/-- The one-edge phase never vanishes. -/
lemma cphaseEdgeKernel_ne_zero (θ : ℝ) (x y : Bool) : cphaseEdgeKernel θ x y ≠ 0 :=
  Complex.exp_ne_zero _

/-- **Angles add**: two `CPhase` gates on the same edge multiply their phases. -/
lemma cphaseEdgeKernel_add (θ₁ θ₂ : ℝ) (x y : Bool) :
    cphaseEdgeKernel (θ₁ + θ₂) x y = cphaseEdgeKernel θ₁ x y * cphaseEdgeKernel θ₂ x y := by
  rw [cphaseEdgeKernel, cphaseEdgeKernel, cphaseEdgeKernel, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A trivial angle `θ ≡ 0 (mod 2π)` gives phase one at every pair of bits. -/
lemma cphaseEdgeKernel_eq_one_of_isTrivial {θ : ℝ} (h : IsTrivialCPhaseAngle θ)
    (x y : Bool) : cphaseEdgeKernel θ x y = 1 := by
  rw [cphaseEdgeKernel_eq_ite]
  by_cases hxy : x = true ∧ y = true
  · rw [ite_eq_left hxy, exp_mul_I_eq_one_of_isTrivialCPhaseAngle h]
  · rw [ite_eq_right hxy]

/-- The `CPhase` phase of a closed phase diagonal on the edge set `E` with
per-edge angles `w`: the product of the one-edge phases over `E`. -/
def phaseDiagonal (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) :
    DiagonalLayer n :=
  fun x => ∏ e ∈ E, cphaseEdgeKernel (w e) (x e.1) (x e.2)

/-- A `CPhase` layer with per-edge angles is the phase diagonal of its edge set. -/
lemma cphaseLayerPhaseE_eq_phaseDiagonal (M : Finset (Fin n × Fin n))
    (θ : Fin n × Fin n → ℝ) :
    cphaseLayerPhaseE M θ = phaseDiagonal M θ := by
  funext x
  unfold cphaseLayerPhaseE phaseDiagonal
  refine Finset.prod_congr rfl (fun e _ => ?_)
  exact (cphaseEdgeKernel_eq_ite _ _ _).symm

/-! ## 2. The phase decomposition of the cut matrix

The phase diagonal splits over the three edge classes of the cut
(`insideEdgeSet`, `outsideEdgeSet`, `crossingEdgeSet`): the inside part depends only
on the `S`-side assignment, the outside part only on the `Sᶜ`-side assignment, and
the crossing part is the phase matrix of P9.107. -/

/-- The phase carried by the edges of `E` inside `S`, as a function of the `S`-side
assignment only. -/
def insidePhase (E : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (w : Fin n × Fin n → ℝ) (a : ↥S → Bool) : ℂ :=
  ∏ e : ↥(insideEdgeSet E S),
    cphaseEdgeKernel (w e.1) (a ⟨e.1.1, (mem_insideEdgeSet.mp e.2).2.1⟩)
      (a ⟨e.1.2, (mem_insideEdgeSet.mp e.2).2.2⟩)

/-- The phase carried by the edges of `E` outside `S`, as a function of the
`Sᶜ`-side assignment only. -/
def outsidePhase (E : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (w : Fin n × Fin n → ℝ) (b : ComplIndex S → Bool) : ℂ :=
  ∏ e : ↥(outsideEdgeSet E S),
    cphaseEdgeKernel (w e.1)
      (b ⟨e.1.1, mem_complFilter.mpr (mem_outsideEdgeSet.mp e.2).2.1⟩)
      (b ⟨e.1.2, mem_complFilter.mpr (mem_outsideEdgeSet.mp e.2).2.2⟩)

/-- **The crossing phase matrix of P9.107**: the product of the one-edge phases
`e^{i θ_e x_u y_v}` over the crossing edges of `E`, read at the glued bit string. -/
def phaseMatrix (E : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (w : Fin n × Fin n → ℝ) :
    Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ :=
  fun a b => ∏ e ∈ crossingEdgeSet E S,
    cphaseEdgeKernel (w e) (glueBits S a b e.1) (glueBits S a b e.2)

/-- **The product over an edge set splits over the three edge classes of the cut.** -/
lemma prod_edges_split (E : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (w : Fin n × Fin n → ℝ) (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    (∏ e ∈ E, cphaseEdgeKernel (w e) (glueBits S a b e.1) (glueBits S a b e.2)) =
      (∏ e ∈ insideEdgeSet E S,
        cphaseEdgeKernel (w e) (glueBits S a b e.1) (glueBits S a b e.2)) *
      (∏ e ∈ outsideEdgeSet E S,
        cphaseEdgeKernel (w e) (glueBits S a b e.1) (glueBits S a b e.2)) *
      (∏ e ∈ crossingEdgeSet E S,
        cphaseEdgeKernel (w e) (glueBits S a b e.1) (glueBits S a b e.2)) := by
  conv_lhs => rw [← union_edges E S]
  rw [Finset.prod_union (disjoint_inside_union_crossing E S),
    Finset.prod_union (disjoint_inside_outside E S)]

/-- **The phase diagonal splits over the cut.** -/
lemma phaseDiagonal_glue (E : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (w : Fin n × Fin n → ℝ) (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    phaseDiagonal E w (glueBits S a b) =
      insidePhase E S w a * outsidePhase E S w b * phaseMatrix E S w a b := by
  unfold phaseDiagonal insidePhase outsidePhase phaseMatrix
  rw [prod_edges_split]
  congr 1
  · congr 1
    · rw [← Finset.prod_coe_sort (s := insideEdgeSet E S)]
      refine Finset.prod_congr rfl (fun e _ => ?_)
      rw [glueBits_of_mem (mem_insideEdgeSet.mp e.2).2.1,
        glueBits_of_mem (mem_insideEdgeSet.mp e.2).2.2]
    · rw [← Finset.prod_coe_sort (s := outsideEdgeSet E S)]
      refine Finset.prod_congr rfl (fun e _ => ?_)
      rw [glueBits_of_not_mem (mem_outsideEdgeSet.mp e.2).2.1,
        glueBits_of_not_mem (mem_outsideEdgeSet.mp e.2).2.2]

/-- The inside phase is nonzero. -/
lemma insidePhase_ne_zero (E : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (w : Fin n × Fin n → ℝ) (a : ↥S → Bool) : insidePhase E S w a ≠ 0 := by
  unfold insidePhase
  rw [Finset.prod_ne_zero_iff]
  intro e _
  exact cphaseEdgeKernel_ne_zero _ _ _

/-- The outside phase is nonzero. -/
lemma outsidePhase_ne_zero (E : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (w : Fin n × Fin n → ℝ) (b : ComplIndex S → Bool) : outsidePhase E S w b ≠ 0 := by
  unfold outsidePhase
  rw [Finset.prod_ne_zero_iff]
  intro e _
  exact cphaseEdgeKernel_ne_zero _ _ _

/-- **P9.107, phase decomposition of the cut matrix.**  For a fully supported
product input and one accumulated `CPhase` phase diagonal, the cut matrix factors
as a nonzero row diagonal, the crossing phase matrix and a nonzero column
diagonal. -/
theorem cutMatrix_phaseDiagonal_productAmplitude_eq (E : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) (w : Fin n × Fin n → ℝ) (f : Fin n → Bool → ℂ) :
    cutMatrix (applyDiagonalLayer (phaseDiagonal E w) (productAmplitude f)) S =
      Matrix.diagonal (fun a => rowAmplitude S f a * insidePhase E S w a) *
        phaseMatrix E S w *
        Matrix.diagonal (fun b => colAmplitude S f b * outsidePhase E S w b) := by
  ext a b
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [cutMatrix_apply_eq]
  unfold applyDiagonalLayer
  simp only [productAmplitude_apply]
  rw [phaseDiagonal_glue, productAmplitude_glue]
  ring

/-! ## 3. The cut rank is the rank of the crossing phase matrix -/

/-- **P9.107, rank identity.**  The two side diagonals are invertible, so the cut
rank of the accumulated phase diagonal is the rank of the crossing phase matrix,
independent of the input amplitudes and of the side phases. -/
theorem cutRank_phaseDiagonal_productAmplitude_eq (E : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) (w : Fin n × Fin n → ℝ) (f : Fin n → Bool → ℂ)
    (hf : ∀ i b, f i b ≠ 0) :
    cutRank (applyDiagonalLayer (phaseDiagonal E w) (productAmplitude f)) S =
      (phaseMatrix E S w).rank := by
  unfold cutRank
  rw [cutMatrix_phaseDiagonal_productAmplitude_eq]
  have hEq : (Matrix.diagonal (fun a => rowAmplitude S f a * insidePhase E S w a) *
        phaseMatrix E S w *
        Matrix.diagonal (fun b => colAmplitude S f b * outsidePhase E S w b)) =
      ((fun a b => (rowAmplitude S f a * insidePhase E S w a) * phaseMatrix E S w a b *
        (colAmplitude S f b * outsidePhase E S w b)) :
        Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ) := by
    ext a b
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hEq]
  exact rank_diag_scale (phaseMatrix E S w) _
    (fun b => colAmplitude S f b * outsidePhase E S w b)
    (fun a => mul_ne_zero (rowAmplitude_ne_zero S f hf a) (insidePhase_ne_zero E S w a))
    (fun b => mul_ne_zero (colAmplitude_ne_zero S f hf b) (outsidePhase_ne_zero E S w b))

/-! ## 4. The rank-one criterion for the crossing phase matrix

For a layer whose edges are all stored with the orientation `S → Sᶜ`, the entry of
the phase matrix at a pair of assignments reads the `S`-side bit at `e.1` and the
`Sᶜ`-side bit at `e.2`.  The marked rows and columns of a crossing edge then give
the `2 × 2` minor `!![1, 1; 1, e^{iθ}]`, whose determinant `e^{iθ} - 1` vanishes
only for a trivial angle. -/

/-- The `S`-side bit of an assignment at the `S`-endpoint of a crossing edge. -/
def rowBit (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (a : ↥S → Bool)
    (e : ↥(crossingEdgeSet M S)) : Bool :=
  a ⟨e.1.1, (hcross e.1 (mem_crossingEdgeSet.mp e.2).1).1⟩

/-- The `Sᶜ`-side bit of an assignment at the `Sᶜ`-endpoint of a crossing edge. -/
def colBit (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (b : ComplIndex S → Bool)
    (e : ↥(crossingEdgeSet M S)) : Bool :=
  b ⟨e.1.2, mem_complFilter.mpr (hcross e.1 (mem_crossingEdgeSet.mp e.2).1).2⟩

/-- **The oriented form of the phase matrix**: on a layer whose edges all cross from
`S` to `Sᶜ`, every factor reads one `S`-side bit and one `Sᶜ`-side bit. -/
lemma phaseMatrix_apply_oriented (M : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (w : Fin n × Fin n → ℝ) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    phaseMatrix M S w a b =
      ∏ e : ↥(crossingEdgeSet M S),
        cphaseEdgeKernel (w e.1) (rowBit S M hcross a e) (colBit S M hcross b e) := by
  unfold phaseMatrix
  rw [← Finset.prod_coe_sort (s := crossingEdgeSet M S)]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  rw [glueBits_of_mem (hcross e.1 (mem_crossingEdgeSet.mp e.2).1).1,
    glueBits_of_not_mem (hcross e.1 (mem_crossingEdgeSet.mp e.2).1).2]
  rfl

/-- **The rank-one criterion of P9.107.**  For a layer whose edges all cross from `S`
to `Sᶜ`, the crossing phase matrix has rank one exactly when every crossing edge
carries a trivial `CPhase` angle `θ_e ≡ 0 (mod 2π)`. -/
theorem phaseMatrix_rank_eq_one_iff (M : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (w : Fin n × Fin n → ℝ) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) :
    (phaseMatrix M S w).rank = 1 ↔ ∀ e ∈ M, IsTrivialCPhaseAngle (w e) := by
  constructor
  · -- necessity: a nontrivial crossing edge gives a nonsingular `2 × 2` minor
    intro hrank e0 he0
    by_contra hne
    obtain ⟨h1, h2⟩ : e0.1 ∈ S ∧ e0.2 ∉ S := hcross e0 he0
    obtain ⟨u, v, huv⟩ := exists_vecMulVec_of_rank_eq_one (phaseMatrix M S w) hrank
    -- the marked assignments on the two sides
    let p : ↥S := ⟨e0.1, h1⟩
    let q : ComplIndex S := ⟨e0.2, mem_complFilter.mpr h2⟩
    let r0 : ↥S → Bool := fun _ => false
    let r1 : ↥S → Bool := fun z => decide (z = p)
    let c0 : ComplIndex S → Bool := fun _ => false
    let c1 : ComplIndex S → Bool := fun z => decide (z = q)
    -- the marks see the two endpoints of `e0` and nothing else
    have hrow : ∀ e : ↥(crossingEdgeSet M S),
        rowBit S M hcross r1 e = decide (e.1.1 = e0.1) := by
      intro e
      unfold rowBit
      simp only [r1, p]
      by_cases h : e.1.1 = e0.1 <;> simp [h]
    have hcol : ∀ e : ↥(crossingEdgeSet M S),
        colBit S M hcross c1 e = decide (e.1.2 = e0.2) := by
      intro e
      unfold colBit
      simp only [c1, q]
      by_cases h : e.1.2 = e0.2 <;> simp [h]
    -- the three trivial entries
    have h00 : phaseMatrix M S w r0 c0 = 1 := by
      rw [phaseMatrix_apply_oriented M S w hcross]
      refine Finset.prod_eq_one (fun e _ => ?_)
      rw [cphaseEdgeKernel_eq_ite, ite_eq_right]
      simp [rowBit, r0]
    have h01 : phaseMatrix M S w r0 c1 = 1 := by
      rw [phaseMatrix_apply_oriented M S w hcross]
      refine Finset.prod_eq_one (fun e _ => ?_)
      rw [cphaseEdgeKernel_eq_ite, ite_eq_right]
      simp [rowBit, r0]
    have h10 : phaseMatrix M S w r1 c0 = 1 := by
      rw [phaseMatrix_apply_oriented M S w hcross]
      refine Finset.prod_eq_one (fun e _ => ?_)
      rw [cphaseEdgeKernel_eq_ite, ite_eq_right]
      simp [colBit, c0]
    -- the nontrivial entry at `e0`
    have h11 : phaseMatrix M S w r1 c1 = Complex.exp ((w e0 : ℂ) * Complex.I) := by
      unfold phaseMatrix
      rw [Finset.prod_eq_single_of_mem e0 (mem_crossingEdgeSet.mpr ⟨he0, Or.inl ⟨h1, h2⟩⟩)]
      · rw [glueBits_of_mem h1, glueBits_of_not_mem h2, cphaseEdgeKernel_eq_ite, ite_eq_left]
        exact ⟨by simp [r1, p], by simp [c1, q]⟩
      · intro b hb hbne
        rw [cphaseEdgeKernel_eq_ite, ite_eq_right]
        rintro ⟨hb1, hb2⟩
        have hbm : b ∈ M := (mem_crossingEdgeSet.mp hb).1
        have hb1' : b.1 ∈ S := (hcross b hbm).1
        have hb2' : b.2 ∉ S := (hcross b hbm).2
        have hbt1 : r1 ⟨b.1, hb1'⟩ = true := by
          rwa [glueBits_of_mem hb1'] at hb1
        have hbt2 : c1 ⟨b.2, mem_complFilter.mpr hb2'⟩ = true := by
          rwa [glueBits_of_not_mem hb2'] at hb2
        have heq1 : b.1 = e0.1 := by
          have h := hbt1
          simp only [r1, p] at h
          exact congrArg Subtype.val (of_decide_eq_true h)
        have heq2 : b.2 = e0.2 := by
          have h := hbt2
          simp only [c1, q] at h
          exact congrArg Subtype.val (of_decide_eq_true h)
        exact hbne (Prod.ext heq1 heq2)
    -- rank one forces proportional rows, hence `e^{iθ} = 1`
    have hprop : phaseMatrix M S w r0 c0 * phaseMatrix M S w r1 c1 =
        phaseMatrix M S w r0 c1 * phaseMatrix M S w r1 c0 := by
      rw [huv]
      simp only [Matrix.vecMulVec_apply]
      ring
    rw [h00, h01, h10, h11] at hprop
    have hexp : Complex.exp ((w e0 : ℂ) * Complex.I) = 1 := by
      simpa using hprop
    exact hne (isTrivialCPhaseAngle_of_exp_mul_I_eq_one hexp)
  · -- sufficiency: all crossing edges trivial, so the phase matrix is all ones
    intro htriv
    have hone : phaseMatrix M S w = fun _ _ => (1 : ℂ) := by
      ext a b
      unfold phaseMatrix
      exact Finset.prod_eq_one (fun e he =>
        cphaseEdgeKernel_eq_one_of_isTrivial (htriv e (mem_crossingEdgeSet.mp he).1) _ _)
    rw [hone]
    have hconst : (fun (_ : ↥S → Bool) (_ : ComplIndex S → Bool) => (1 : ℂ)) =
        Matrix.vecMulVec (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) := by
      ext a b
      rw [Matrix.vecMulVec_apply, mul_one]
    rw [hconst]
    refine rank_vecMulVec_eq_one _ _ ?_ ?_
    · intro h
      have := congrFun h (fun _ => false)
      simp at this
    · intro h
      have := congrFun h (fun _ => false)
      simp at this

/-! ## 5. The `CPhase` layer statements -/

/-- **P9.107 for a `CPhase` layer with per-edge angles, rank identity.**  The cut
rank of the layer applied to a fully supported product state is the rank of the
crossing phase matrix. -/
theorem cutRank_applyCPhaseLayerE_eq_rank (M : Finset (Fin n × Fin n))
    (θ : Fin n × Fin n → ℝ) (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0)
    (S : Finset (Fin n)) :
    cutRank (applyCPhaseLayerE M θ (productAmplitude f)) S =
      (phaseMatrix M S θ).rank := by
  have h := cutRank_phaseDiagonal_productAmplitude_eq M S θ f hf
  unfold applyCPhaseLayerE at *
  rw [cphaseLayerPhaseE_eq_phaseDiagonal] at *
  exact h

/-- **P9.107, rank-one criterion for a `CPhase` layer with per-edge angles.**  The
cut rank is one exactly when every edge of the layer carries a trivial angle
`θ_e ≡ 0 (mod 2π)`. -/
theorem cutRank_applyCPhaseLayerE_eq_one_iff (M : Finset (Fin n × Fin n))
    (θ : Fin n × Fin n → ℝ) (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0)
    (S : Finset (Fin n)) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) :
    cutRank (applyCPhaseLayerE M θ (productAmplitude f)) S = 1 ↔
      ∀ e ∈ M, IsTrivialCPhaseAngle (θ e) := by
  rw [cutRank_applyCPhaseLayerE_eq_rank M θ f hf S,
    phaseMatrix_rank_eq_one_iff M S θ hcross]

/-- **P9.107, rank-one criterion for a `CPhase` layer of uniform angle.** -/
theorem cutRank_applyCPhaseLayer_eq_one_iff (M : Finset (Fin n × Fin n)) (θ : ℝ)
    (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0) (S : Finset (Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) :
    cutRank (applyCPhaseLayer M θ (productAmplitude f)) S = 1 ↔
      ∀ e ∈ M, IsTrivialCPhaseAngle θ := by
  rw [applyCPhaseLayer_eq_applyCPhaseLayerE]
  exact cutRank_applyCPhaseLayerE_eq_one_iff M (fun _ => θ) f hf S hcross

/-- For a layer whose edge set is nonempty, the uniform-angle criterion reduces to a
single triviality condition on the layer angle: "only the zero phases matter". -/
theorem cutRank_applyCPhaseLayer_eq_one_iff_of_nonempty (M : Finset (Fin n × Fin n))
    (hM : M.Nonempty) (θ : ℝ) (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0)
    (S : Finset (Fin n)) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) :
    cutRank (applyCPhaseLayer M θ (productAmplitude f)) S = 1 ↔
      IsTrivialCPhaseAngle θ := by
  rw [cutRank_applyCPhaseLayer_eq_one_iff M θ f hf S hcross]
  refine ⟨fun h => ?_, fun h _ _ => h⟩
  obtain ⟨e0, he0⟩ := hM
  exact h e0 he0

/-- **`π` is not a trivial `CPhase` angle**, so the `CZ` gate (`θ = π`) is never an
identity layer. -/
lemma not_isTrivialCPhaseAngle_pi : ¬ IsTrivialCPhaseAngle Real.pi := by
  rintro ⟨k, hk⟩
  have hzero : Real.pi * (1 - 2 * (k : ℝ)) = 0 := by
    linear_combination hk
  have hone : (1 : ℝ) - 2 * (k : ℝ) = 0 := by
    rcases mul_eq_zero.mp hzero with h | h
    · exact absurd h Real.pi_ne_zero
    · exact h
  have htwo : (2 : ℤ) * k = 1 := by
    have : (2 : ℝ) * (k : ℝ) = 1 := by linarith
    exact_mod_cast this
  omega

/-- The `CZ` layer is the `CPhase` layer of angle `π`. -/
lemma applyCZLayer_eq_applyCPhaseLayer_pi (M : Finset (Fin n × Fin n)) (ψ : State n) :
    applyCZLayer M ψ = applyCPhaseLayer M Real.pi ψ := by
  funext x
  unfold applyCZLayer czPhase applyCPhaseLayer applyDiagonalLayer cphaseLayerPhase
  congr 1
  refine Finset.prod_congr rfl (fun e _ => ?_)
  by_cases h : x e.1 = true ∧ x e.2 = true
  · rw [ite_eq_left h, ite_eq_left h, Complex.exp_pi_mul_I]
  · rw [ite_eq_right h, ite_eq_right h]

/-- **The `CZ` half of P9.107, oriented form.**  For a `CZ` layer whose edges all
cross from `S` to `Sᶜ` and a fully supported product input, the cut rank is one
exactly when the layer has no edge, i.e. there is no crossing edge.  The full `CZ`
statement — the rank formula `2 ^ rk_{F₂} M_cross` and the components-union
criterion without the orientation restriction — is
`FieldPhaseInvariance.cutRank_fieldPhase_eq_one_iff`. -/
theorem cutRank_applyCZLayer_eq_one_iff (M : Finset (Fin n × Fin n))
    (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0) (S : Finset (Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) :
    cutRank (applyCZLayer M (productAmplitude f)) S = 1 ↔ M = ∅ := by
  rw [applyCZLayer_eq_applyCPhaseLayer_pi,
    cutRank_applyCPhaseLayer_eq_one_iff M Real.pi f hf S hcross]
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    exact not_isTrivialCPhaseAngle_pi (h e he)
  · intro h e he
    rw [h] at he
    exact absurd he (Finset.notMem_empty e)

/-! ## 6. Multi-layer accumulation

A circuit of `CPhase` layers composes into one phase diagonal, whose per-edge angle
is the sum of the layer angles that hit the edge (`totalPhase`).  The two
structural lemmas are that phases on a common edge set add
(`applyCPhaseLayerE_add`) and that a layer can be padded to a larger edge set with
zero angles (`applyCPhaseLayerE_eq_of_subset`). -/

/-- A `CPhase` layer with per-edge angles on a smaller edge set is the layer on a
larger edge set with the angles padded by zero. -/
lemma applyCPhaseLayerE_eq_of_subset (M E : Finset (Fin n × Fin n)) (hME : M ⊆ E)
    (θ : Fin n × Fin n → ℝ) (ψ : State n) :
    applyCPhaseLayerE M θ ψ =
      applyCPhaseLayerE E (fun e => if e ∈ M then θ e else 0) ψ := by
  funext x
  unfold applyCPhaseLayerE applyDiagonalLayer cphaseLayerPhaseE
  show (∏ e ∈ M, if x e.1 = true ∧ x e.2 = true then
      Complex.exp ((θ e : ℂ) * Complex.I) else 1) * ψ x =
    (∏ e ∈ E, if x e.1 = true ∧ x e.2 = true then
      Complex.exp (((if e ∈ M then θ e else 0 : ℝ) : ℂ) * Complex.I) else 1) *
      ψ x
  rw [← Finset.prod_subset hME]
  · congr 1
    refine Finset.prod_congr rfl (fun e he => ?_)
    by_cases hxy : x e.1 = true ∧ x e.2 = true
    · rw [ite_eq_left hxy, ite_eq_left hxy, ite_eq_left he]
    · rw [ite_eq_right hxy, ite_eq_right hxy]
  · intro e _ heM
    have hzero : (if e ∈ M then θ e else 0) = 0 := ite_eq_right heM
    rw [hzero]
    by_cases hxy : x e.1 = true ∧ x e.2 = true <;> simp [hxy]

/-- **Phases on a common edge set add**: composing two `CPhase` layers with
per-edge angles `θ₁` and `θ₂` on the same edge set is the layer with angle
`θ₁ + θ₂`. -/
lemma applyCPhaseLayerE_add (E : Finset (Fin n × Fin n)) (θ₁ θ₂ : Fin n × Fin n → ℝ)
    (ψ : State n) :
    applyCPhaseLayerE E θ₂ (applyCPhaseLayerE E θ₁ ψ) =
      applyCPhaseLayerE E (θ₁ + θ₂) ψ := by
  funext x
  unfold applyCPhaseLayerE applyDiagonalLayer cphaseLayerPhaseE
  show (∏ e ∈ E, if x e.1 = true ∧ x e.2 = true then
      Complex.exp ((θ₂ e : ℂ) * Complex.I) else 1) *
      ((∏ e ∈ E, if x e.1 = true ∧ x e.2 = true then
        Complex.exp ((θ₁ e : ℂ) * Complex.I) else 1) * ψ x) =
    (∏ e ∈ E, if x e.1 = true ∧ x e.2 = true then
      Complex.exp ((((θ₁ + θ₂) e : ℝ) : ℂ) * Complex.I) else 1) * ψ x
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun e _ => ?_)
  by_cases hxy : x e.1 = true ∧ x e.2 = true
  · rw [ite_eq_left hxy, ite_eq_left hxy, ite_eq_left hxy, ← Complex.exp_add]
    congr 1
    simp only [Pi.add_apply]
    push_cast
    ring
  · rw [ite_eq_right hxy, ite_eq_right hxy, ite_eq_right hxy, mul_one]

/-- The circuit of a list of `CPhase` layers, applied in list order. -/
def applyCPhaseCircuit : List (Finset (Fin n × Fin n) × ℝ) → State n → State n
  | [], ψ => ψ
  | p :: rest, ψ => applyCPhaseCircuit rest (applyCPhaseLayer p.1 p.2 ψ)

/-- **The cumulative rotation angle of an edge** over a list of layers: the sum of
the angles of the layers that contain the edge. -/
def totalPhase (Ls : List (Finset (Fin n × Fin n) × ℝ)) (e : Fin n × Fin n) : ℝ :=
  (Ls.map (fun p => if e ∈ p.1 then p.2 else 0)).sum

@[simp] lemma totalPhase_nil (e : Fin n × Fin n) :
    totalPhase ([] : List (Finset (Fin n × Fin n) × ℝ)) e = 0 := rfl

@[simp] lemma totalPhase_cons (p : Finset (Fin n × Fin n) × ℝ)
    (rest : List (Finset (Fin n × Fin n) × ℝ)) (e : Fin n × Fin n) :
    totalPhase (p :: rest) e = (if e ∈ p.1 then p.2 else 0) + totalPhase rest e := rfl

/-- **The accumulated phase diagonal of a `CPhase` circuit** is one single phase
diagonal on the union of the layer edge sets, with angle `totalPhase` per edge. -/
theorem applyCPhaseCircuit_eq (E : Finset (Fin n × Fin n))
    (Ls : List (Finset (Fin n × Fin n) × ℝ)) (hsub : ∀ p ∈ Ls, p.1 ⊆ E) (ψ : State n) :
    applyCPhaseCircuit Ls ψ = applyCPhaseLayerE E (totalPhase Ls) ψ := by
  induction Ls generalizing ψ with
  | nil =>
      rw [show totalPhase ([] : List (Finset (Fin n × Fin n) × ℝ)) = fun _ => 0 from rfl]
      exact (applyCPhaseLayerE_of_trivial E (fun _ => 0)
        (fun e _ => isTrivialCPhaseAngle_zero) ψ).symm
  | cons p rest ih =>
      obtain ⟨M, θ⟩ := p
      have hM : M ⊆ E := hsub (M, θ) (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.1 ⊆ E := fun q hq => hsub q (List.mem_cons_of_mem _ hq)
      show applyCPhaseCircuit rest (applyCPhaseLayer M θ ψ) =
        applyCPhaseLayerE E (totalPhase ((M, θ) :: rest)) ψ
      rw [ih hrest]
      rw [show applyCPhaseLayer M θ ψ = applyCPhaseLayerE M (fun _ => θ) ψ from rfl]
      rw [applyCPhaseLayerE_eq_of_subset M E hM (fun _ => θ)]
      rw [applyCPhaseLayerE_add E (fun e => if e ∈ M then θ else 0) (totalPhase rest)]
      rfl

/-- **P9.107, cumulative rank-one criterion.**  The cut rank of a whole `CPhase`
circuit (a list of layers applied to a fully supported product state) is one
exactly when every crossing edge carries a cumulative angle
`∑_{L ∋ e} θ_L ≡ 0 (mod 2π)`. -/
theorem cutRank_applyCPhaseCircuit_eq_one_iff (E : Finset (Fin n × Fin n))
    (Ls : List (Finset (Fin n × Fin n) × ℝ)) (hsub : ∀ p ∈ Ls, p.1 ⊆ E)
    (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0) (S : Finset (Fin n))
    (hcross : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∉ S) :
    cutRank (applyCPhaseCircuit Ls (productAmplitude f)) S = 1 ↔
      ∀ e ∈ E, IsTrivialCPhaseAngle (totalPhase Ls e) := by
  rw [applyCPhaseCircuit_eq E Ls hsub]
  exact cutRank_applyCPhaseLayerE_eq_one_iff E (totalPhase Ls) f hf S hcross

/-- **P9.107 for two layers.**  The cumulative phase of an edge is the sum of the
angles of the two layers that contain it (zero when the edge is absent), and the
cut rank is one exactly when all crossing cumulative phases are trivial. -/
theorem cutRank_twoLayer_eq_one_iff (M₁ M₂ : Finset (Fin n × Fin n)) (θ₁ θ₂ : ℝ)
    (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0) (S : Finset (Fin n))
    (hcross : ∀ e ∈ M₁ ∪ M₂, e.1 ∈ S ∧ e.2 ∉ S) :
    cutRank (applyCPhaseLayer M₂ θ₂ (applyCPhaseLayer M₁ θ₁ (productAmplitude f))) S = 1 ↔
      ∀ e ∈ M₁ ∪ M₂,
        IsTrivialCPhaseAngle ((if e ∈ M₁ then θ₁ else 0) + (if e ∈ M₂ then θ₂ else 0)) := by
  have hsub : ∀ p ∈ [(M₁, θ₁), (M₂, θ₂)], p.1 ⊆ M₁ ∪ M₂ := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Finset.subset_union_left
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact Finset.subset_union_right
      · exact absurd hp (by simp)
  have h := cutRank_applyCPhaseCircuit_eq_one_iff (M₁ ∪ M₂) [(M₁, θ₁), (M₂, θ₂)]
    hsub f hf S hcross
  simpa [applyCPhaseCircuit, totalPhase] using h

/-! ## 7. Consistency checks -/

/-- A crossing edge with the trivial angle `2π` keeps the cut rank one (two-qubit
product input, one crossing edge). -/
example (f : Fin 2 → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0) :
    cutRank (applyCPhaseLayer ({((0 : Fin 2), 1)} : Finset (Fin 2 × Fin 2))
      (2 * Real.pi) (productAmplitude f)) ({0} : Finset (Fin 2)) = 1 := by
  have hcross : ∀ e ∈ ({((0 : Fin 2), 1)} : Finset (Fin 2 × Fin 2)),
      e.1 ∈ ({0} : Finset (Fin 2)) ∧ e.2 ∉ ({0} : Finset (Fin 2)) := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    exact ⟨by decide, by decide⟩
  rw [cutRank_applyCPhaseLayer_eq_one_iff _ _ f hf _ hcross]
  intro e he
  rw [Finset.mem_singleton] at he
  subst he
  exact ⟨1, by push_cast; ring⟩

/-- The identity layer (`θ = 0`) keeps the cut rank one, as the criterion predicts. -/
example (f : Fin 2 → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0) :
    cutRank (applyCPhaseLayer ({((0 : Fin 2), 1)} : Finset (Fin 2 × Fin 2)) 0
      (productAmplitude f)) ({0} : Finset (Fin 2)) = 1 := by
  have hcross : ∀ e ∈ ({((0 : Fin 2), 1)} : Finset (Fin 2 × Fin 2)),
      e.1 ∈ ({0} : Finset (Fin 2)) ∧ e.2 ∉ ({0} : Finset (Fin 2)) := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    exact ⟨by decide, by decide⟩
  rw [cutRank_applyCPhaseLayer_eq_one_iff _ _ f hf _ hcross]
  intro e he
  rw [Finset.mem_singleton] at he
  subst he
  exact isTrivialCPhaseAngle_zero

/-- Two layers whose angles add to `2π` on the crossing edge keep the cut rank one. -/
example (f : Fin 2 → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0) :
    cutRank (applyCPhaseLayer ({((0 : Fin 2), 1)} : Finset (Fin 2 × Fin 2)) Real.pi
      (applyCPhaseLayer ({((0 : Fin 2), 1)} : Finset (Fin 2 × Fin 2)) Real.pi
        (productAmplitude f))) ({0} : Finset (Fin 2)) = 1 := by
  have hcross : ∀ e ∈ (({((0 : Fin 2), 1)} : Finset (Fin 2 × Fin 2)) ∪
      {((0 : Fin 2), 1)}), e.1 ∈ ({0} : Finset (Fin 2)) ∧
        e.2 ∉ ({0} : Finset (Fin 2)) := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact ⟨by decide, by decide⟩
  rw [cutRank_twoLayer_eq_one_iff _ _ _ _ f hf _ hcross]
  intro e he
  have heM : e ∈ ({((0 : Fin 2), 1)} : Finset (Fin 2 × Fin 2)) := by
    simpa using he
  rw [ite_eq_left heM]
  exact ⟨1, by push_cast; ring⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
