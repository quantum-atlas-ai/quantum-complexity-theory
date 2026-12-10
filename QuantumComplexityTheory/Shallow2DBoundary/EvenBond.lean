import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.Rank
import QuantumComplexityTheory.Shallow2DBoundary.StripFactor
import QuantumComplexityTheory.Shallow2DBoundary.StripRank

/-!

# `V_even` strip bond `≤ 4` at a column cut (source P18-1 / inventory `P9.37`)

This file formalizes the **cut-rank half** of Proposition P9.37 of
the research draft (§9.24.2) for a
single `2 × W` row-pair strip of the `V_even` depth-three `H,V,H` layout.

Modeling choices (matching §9.24.2 and `EffectiveGraph.lean`):

* the strip vertices are `Fin 2 × Fin W` (two rows, `W` columns) with qubit index
  `stripQubit r w = finProdFinEquiv (r, w) : Fin (2 * W)` (column-major:
  `w + W * r`);
* `leftCols k` is the column cut: all qubits whose column is `< k`;
* the three CZ layers of the brickwork layout are the horizontal layer `M1`
  (edges with even left column), the vertical row-pair layer `M2`
  (`(w,0) — (w,1)`, the `V_even` layer) and the horizontal layer `M3` (edges
  with odd left column); `H` names the horizontal layer and `V` the vertical one,
  as in `ℱ_HVH(L)` ("H/V CZ matching 交替"). Arbitrary single-qubit layers may
  sit before, between and after them;
* the state is `stripLayers W L₁ L₂ L₃ L₄`, i.e. four single-qubit layers
  interleaved with `M1`, `M2`, `M3` applied to `allZeroState`.

Main results:

* `cutRank_apply1q_le` : a single-qubit gate on one side of the cut never
  increases the cut rank (any `2 × 2` matrix, no unitarity needed);
* `cutRank_applyCZ_cross_le` : a `CZ` whose qubits are on **opposite** sides of the
  cut at most doubles the cut rank; `cutRank_applyCZ_of_mem_mem_le` : a `CZ` inside
  one side does not increase it;
* `cutRank_czState_le` : for a set `E` of CZ edges,
  `cutRank (czState E ψ) S ≤ 2 ^ #(crossing edges of E) * cutRank ψ S`;
* `crossing_stripEdges_card_le_two` and `crossing_hEdgeLayer_sum_le_two` : at most
  two CZ edges of the strip geometry cross a column cut, and the two horizontal
  layers together contribute at most two; `crossing_vEdgeLayer_card_zero` : the
  vertical layer contributes none;
* `cutRank_stripLayers_le_four` : **the strip state has cut rank `≤ 4` at every
  column cut `leftCols k`**, for arbitrary `W`, `k` and arbitrary single-qubit
  layers.

What is *not* claimed: cuts *inside* a column, the tensor decomposition over
row-pair strips, the gluing of strips into a global bond-`≤ 4` MPS, and therefore
not `P9.37` as a whole. See the README (`phase-2r` and its 未证清单).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped Matrix

/-! ### Rank arithmetic of cut matrices -/

/-- Rank is subadditive for matrices over a field. -/
lemma matrix_rank_add_le {m n : Type*} [Fintype n]
    (A B : Matrix m n ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Left and right multiplication by diagonal matrices does not increase the rank. -/
lemma matrix_rank_diag_mul_mul_diag_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) (u : m → ℂ) (v : n → ℂ) :
    (Matrix.diagonal u * A * Matrix.diagonal v).rank ≤ A.rank :=
  (Matrix.rank_mul_le_left (Matrix.diagonal u * A) (Matrix.diagonal v)).trans
    (Matrix.rank_mul_le_right (Matrix.diagonal u) A)

/-- The cut matrix is additive in the state. -/
lemma cutMatrix_add {n : ℕ} (ψ φ : State n) (S : Finset (Fin n)) :
    cutMatrix (ψ + φ) S = cutMatrix ψ S + cutMatrix φ S := by
  ext a b
  rfl

/-- The cut rank is subadditive. -/
lemma cutRank_add_le {n : ℕ} (ψ φ : State n) (S : Finset (Fin n)) :
    cutRank (ψ + φ) S ≤ cutRank ψ S + cutRank φ S := by
  unfold cutRank
  rw [cutMatrix_add]
  exact matrix_rank_add_le _ _

/-! ### Single-qubit gates on one side of the cut -/

/-- The action of a single-qubit gate at `i : ↥S` on the row index of the cut
matrix. -/
def rowOp {n : ℕ} (S : Finset (Fin n)) (i : ↥S) (U : Matrix2) :
    Matrix (↥S → Bool) (↥S → Bool) ℂ :=
  fun a c => if (∀ j : ↥S, j ≠ i → c j = a j) then U (bitIdx (a i)) (bitIdx (c i)) else 0

/-- Changing the `i`-th coordinate of the left assignment and gluing gives the
same bit string as changing the `i`-th coordinate after gluing. -/
lemma glueBits_update {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (a : ↥S → Bool) (b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool)
    (x : Bool) :
    glueBits S (Function.update a ⟨i, hi⟩ x) b = Function.update (glueBits S a b) i x := by
  funext q
  by_cases hq : q = i
  · subst hq
    simp [glueBits, hi]
  · by_cases hqS : q ∈ S
    · have hne : (⟨q, hqS⟩ : ↥S) ≠ ⟨i, hi⟩ := fun h => hq (congrArg Subtype.val h)
      simp [glueBits, hq, hqS, hne]
    · simp [glueBits, hq, hqS]

/-- **Left action of a single-qubit gate on the cut matrix.** -/
lemma cutMatrix_apply1q_of_mem {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ S) (U : Matrix2) :
    cutMatrix (apply1q U i ψ) S = rowOp S ⟨i, hi⟩ U * cutMatrix ψ S := by
  classical
  funext a b
  have hLHS : cutMatrix (apply1q U i ψ) S a b =
      ∑ x : Bool, U (bitIdx (a ⟨i, hi⟩)) (bitIdx x) *
        cutMatrix ψ S (Function.update a ⟨i, hi⟩ x) b := by
    rw [cutMatrix_apply_eq]
    unfold apply1q
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hgi : glueBits S a b i = a ⟨i, hi⟩ := by simp [glueBits, hi]
    rw [hgi, cutMatrix_apply_eq, glueBits_update hi]
  have hRHS : (rowOp S ⟨i, hi⟩ U * cutMatrix ψ S) a b =
      ∑ x : Bool, U (bitIdx (a ⟨i, hi⟩)) (bitIdx x) *
        cutMatrix ψ S (Function.update a ⟨i, hi⟩ x) b := by
    rw [Matrix.mul_apply]
    have hsub : (Finset.univ.image (fun x : Bool => Function.update a ⟨i, hi⟩ x)) ⊆
        (Finset.univ : Finset (↥S → Bool)) := Finset.subset_univ _
    have hzero : ∀ c ∈ (Finset.univ : Finset (↥S → Bool)),
        c ∉ Finset.univ.image (fun x : Bool => Function.update a ⟨i, hi⟩ x) →
        rowOp S ⟨i, hi⟩ U a c * cutMatrix ψ S c b = 0 := by
      intro c _ hc
      have hcond : ¬ (∀ j : ↥S, j ≠ ⟨i, hi⟩ → c j = a j) := by
        intro h
        refine hc (Finset.mem_image.mpr ⟨c ⟨i, hi⟩, Finset.mem_univ _, ?_⟩)
        funext j
        by_cases hj : j = ⟨i, hi⟩
        · subst hj; simp
        · rw [Function.update_apply, ite_eq_right hj]
          exact (h j hj).symm
      simp only [rowOp, ite_eq_right hcond, zero_mul]
    have hinj : Set.InjOn (fun x : Bool => Function.update a ⟨i, hi⟩ x)
        ↑(Finset.univ : Finset Bool) := by
      intro x _ y _ h
      have := congrFun h ⟨i, hi⟩
      simpa using this
    calc ∑ c : ↥S → Bool, rowOp S ⟨i, hi⟩ U a c * cutMatrix ψ S c b
        = ∑ c ∈ Finset.univ.image (fun x : Bool => Function.update a ⟨i, hi⟩ x),
            rowOp S ⟨i, hi⟩ U a c * cutMatrix ψ S c b :=
          (Finset.sum_subset hsub hzero).symm
      _ = ∑ x : Bool, rowOp S ⟨i, hi⟩ U a (Function.update a ⟨i, hi⟩ x) *
            cutMatrix ψ S (Function.update a ⟨i, hi⟩ x) b := Finset.sum_image hinj
      _ = ∑ x : Bool, U (bitIdx (a ⟨i, hi⟩)) (bitIdx x) *
            cutMatrix ψ S (Function.update a ⟨i, hi⟩ x) b := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          have hcond : ∀ j : ↥S, j ≠ ⟨i, hi⟩ → Function.update a ⟨i, hi⟩ x j = a j := by
            intro j hj; rw [Function.update_apply, ite_eq_right hj]
          have hxi : Function.update a ⟨i, hi⟩ x ⟨i, hi⟩ = x := by simp
          rw [rowOp, ite_eq_left hcond, hxi]
  exact hLHS.trans hRHS.symm

/-- **A single-qubit gate never increases the cut rank.** -/
theorem cutRank_apply1q_le {n : ℕ} (U : Matrix2) (i : Fin n) (ψ : State n)
    (S : Finset (Fin n)) :
    cutRank (apply1q U i ψ) S ≤ cutRank ψ S := by
  classical
  by_cases hi : i ∈ S
  · unfold cutRank
    rw [cutMatrix_apply1q_of_mem hi]
    exact Matrix.rank_mul_le_right _ _
  · have hi' : i ∈ Sᶜ := by
      rw [compl_eq_filter_notMem]
      simp [hi]
    have hstep : cutRank (apply1q U i ψ) Sᶜ ≤ cutRank ψ Sᶜ := by
      unfold cutRank
      rw [cutMatrix_apply1q_of_mem hi']
      exact Matrix.rank_mul_le_right _ _
    calc cutRank (apply1q U i ψ) S = cutRank (apply1q U i ψ) Sᶜ := cutRank_compl _ S
      _ ≤ cutRank ψ Sᶜ := hstep
      _ = cutRank ψ S := (cutRank_compl ψ S).symm

/-! ### `CZ` gates and the cut -/

/-- A `CZ` with both qubits on the `S` side rescales the rows of the cut matrix. -/
lemma cutMatrix_applyCZ_of_mem_mem {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) :
    cutMatrix (applyCZ i j ψ) S =
      Matrix.diagonal (fun a : ↥S → Bool =>
        if a ⟨i, hi⟩ = true ∧ a ⟨j, hj⟩ = true then (-1 : ℂ) else 1) *
        cutMatrix ψ S := by
  funext a b
  rw [Matrix.diagonal_mul, cutMatrix_apply_eq, cutMatrix_apply_eq]
  unfold applyCZ
  have hgi : glueBits S a b i = a ⟨i, hi⟩ := by simp [glueBits, hi]
  have hgj : glueBits S a b j = a ⟨j, hj⟩ := by simp [glueBits, hj]
  rw [hgi, hgj]
  by_cases hc : a ⟨i, hi⟩ = true ∧ a ⟨j, hj⟩ = true
  · rw [ite_eq_left hc, ite_eq_left hc]; ring
  · rw [ite_eq_right hc, ite_eq_right hc, one_mul]

/-- **A `CZ` with both qubits on the `S` side never increases the cut rank.** -/
theorem cutRank_applyCZ_of_mem_mem_le {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) :
    cutRank (applyCZ i j ψ) S ≤ cutRank ψ S := by
  unfold cutRank
  rw [cutMatrix_applyCZ_of_mem_mem ψ S hi hj]
  exact Matrix.rank_mul_le_right _ _

/-- Scalar form of the decomposition of a crossing `CZ` phase into a
diagonal-plus-rank-one-correction form. -/
lemma cz_phase_decomp (p : ℂ) (x y : Bool) :
    (if x = true ∧ y = true then -p else p) =
      p + (if x = true then (-2 : ℂ) else 0) * p * (if y = true then (1 : ℂ) else 0) := by
  cases x <;> cases y
  all_goals simp
  all_goals ring

/-- Pointwise form of the cut matrix of a crossing `CZ`. -/
lemma cutMatrix_applyCZ_apply_of_mem_notMem {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    {i j : Fin n} (hi : i ∈ S) (hj : j ∉ S)
    (a : ↥S → Bool) (b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) :
    cutMatrix (applyCZ i j ψ) S a b =
      if a ⟨i, hi⟩ = true ∧ b ⟨j, mem_complFilter.mpr hj⟩ = true then -(cutMatrix ψ S a b)
        else cutMatrix ψ S a b := by
  rw [cutMatrix_apply_eq, cutMatrix_apply_eq]
  unfold applyCZ
  have hgi : glueBits S a b i = a ⟨i, hi⟩ := by simp [glueBits, hi]
  have hgj : glueBits S a b j = b ⟨j, mem_complFilter.mpr hj⟩ := by simp [glueBits, hj]
  rw [hgi, hgj]

/-- **A `CZ` straddling the cut at most doubles the cut rank.** -/
theorem cutRank_applyCZ_cross_le {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    {i j : Fin n} (hi : i ∈ S) (hj : j ∉ S) :
    cutRank (applyCZ i j ψ) S ≤ 2 * cutRank ψ S := by
  classical
  have hj' : j ∈ Finset.univ.filter (fun q : Fin n => q ∉ S) := by simp [hj]
  -- the phase factor of a crossing `CZ` is `1 + u a * v b`, a rank-two correction
  have hM' : cutMatrix (applyCZ i j ψ) S =
      cutMatrix ψ S +
        Matrix.diagonal (fun a : ↥S → Bool => if a ⟨i, hi⟩ = true then (-2 : ℂ) else 0) *
          cutMatrix ψ S *
        Matrix.diagonal (fun b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool =>
          if b ⟨j, hj'⟩ = true then (1 : ℂ) else 0) := by
    funext a b
    rw [cutMatrix_applyCZ_apply_of_mem_notMem hi hj a b, Matrix.add_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    exact cz_phase_decomp _ _ _
  have h2 : cutRank (applyCZ i j ψ) S ≤
      (cutMatrix ψ S).rank +
        (Matrix.diagonal (fun a : ↥S → Bool => if a ⟨i, hi⟩ = true then (-2 : ℂ) else 0) *
          cutMatrix ψ S *
          Matrix.diagonal (fun b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool =>
            if b ⟨j, hj'⟩ = true then (1 : ℂ) else 0)).rank := by
    unfold cutRank
    rw [hM']
    exact matrix_rank_add_le _ _
  have h3 : (Matrix.diagonal (fun a : ↥S → Bool => if a ⟨i, hi⟩ = true then (-2 : ℂ) else 0) *
        cutMatrix ψ S *
        Matrix.diagonal (fun b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool =>
          if b ⟨j, hj'⟩ = true then (1 : ℂ) else 0)).rank ≤ (cutMatrix ψ S).rank :=
    matrix_rank_diag_mul_mul_diag_le _ _ _
  have h4 : cutRank ψ S = (cutMatrix ψ S).rank := rfl
  rw [h4]
  omega

/-- `CZ` is symmetric in its two qubits. -/
lemma applyCZ_symm {n : ℕ} (i j : Fin n) (ψ : State n) :
    applyCZ i j ψ = applyCZ j i ψ := by
  funext x
  unfold applyCZ
  by_cases h : x i = true ∧ x j = true
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2, h'.1⟩)]

/-- The edge `e` straddles the cut `S`, as a decidable predicate (so that the
crossing edges of a finite set can be filtered without classical choice). -/
def crossesDecide {n : ℕ} (S : Finset (Fin n)) (e : Fin n × Fin n) : Bool :=
  (decide (e.1 ∈ S) && !decide (e.2 ∈ S)) || (decide (e.2 ∈ S) && !decide (e.1 ∈ S))

/-- The edge `e` straddles the cut `S`. -/
def CrossesEdge {n : ℕ} (S : Finset (Fin n)) (e : Fin n × Fin n) : Prop := crossesDecide S e = true

lemma crosses_iff {n : ℕ} (S : Finset (Fin n)) (e : Fin n × Fin n) :
    CrossesEdge S e ↔ (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.2 ∈ S ∧ e.1 ∉ S) := by
  unfold CrossesEdge crossesDecide
  by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;> simp [h1, h2]

/-- **The per-edge bound.** A `CZ` on `e` at most doubles the cut rank when `e`
straddles the cut and never increases it otherwise. -/
theorem cutRank_applyCZ_le_of_crosses {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    (e : Fin n × Fin n) (h : CrossesEdge S e) :
    cutRank (applyCZ e.1 e.2 ψ) S ≤ 2 * cutRank ψ S := by
  rcases (crosses_iff S e).mp h with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact cutRank_applyCZ_cross_le ψ S h1 h2
  · rw [applyCZ_symm]
    exact cutRank_applyCZ_cross_le ψ S h2 h1

theorem cutRank_applyCZ_le_of_not_crosses {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    (e : Fin n × Fin n) (h : ¬ CrossesEdge S e) :
    cutRank (applyCZ e.1 e.2 ψ) S ≤ cutRank ψ S := by
  have h' : ¬ ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.2 ∈ S ∧ e.1 ∉ S)) := fun hc => h ((crosses_iff S e).mpr hc)
  clear h
  by_cases h1 : e.1 ∈ S
  · have h2 : e.2 ∈ S := by
      by_contra h2
      exact h' (Or.inl ⟨h1, h2⟩)
    exact cutRank_applyCZ_of_mem_mem_le ψ S h1 h2
  · have h2 : e.2 ∉ S := by
      by_contra h2
      exact h' (Or.inr ⟨h2, h1⟩)
    -- both qubits lie outside `S`, so apply the previous case to the complementary cut
    have h1' : e.1 ∈ Sᶜ := by rw [compl_eq_filter_notMem]; simp [h1]
    have h2' : e.2 ∈ Sᶜ := by rw [compl_eq_filter_notMem]; simp [h2]
    calc cutRank (applyCZ e.1 e.2 ψ) S = cutRank (applyCZ e.1 e.2 ψ) Sᶜ := cutRank_compl _ S
      _ ≤ cutRank ψ Sᶜ := cutRank_applyCZ_of_mem_mem_le ψ Sᶜ h1' h2'
      _ = cutRank ψ S := (cutRank_compl ψ S).symm

/-! ### A `CZ` phase state and its cut rank -/

/-- The state obtained from `ψ` by applying the `CZ` gates of the edge set `E`.
All `CZ` gates are diagonal, so the order of `E` is irrelevant. -/
def czState {n : ℕ} (E : Finset (Fin n × Fin n)) (ψ : State n) : State n :=
  fun x => ψ x * ∏ e ∈ E, (if x e.1 = true ∧ x e.2 = true then (-1 : ℂ) else 1)

lemma czState_empty {n : ℕ} (ψ : State n) : czState ∅ ψ = ψ := by
  funext x
  simp [czState]

lemma czState_insert {n : ℕ} (E : Finset (Fin n × Fin n)) (ψ : State n)
    (e : Fin n × Fin n) (h : e ∉ E) :
    czState (insert e E) ψ = applyCZ e.1 e.2 (czState E ψ) := by
  funext x
  simp only [czState, applyCZ, Finset.prod_insert h]
  by_cases hx : x e.1 = true ∧ x e.2 = true
  · rw [ite_eq_left hx, ite_eq_left hx]
    ring
  · rw [ite_eq_right hx, ite_eq_right hx, one_mul]

/-- **The cut rank after a set of `CZ` gates.** Every edge straddling the cut
contributes one factor `2`, every other edge none. -/
theorem cutRank_czState_le {n : ℕ} (E : Finset (Fin n × Fin n)) (ψ : State n)
    (S : Finset (Fin n)) :
    cutRank (czState E ψ) S ≤
      2 ^ (E.filter (fun e => crossesDecide S e)).card * cutRank ψ S := by
  classical
  induction E using Finset.induction with
  | empty =>
      rw [czState_empty]
      simp
  | insert e E hnot ih =>
      rw [czState_insert E ψ e hnot]
      by_cases hc : CrossesEdge S e
      · have hcard : ((insert e E).filter (fun e => crossesDecide S e)).card =
            (E.filter (fun e => crossesDecide S e)).card + 1 := by
          rw [Finset.filter_insert, ite_eq_left (show crossesDecide S e = true from hc),
            Finset.card_insert_of_notMem]
          simp [hnot]
        calc cutRank (applyCZ e.1 e.2 (czState E ψ)) S
            ≤ 2 * cutRank (czState E ψ) S := cutRank_applyCZ_le_of_crosses _ _ e hc
          _ ≤ 2 * (2 ^ (E.filter (fun e => crossesDecide S e)).card * cutRank ψ S) :=
              Nat.mul_le_mul_left 2 ih
          _ = 2 ^ ((E.filter (fun e => crossesDecide S e)).card + 1) * cutRank ψ S := by
              rw [pow_succ]; ring
          _ = 2 ^ ((insert e E).filter (fun e => crossesDecide S e)).card * cutRank ψ S := by
              rw [hcard]
      · have hcard : ((insert e E).filter (fun e => crossesDecide S e)).card =
            (E.filter (fun e => crossesDecide S e)).card := by
          rw [Finset.filter_insert, ite_eq_right (show ¬ (crossesDecide S e = true) from hc)]
        calc cutRank (applyCZ e.1 e.2 (czState E ψ)) S ≤ cutRank (czState E ψ) S :=
              cutRank_applyCZ_le_of_not_crosses _ _ e hc
          _ ≤ 2 ^ (E.filter (fun e => crossesDecide S e)).card * cutRank ψ S := ih
          _ = 2 ^ ((insert e E).filter (fun e => crossesDecide S e)).card * cutRank ψ S := by
              rw [hcard]

/-! ### The `2 × W` strip, its column cut and the three CZ layers -/

/-- The qubit index of the strip vertex `(r, w)`; `r = 0` and `r = 1` are the two
rows of the row pair, `w` is the column. -/
def stripQubit (W : ℕ) (r : Fin 2) (w : Fin W) : Fin (2 * W) := finProdFinEquiv (r, w)

lemma stripQubit_injective {W : ℕ} {r r' : Fin 2} {w w' : Fin W}
    (h : stripQubit W r w = stripQubit W r' w') : r = r' ∧ w = w' :=
  ⟨congrArg Prod.fst (finProdFinEquiv.injective h),
    congrArg Prod.snd (finProdFinEquiv.injective h)⟩

/-- The column of a qubit of the strip. -/
def stripCol (W : ℕ) (q : Fin (2 * W)) : Fin W := (finProdFinEquiv.symm q).2

@[simp] lemma stripCol_stripQubit {W : ℕ} (r : Fin 2) (w : Fin W) :
    stripCol W (stripQubit W r w) = w := by simp [stripCol, stripQubit]

/-- The column cut `leftCols k`: all qubits in columns `< k`. -/
def leftCols (W k : ℕ) : Finset (Fin (2 * W)) :=
  Finset.univ.filter (fun q => (stripCol W q).val < k)

lemma mem_leftCols {W k : ℕ} {q : Fin (2 * W)} :
    q ∈ leftCols W k ↔ (stripCol W q).val < k := by simp [leftCols]

@[simp] lemma leftCols_stripQubit {W k : ℕ} {r : Fin 2} {w : Fin W} :
    stripQubit W r w ∈ leftCols W k ↔ w.val < k := by
  simp [mem_leftCols]

/-- **A column cut does not distinguish the two rows.** -/
lemma leftCols_same_col {W k : ℕ} {w : Fin W} {r r' : Fin 2} :
    stripQubit W r w ∈ leftCols W k ↔ stripQubit W r' w ∈ leftCols W k := by
  rw [leftCols_stripQubit, leftCols_stripQubit]

/-- Combinatorial shape of a `CZ` edge of the strip: a horizontal edge between
adjacent columns of one row, or the vertical edge inside one column. -/
def IsStripEdge (W : ℕ) (e : Fin (2 * W) × Fin (2 * W)) : Prop :=
  ∃ (r r' : Fin 2) (w w' : Fin W), e = (stripQubit W r w, stripQubit W r' w') ∧
    ((r = r' ∧ w'.val = w.val + 1) ∨ (w = w' ∧ r ≠ r'))

instance decidableIsStripEdge (W : ℕ) : DecidablePred (IsStripEdge W) := fun e => by
  unfold IsStripEdge
  infer_instance

/-- All `CZ` edges of the strip geometry. -/
def stripEdges (W : ℕ) : Finset (Fin (2 * W) × Fin (2 * W)) :=
  Finset.univ.filter (IsStripEdge W)

/-- The horizontal `CZ` layer whose left columns have parity `p` (`M1` for
`p = 0`, `M3` for `p = 1`). -/
def hEdgeLayer (W p : ℕ) : Finset (Fin (2 * W) × Fin (2 * W)) :=
  Finset.univ.filter (fun e => ∃ (r : Fin 2) (w w' : Fin W),
    w.val % 2 = p ∧ w'.val = w.val + 1 ∧ e = (stripQubit W r w, stripQubit W r w'))

/-- The vertical `CZ` layer of the row pair (`M2`, the `V_even` layer). -/
def vEdgeLayer (W : ℕ) : Finset (Fin (2 * W) × Fin (2 * W)) :=
  Finset.univ.filter (fun e => ∃ w : Fin W, e = (stripQubit W 0 w, stripQubit W 1 w))

lemma hEdgeLayer_subset_stripEdges (W p : ℕ) : hEdgeLayer W p ⊆ stripEdges W := by
  intro e he
  obtain ⟨r, w, w', -, hadj, rfl⟩ := (Finset.mem_filter.mp he).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, r, w, w', rfl, Or.inl ⟨rfl, hadj⟩⟩

lemma vEdgeLayer_subset_stripEdges (W : ℕ) : vEdgeLayer W ⊆ stripEdges W := by
  intro e he
  obtain ⟨w, rfl⟩ := (Finset.mem_filter.mp he).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, 1, w, w, rfl, Or.inr ⟨rfl, by decide⟩⟩

/-- **The two horizontal layers are disjoint** (their parities differ). -/
lemma hEdgeLayer_disjoint (W : ℕ) : Disjoint (hEdgeLayer W 0) (hEdgeLayer W 1) := by
  rw [Finset.disjoint_left]
  intro e h0 h1
  obtain ⟨r, w, w', hpar, -, he⟩ := (Finset.mem_filter.mp h0).2
  obtain ⟨r', w₁, w₁', hpar', -, he'⟩ := (Finset.mem_filter.mp h1).2
  rw [he] at he'
  obtain ⟨-, hw⟩ := stripQubit_injective (congrArg Prod.fst he')
  rw [hw] at hpar
  exact absurd (hpar.symm.trans hpar') (by norm_num)

/-! ### Counting the crossing edges -/

/-- Row of the first endpoint of an edge. -/
def pairRow {W : ℕ} (e : Fin (2 * W) × Fin (2 * W)) : Fin 2 := (finProdFinEquiv.symm e.1).1

@[simp] lemma pairRow_stripQubit {W : ℕ} (r : Fin 2) (w w' : Fin W) :
    pairRow (stripQubit W r w, stripQubit W r w') = r := by simp [pairRow, stripQubit]

/-- **A crossing edge of the strip geometry is a horizontal edge between the
columns `k - 1` and `k`.** -/
lemma stripEdge_crosses_pair {W k : ℕ} {e : Fin (2 * W) × Fin (2 * W)}
    (he : e ∈ stripEdges W) (hc : CrossesEdge (leftCols W k) e) :
    ∃ (r : Fin 2) (h1 : k - 1 < W) (h2 : k < W),
      e = (stripQubit W r ⟨k - 1, h1⟩, stripQubit W r ⟨k, h2⟩) := by
  obtain ⟨r, r', w, w', heq, hshape⟩ := (Finset.mem_filter.mp he).2
  rw [heq] at hc
  rcases (crosses_iff _ _).mp hc with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · have h1' : w.val < k := leftCols_stripQubit.mp h1
    have h2' : ¬ w'.val < k := fun hc => h2 (leftCols_stripQubit.mpr hc)
    rcases hshape with ⟨hrr, hadj⟩ | ⟨hww, hrr⟩
    · subst hrr
      have hw' : w'.val = k := by omega
      have hw : w.val = k - 1 := by omega
      refine ⟨r, by omega, by omega, ?_⟩
      rw [heq]
      refine Prod.ext ?_ ?_
      · exact congrArg (stripQubit W r) (Fin.ext (by simp [hw]))
      · exact congrArg (stripQubit W r) (Fin.ext (by simp [hw']))
    · subst hww
      exact absurd h1' h2'
  · have hA : w'.val < k := leftCols_stripQubit.mp h2
    have hB : ¬ w.val < k := fun hc => h1 (leftCols_stripQubit.mpr hc)
    rcases hshape with ⟨hrr, hadj⟩ | ⟨hww, hrr⟩
    · subst hrr
      omega
    · subst hww
      exact absurd hA hB

/-- Two crossing edges of the strip with the same row coincide. -/
lemma stripEdge_crosses_eq {W k : ℕ} {e e' : Fin (2 * W) × Fin (2 * W)}
    (he : e ∈ stripEdges W) (hc : CrossesEdge (leftCols W k) e)
    (he' : e' ∈ stripEdges W) (hc' : CrossesEdge (leftCols W k) e')
    (hrow : pairRow e = pairRow e') : e = e' := by
  obtain ⟨r, h1, h2, rfl⟩ := stripEdge_crosses_pair he hc
  obtain ⟨r', h1', h2', rfl⟩ := stripEdge_crosses_pair he' hc'
  simp only [pairRow_stripQubit] at hrow
  subst hrow
  rfl

/-- **At most two `CZ` edges of the strip geometry cross a column cut**: the two
candidates are the horizontal edges from column `k - 1` to column `k`, one per
row. -/
lemma crossing_stripEdges_card_le_two (W k : ℕ) :
    ((stripEdges W).filter (fun e => crossesDecide (leftCols W k) e)).card ≤ 2 := by
  classical
  set C := (stripEdges W).filter (fun e => crossesDecide (leftCols W k) e) with hC
  have hinj : ∀ e ∈ C, ∀ e' ∈ C, pairRow e = pairRow e' → e = e' := by
    intro e he e' he' hrow
    exact stripEdge_crosses_eq (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
      (Finset.mem_filter.mp he').1 (Finset.mem_filter.mp he').2 hrow
  have := Finset.card_le_card_of_injOn (f := @pairRow W) (s := C)
    (t := (Finset.univ : Finset (Fin 2))) (fun e _ => Finset.mem_univ _) hinj
  simpa using this

/-- **The crossing edges of the two horizontal layers are at most two together.**
The layers are parity-disjoint, and the crossing edges of either lie among the
crossing edges of the whole strip geometry. -/
lemma crossing_hEdgeLayer_sum_le_two (W k : ℕ) :
    ((hEdgeLayer W 0).filter (fun e => crossesDecide (leftCols W k) e)).card +
        ((hEdgeLayer W 1).filter (fun e => crossesDecide (leftCols W k) e)).card ≤ 2 := by
  classical
  set C0 := (hEdgeLayer W 0).filter (fun e => crossesDecide (leftCols W k) e) with hC0
  set C1 := (hEdgeLayer W 1).filter (fun e => crossesDecide (leftCols W k) e) with hC1
  have hdisj : Disjoint C0 C1 := by
    rw [Finset.disjoint_left]
    intro e h0 h1
    exact Finset.disjoint_left.mp (hEdgeLayer_disjoint W) (Finset.mem_filter.mp h0).1
      (Finset.mem_filter.mp h1).1
  have hunion : C0 ∪ C1 ⊆ (stripEdges W).filter (fun e => crossesDecide (leftCols W k) e) := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · have h' := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hEdgeLayer_subset_stripEdges W 0 h'.1, h'.2⟩
    · have h' := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hEdgeLayer_subset_stripEdges W 1 h'.1, h'.2⟩
  calc C0.card + C1.card = (C0 ∪ C1).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ ((stripEdges W).filter (fun e => crossesDecide (leftCols W k) e)).card :=
        Finset.card_le_card hunion
    _ ≤ 2 := crossing_stripEdges_card_le_two W k

/-- **No edge of the vertical layer crosses a column cut.** -/
lemma crossing_vEdgeLayer_card_zero (W k : ℕ) :
    ((vEdgeLayer W).filter (fun e => crossesDecide (leftCols W k) e)).card = 0 := by
  classical
  rw [Finset.card_eq_zero]
  apply Finset.filter_eq_empty_iff.mpr
  intro e he hc
  obtain ⟨w, rfl⟩ := (Finset.mem_filter.mp he).2
  have hcol := leftCols_same_col (W := W) (k := k) (w := w) (r := (0 : Fin 2)) (r' := (1 : Fin 2))
  rcases (crosses_iff _ _).mp hc with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact h2 (hcol.mp h1)
  · exact h1 (hcol.mpr h2)

/-- Sanity check: at the cut `k = 1` of the `2 × 2` strip the two horizontal
layers together have **exactly two** crossing edges, so the exponent `2` of the
counting bound is attained (the bound `4` is not vacuous at the counting level). -/
example : ((hEdgeLayer 2 0).filter (fun e => crossesDecide (leftCols 2 1) e)).card +
    ((hEdgeLayer 2 1).filter (fun e => crossesDecide (leftCols 2 1) e)).card = 2 := by
  decide

/-- Sanity check: the empty cut `k = 0` has no crossing edge. -/
example : ((stripEdges 3).filter (fun e => crossesDecide (leftCols 3 0) e)).card = 0 := by
  decide

/-! ### The strip state and its bond `≤ 4` -/

/-- A single-qubit layer: a list of `(qubit, matrix)` pairs, applied in order. -/
def apply1qList {n : ℕ} (L : List (Fin n × Matrix2)) (ψ : State n) : State n :=
  L.foldr (fun p acc => apply1q p.2 p.1 acc) ψ

lemma cutRank_apply1qLayer_le {n : ℕ} (L : List (Fin n × Matrix2)) (ψ : State n)
    (S : Finset (Fin n)) : cutRank (apply1qList L ψ) S ≤ cutRank ψ S := by
  induction L with
  | nil => exact le_rfl
  | cons p t ih => exact (cutRank_apply1q_le p.2 p.1 _ S).trans ih

/-- The glued bit string is all-false exactly when both sides are. -/
lemma glueBits_allFalse_iff {n : ℕ} {S : Finset (Fin n)}
    (a : ↥S → Bool) (b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) :
    (∀ q, glueBits S a b q = false) ↔
      (∀ q : ↥S, a q = false) ∧
        (∀ q : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)), b q = false) := by
  constructor
  · intro h
    refine ⟨fun q => ?_, fun q => ?_⟩
    · have := h q.1
      simpa [glueBits] using this
    · have hmem : (q : Fin n) ∉ S := (Finset.mem_filter.mp q.2).2
      have := h q.1
      simpa [glueBits, hmem] using this
  · rintro ⟨ha, hb⟩ q
    by_cases hq : q ∈ S
    · simp [glueBits, hq, ha ⟨q, hq⟩]
    · simp [glueBits, hq, hb ⟨q, mem_complFilter.mpr hq⟩]

/-- The all-zero state's cut matrix is the outer product of the all-false
indicators on the two sides of the cut. -/
lemma cutMatrix_allZero_eq_vecMulVec {n : ℕ} (S : Finset (Fin n)) :
    cutMatrix (allZeroState n) S =
      Matrix.vecMulVec
        (fun a : ↥S → Bool => if (∀ q : ↥S, a q = false) then (1 : ℂ) else 0)
        (fun b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool =>
          if (∀ q, b q = false) then (1 : ℂ) else 0) := by
  classical
  ext a b
  rw [Matrix.vecMulVec_apply, cutMatrix_apply_eq, allZeroState]
  by_cases ha : (∀ q : ↥S, a q = false)
  · by_cases hb : (∀ q : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)), b q = false)
    · rw [ite_eq_left ((glueBits_allFalse_iff a b).mpr ⟨ha, hb⟩), ite_eq_left ha,
        ite_eq_left hb]
      norm_num
    · rw [ite_eq_right (fun h => hb ((glueBits_allFalse_iff a b).mp h).2), ite_eq_left ha,
        ite_eq_right hb]
      norm_num
  · rw [ite_eq_right (fun h => ha ((glueBits_allFalse_iff a b).mp h).1), ite_eq_right ha,
      zero_mul]

/-- The all-zero state has cut rank exactly one at every cut. -/
theorem cutRank_allZero_eq_one {n : ℕ} (S : Finset (Fin n)) :
    cutRank (allZeroState n) S = 1 := by
  classical
  unfold cutRank
  rw [cutMatrix_allZero_eq_vecMulVec]
  refine rank_vecMulVec_eq_one _ _ ?_ ?_
  all_goals
    intro h
    have hFalse := congrFun h (fun _ => false)
    simp at hFalse

/-- The all-zero state has cut rank at most one at every cut. -/
lemma cutRank_allZero_le_one {n : ℕ} (S : Finset (Fin n)) :
    cutRank (allZeroState n) S ≤ 1 :=
  (cutRank_allZero_eq_one S).le

/-- **The `2 × W` strip state of the `V_even` depth-three `H,V,H` layout**, with
arbitrary single-qubit layers `L₁ … L₄` around and between the three CZ layers
(`M1`, `M2 = V_even`, `M3`). -/
def stripLayers (W : ℕ) (L₁ L₂ L₃ L₄ : List (Fin (2 * W) × Matrix2)) : State (2 * W) :=
  apply1qList L₄
    (czState (hEdgeLayer W 1)
      (apply1qList L₃
        (czState (vEdgeLayer W)
          (apply1qList L₂
            (czState (hEdgeLayer W 0)
              (apply1qList L₁ (allZeroState (2 * W))))))))

/-- **`V_even` bond bound (source P18-1 / `P9.37`, strip half).** The final state
of a `2 × W` row-pair strip of the depth-three `H,V,H` layout has Schmidt rank
(bond dimension) at most `4` across every column cut `leftCols k`, for arbitrary
`W`, `k` and arbitrary single-qubit gates.

The count is the one of §9.24.2: the vertical layer contributes no crossing
`CZ`, and the two horizontal layers together contribute at most two (the column
`k - 1` belongs to exactly one of the two parities). Two crossing `CZ` gates
therefore give `2 ^ 2 = 4`; single-qubit layers and same-side `CZ` gates do not
increase the cut rank. -/
theorem cutRank_stripLayers_le_four (W k : ℕ)
    (L₁ L₂ L₃ L₄ : List (Fin (2 * W) × Matrix2)) :
    cutRank (stripLayers W L₁ L₂ L₃ L₄) (leftCols W k) ≤ 4 := by
  classical
  set S := leftCols W k with hS
  set c0 : ℕ := ((hEdgeLayer W 0).filter (fun e => crossesDecide S e)).card with hc0
  set c1 : ℕ := ((hEdgeLayer W 1).filter (fun e => crossesDecide S e)).card with hc1
  set cv : ℕ := ((vEdgeLayer W).filter (fun e => crossesDecide S e)).card with hcv
  have hcv0 : cv = 0 := by
    rw [hcv, hS]; exact crossing_vEdgeLayer_card_zero W k
  have hc01 : c0 + c1 ≤ 2 := by
    rw [hc0, hc1, hS]; exact crossing_hEdgeLayer_sum_le_two W k
  have h1 : cutRank (apply1qList L₁ (allZeroState (2 * W))) S ≤ 1 :=
    (cutRank_apply1qLayer_le L₁ _ S).trans (cutRank_allZero_le_one S)
  have h2 : cutRank (czState (hEdgeLayer W 0) (apply1qList L₁ (allZeroState (2 * W)))) S
      ≤ 2 ^ c0 * 1 :=
    (cutRank_czState_le _ _ S).trans (Nat.mul_le_mul_left _ h1)
  have h3 : cutRank (apply1qList L₂
      (czState (hEdgeLayer W 0) (apply1qList L₁ (allZeroState (2 * W))))) S ≤ 2 ^ c0 * 1 :=
    (cutRank_apply1qLayer_le L₂ _ S).trans h2
  have h4 : cutRank (czState (vEdgeLayer W) (apply1qList L₂
      (czState (hEdgeLayer W 0) (apply1qList L₁ (allZeroState (2 * W)))))) S
      ≤ 2 ^ cv * (2 ^ c0 * 1) :=
    (cutRank_czState_le _ _ S).trans (Nat.mul_le_mul_left _ h3)
  have h5 : cutRank (apply1qList L₃ (czState (vEdgeLayer W) (apply1qList L₂
      (czState (hEdgeLayer W 0) (apply1qList L₁ (allZeroState (2 * W))))))) S
      ≤ 2 ^ cv * (2 ^ c0 * 1) :=
    (cutRank_apply1qLayer_le L₃ _ S).trans h4
  have h6 : cutRank (czState (hEdgeLayer W 1) (apply1qList L₃ (czState (vEdgeLayer W)
      (apply1qList L₂ (czState (hEdgeLayer W 0)
        (apply1qList L₁ (allZeroState (2 * W)))))))) S
      ≤ 2 ^ c1 * (2 ^ cv * (2 ^ c0 * 1)) :=
    (cutRank_czState_le _ _ S).trans (Nat.mul_le_mul_left _ h5)
  have h7 := (cutRank_apply1qLayer_le L₄ _ S).trans h6
  refine h7.trans ?_
  rw [hcv0, pow_zero, one_mul]
  have hmul : 2 ^ c1 * (2 ^ c0 * 1) = 2 ^ (c0 + c1) := by rw [pow_add]; ring
  rw [hmul]
  calc 2 ^ (c0 + c1) ≤ 2 ^ 2 := pow_le_pow_right' (by norm_num) hc01
    _ = 4 := by norm_num

end

end QuantumComplexityTheory.Shallow2DBoundary
