/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ThreeColumnBlockRankOne
import QuantumComplexityTheory.Shallow2DBoundary.BlockSpectralGapZero
import QuantumComplexityTheory.Shallow2DBoundary.ConnectedCorrelationZero

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P9.149, block ranks and spectra of the diagonal and the graph/Clifford subclasses

Source: `DELTA2D4-P36.md` §3 (the rows P36-5 and P36-5b of the summary table of §0); inventory `P9.149`
("对角/图/Clifford 子类的块秩与谱").

**Minimal model.** The columns are those of `ThreeColumnBlockRankOne.lean`: four one-qubit layers
`A, B, C, Dv` (matrices written as functions `Cfg → Cfg → ℂ`, rows the input), the layers `CZ` of the
depth-3 `H, V, H` strip in between, product input. The column tensors, the transfer matrices (16 × 16)
and the blocks are the ones defined there.

*The diagonal subclass* (`IsDiagColumn`): all four layers are diagonal in the computational basis.
*The graph/Clifford subclass* (`CliffCol`): the first layer is the Hadamard on both qubits
(`A i j = (1/2) (-1)^{⟨i, j⟩}`), the other three layers are diagonal with entries of modulus one
(identity, `S`, `Z`). The modes `graph`, `H_S`, `H_Z` of the source are of this form.

**What is proved.**

*Diagonal subclass.* `tensorOdd_diag`, `tensorEven_diag`: the tensor of a diagonal column is a phase
times the indicator of `x = 0, r = 0`. `circuitAmplitude_diag`, `circuitAmplitude_diag_eq_prod`: the
amplitude of the circuit is the product of the phases on the all-zero output and `0` elsewhere — the
state is `|0…0⟩` up to a phase, a product state. `transfer_diag_eq`: every diagonal column has the
same transfer matrix `diagTransfer`, whichever its parity (all rows equal to the indicator of the right
bond `(0, 0)`); `diagTransfer_pow`: it is idempotent, so every block of `L ≥ 1` consecutive columns is
the same matrix; `diag_block_rank`: rank 1; `diag_transfer_charpoly`: characteristic polynomial
`X ^ 15 (X - 1)` — one eigenvalue `1`, no second eigenvalue. In the repository's state model,
`cutRank_delta`: every cut of a phase times the all-zero bit string has rank 1.

*Graph/Clifford subclass* (`CliffCol`, turned into a column of the family by `CliffCol.toGates`).
`HH_cliff`, `GG_cliff`, `KK_cliff`: the layer contractions of a Clifford column. `blockOE_cliff`,
`blockEO_cliff`: the block of two consecutive columns, an odd one followed by an even one or the other
way round, is `(1/4) e eᵀ`, where `e` is the indicator of the diagonal pairs — rank 1
(`rank_blockOE_cliff`, `rank_blockEO_cliff`), characteristic polynomial `X ^ 15 (X - 1)`
(`blockOE_cliff_charpoly`, `blockEO_cliff_charpoly`). For a strip of Clifford columns
(`CliffCol.strip`), `rank_block2_cliff` and `block2_cliff_charpoly`: every two consecutive columns,
whichever the parity of the first. Three columns: `rank_block_cliff` and `block_cliff_charpoly`, by
`P40-1` and `P40-1b`, which hold for every instance.

*Light cone.* In the repository's gate model, `cliffordGates W` is the gate list of the graph mode
(a Hadamard on every qubit, then the three `CZ` layers); `isP40Gates_cliffordGates`: it is an instance
of the depth-3 `H, V, H` family. Hence `P40-2` applies: `clifford_zero` (the marginal distribution
factorises across the columns `≤ c-1` and `≥ c+3`, and their classical mutual information is zero) and
`clifford_rho_factorization` (the reduced state on the union is the tensor product of the two
marginals), for every `c`.

**Not formalised.** The `allH` mode (all four layers Hadamard) is covered only by the three-column
statements; that its two-column ranks are `1` or `4` is a number of the checker. The single-column
rank `4` is a number of the checker. The identification of the column model of
`ThreeColumnBlockRankOne` with the repository's gate model is used in one direction only: the
light-cone statement is proved for the explicit gate list `cliffordGates W`, not for an arbitrary
`CliffCol.strip`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.SubclassBlockSpectrum

open scoped BigOperators _root_.Matrix ComplexConjugate
open Polynomial
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.ThreeColumnBlockRankOne
open QuantumComplexityTheory.Shallow2DBoundary.BlockSpectralGapZero (charpoly_vecMulVec block_charpoly)

/-! ### Character sums -/

/-- The four characters of `(Z/2)²` sum to `0`, except the trivial one. -/
lemma sum_cz (x : Cfg) : (∑ r : Cfg, cz x r) = if x = 0 then 4 else 0 := by
  rcases x with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    norm_num [ThreeColumnBlockRankOne.cz, ThreeColumnBlockRankOne.dot, ThreeColumnBlockRankOne.sgnPow,
      Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The characters of `(Z/2)²` are orthonormal. -/
lemma sum_cz_mul_cz (x y : Cfg) : (∑ r : Cfg, cz x r * cz y r) = if x = y then 4 else 0 := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [ThreeColumnBlockRankOne.cz, ThreeColumnBlockRankOne.dot, ThreeColumnBlockRankOne.sgnPow,
      Fintype.sum_prod_type, Fin.sum_univ_two, mul_comm]

/-- The product of a product: `(u vᵀ) (u' v'ᵀ) = ⟨v, u'⟩ ⬝ (u v'ᵀ)`, entrywise. -/
lemma mul_vecMulVec_apply (u v u' v' : OpIdx → ℂ) (i j : OpIdx) :
    (Matrix.vecMulVec u v * Matrix.vecMulVec u' v') i j = (v ⬝ᵥ u') * (u i * v' j) := by
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  calc (∑ s, (u i * v s) * (u' s * v' j)) = ∑ s, (v s * u' s) * (u i * v' j) :=
        Finset.sum_congr rfl fun s _ => by ring
    _ = (∑ s, v s * u' s) * (u i * v' j) := by rw [Finset.sum_mul]
    _ = (v ⬝ᵥ u') * (u i * v' j) := by rw [dotProduct]

/-! ### The diagonal subclass -/

/-- A one-qubit-pair gate that is diagonal in the computational basis. -/
def IsDiagGate (U : Cfg → Cfg → ℂ) : Prop := ∀ i j : Cfg, i ≠ j → U i j = 0

lemma IsDiagGate.eq {U : Cfg → Cfg → ℂ} (hU : IsDiagGate U) (i j : Cfg) :
    U i j = if i = j then U i i else 0 := by
  by_cases h : i = j
  · subst h
    simp
  · simp [hU i j h, h]

/-- A column whose four one-qubit layers are diagonal. -/
def IsDiagColumn (g : ColGates) : Prop :=
  IsDiagGate g.A ∧ IsDiagGate g.B ∧ IsDiagGate g.C ∧ IsDiagGate g.Dv

/-- The phase a diagonal column puts on `|00⟩`. -/
def colPhase (g : ColGates) : ℂ := g.A 0 0 * g.B 0 0 * g.C 0 0 * g.Dv 0 0

/-- A diagonal unitary has unit-modulus diagonal entries. -/
lemma diag_entry_sq {U : Cfg → Cfg → ℂ} (hU : ∀ a b, ∑ x, U a x * conj (U b x) = if a = b then 1 else 0)
    (hd : IsDiagGate U) (a : Cfg) : U a a * conj (U a a) = 1 := by
  have h : ∑ x, U a x * conj (U a x) = 1 := by
    have := hU a a
    simpa using this
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
    (fun b _ hb => by rw [hd a b (fun e => hb e.symm)]; ring)] at h
  exact h

lemma colPhase_sq (g : ColGates) (hd : IsDiagColumn g) : colPhase g * conj (colPhase g) = 1 := by
  obtain ⟨hA, hB, hC, hD⟩ := hd
  calc colPhase g * conj (colPhase g)
      = (g.A 0 0 * conj (g.A 0 0)) * (g.B 0 0 * conj (g.B 0 0)) *
          (g.C 0 0 * conj (g.C 0 0)) * (g.Dv 0 0 * conj (g.Dv 0 0)) := by
        simp only [colPhase, map_mul]
        ring
    _ = 1 := by
        rw [diag_entry_sq g.hA' hA 0, diag_entry_sq g.hB' hB 0, diag_entry_sq g.hC' hC 0,
          diag_entry_sq g.hD' hD 0]
        ring

lemma HH_diag (g : ColGates) (hB : IsDiagGate g.B) (hC : IsDiagGate g.C) (r r' : Cfg) :
    HH g r r' = if r' = r then g.B r r * czv r * g.C r r else 0 := by
  show (∑ b, g.B r b * czv b * g.C b r') = _
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r) (fun b _ hb => by
    rw [hB.eq r b]
    simp [(show r ≠ b from fun e => hb e.symm)])]
  rw [hC.eq r r']
  by_cases h : r = r'
  · subst h
    simp
  · simp [h, Ne.symm h]

lemma GG_diag (g : ColGates) (hd : IsDiagColumn g) (l r : Cfg) :
    GG g l r = if r = 0 then g.A 0 0 * g.B 0 0 * g.C 0 0 else 0 := by
  show (∑ a, g.A 0 a * cz l a * HH g a r) = _
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0) (fun a _ ha => by
    rw [hd.1.eq 0 a]
    simp [(show (0 : Cfg) ≠ a from fun e => ha e.symm)])]
  rw [HH_diag g hd.2.1 hd.2.2.1 0 r]
  have hcz : cz l 0 = 1 := rfl
  rw [hcz]
  by_cases h : r = 0
  · subst h
    have h0 : czv (0 : Cfg) = 1 := rfl
    simp only [h0, ite_true]
    ring
  · simp [h]

/-- **The tensor of a diagonal column (odd position).** -/
theorem tensorOdd_diag (g : ColGates) (hd : IsDiagColumn g) (l x r : Cfg) :
    tensorOdd g l x r = if x = 0 ∧ r = 0 then colPhase g else 0 := by
  unfold tensorOdd
  rw [GG_diag g hd l r, hd.2.2.2.eq r x]
  by_cases hr : r = 0
  · subst hr
    by_cases hx : x = 0
    · subst hx
      simp [colPhase, mul_assoc]
    · simp [Ne.symm hx, hx]
  · simp [hr]

/-- **The tensor of a diagonal column (even position).** -/
theorem tensorEven_diag (g : ColGates) (hd : IsDiagColumn g) (l x r : Cfg) :
    tensorEven g l x r = if x = 0 ∧ r = 0 then colPhase g else 0 := by
  unfold tensorEven
  by_cases hr : r = 0
  · subst hr
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0) (fun b _ hb => by
      rw [HH_diag g hd.2.1 hd.2.2.1 0 b]
      simp [(show b ≠ 0 from fun e => hb e)])]
    rw [HH_diag g hd.2.1 hd.2.2.1 0 0, hd.2.2.2.eq 0 x]
    have hcz : cz l 0 = 1 := rfl
    rw [hcz]
    by_cases hx : x = 0
    · subst hx
      have h0 : czv (0 : Cfg) = 1 := rfl
      rw [h0]
      show g.A 0 0 * (g.B 0 0 * 1 * g.C 0 0) * 1 * (if (0 : Cfg) = 0 then g.Dv 0 0 else 0) = _
      simp only [ite_true, true_and]
      rw [colPhase]
      ring
    · simp [Ne.symm hx, hx]
  · rw [hd.1.eq 0 r]
    simp [Ne.symm hr, hr]

/-- **The amplitude of the circuit of diagonal columns is a product state**: the product of the phases
on the all-zero output, `0` on every other output. -/
theorem circuitAmplitude_diag (gs : List ColGates) (x : List Cfg) (h : ∀ g ∈ gs, IsDiagColumn g)
    (hlen : gs.length = x.length) :
    circuitAmplitude gs x = if ∀ y ∈ x, y = 0 then (gs.map colPhase).prod else 0 := by
  have key : ∀ (odd : Bool) (l : Cfg) (gs : List ColGates) (x : List Cfg), (∀ g ∈ gs, IsDiagColumn g) →
      gs.length = x.length →
      mpsGo odd l gs x = (if ∀ y ∈ x, y = 0 then (gs.map colPhase).prod else 0) := by
    intro odd l gs
    induction gs generalizing odd l with
    | nil =>
      intro x _ hlen
      cases x with
      | nil => simp [mpsGo]
      | cons y ys => simp at hlen
    | cons g gs ih =>
      intro x hall hlen
      cases x with
      | nil => simp at hlen
      | cons y ys =>
        have hg : IsDiagColumn g := hall g (List.mem_cons_self ..)
        have hall' : ∀ g' ∈ gs, IsDiagColumn g' := fun g' hg' => hall g' (List.mem_cons_of_mem _ hg')
        have hlen' : gs.length = ys.length := by simp at hlen; omega
        have ht : ∀ r : Cfg, tensorAt odd g l y r = if y = 0 ∧ r = 0 then colPhase g else 0 := by
          cases odd
          · exact tensorEven_diag g hg l y
          · exact tensorOdd_diag g hg l y
        rw [mpsGo]
        have hterm : ∀ r : Cfg, tensorAt odd g l y r * mpsGo (!odd) r gs ys
            = (if r = 0 then (if y = 0 then colPhase g * mpsGo (!odd) 0 gs ys else 0) else 0) := by
          intro r
          rw [ht r]
          by_cases hr : r = 0 <;> by_cases hy : y = 0 <;> simp [hr, hy]
        rw [Finset.sum_congr rfl (fun r _ => hterm r), Finset.sum_ite_eq']
        rw [ih (!odd) 0 ys hall' hlen']
        by_cases hy : y = 0
        · subst hy
          simp [List.mem_cons]
        · simp [hy, List.mem_cons]
  rw [← mpsAmplitude_eq_circuitAmplitude]
  exact key false 0 gs x h hlen

/-- The same amplitude as a product of single-column factors: a product state. -/
theorem circuitAmplitude_diag_eq_prod (gs : List ColGates) (x : List Cfg)
    (h : ∀ g ∈ gs, IsDiagColumn g) (hlen : gs.length = x.length) :
    circuitAmplitude gs x =
      ((gs.zip x).map fun p => if p.2 = 0 then colPhase p.1 else 0).prod := by
  induction gs generalizing x with
  | nil =>
    cases x with
    | nil => rw [circuitAmplitude_diag [] [] h hlen]; simp
    | cons y ys => simp at hlen
  | cons g gs ih =>
    cases x with
    | nil => simp at hlen
    | cons y ys =>
      have hg : IsDiagColumn g := h g (List.mem_cons_self ..)
      have hall' : ∀ g' ∈ gs, IsDiagColumn g' := fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
      have hlen' : gs.length = ys.length := by simp at hlen; omega
      rw [circuitAmplitude_diag (g :: gs) (y :: ys) h hlen]
      simp only [List.map_cons, List.prod_cons, List.zip_cons_cons]
      rw [← ih ys hall' hlen', circuitAmplitude_diag gs ys hall' hlen']
      by_cases hy : y = 0
      · subst hy
        simp
      · simp [hy, List.mem_cons]

/-- The transfer matrix of a diagonal column (either parity): all rows equal the indicator of the
right bond `(0, 0)`. -/
theorem transfer_diag (g : ColGates) (hd : IsDiagColumn g) (odd : Bool) (l₁ l₂ r₁ r₂ : Cfg) :
    transferOf (tensorAt odd g) (l₁, l₂) (r₁, r₂) = if r₁ = 0 ∧ r₂ = 0 then 1 else 0 := by
  show (∑ x, tensorAt odd g l₁ x r₁ * conj (tensorAt odd g l₂ x r₂)) = _
  have ht : ∀ (l x r : Cfg), tensorAt odd g l x r = if x = 0 ∧ r = 0 then colPhase g else 0 := by
    cases odd
    · exact tensorEven_diag g hd
    · exact tensorOdd_diag g hd
  simp only [ht]
  have hterm : ∀ x : Cfg, (if x = 0 ∧ r₁ = 0 then colPhase g else 0) *
      conj (if x = 0 ∧ r₂ = 0 then colPhase g else 0)
      = (if x = 0 then (if r₁ = 0 ∧ r₂ = 0 then colPhase g * conj (colPhase g) else 0) else 0) := by
    intro x
    by_cases hx : x = 0 <;> by_cases h1 : r₁ = 0 <;> by_cases h2 : r₂ = 0 <;> simp [hx, h1, h2]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_ite_eq']
  rw [colPhase_sq g hd]
  simp

/-- The transfer matrix of a diagonal column. -/
def diagTransfer : Matrix OpIdx OpIdx ℂ := Matrix.of fun _ j => if j = 0 then 1 else 0

lemma diagTransfer_apply (i j : OpIdx) : diagTransfer i j = if j = 0 then 1 else 0 := rfl

/-- Every diagonal column has the transfer matrix `diagTransfer`, whichever its parity. -/
theorem transfer_diag_eq (g : ColGates) (hd : IsDiagColumn g) (odd : Bool) :
    transferOf (tensorAt odd g) = diagTransfer := by
  funext i j
  rcases i with ⟨l₁, l₂⟩
  rcases j with ⟨r₁, r₂⟩
  show transferOfFun (tensorAt odd g) (l₁, l₂) (r₁, r₂) = diagTransfer (l₁, l₂) (r₁, r₂)
  rw [← transferOf_apply, transfer_diag g hd odd, diagTransfer_apply]
  simp [Prod.ext_iff]

/-- `diagTransfer` is idempotent. -/
lemma diagTransfer_mul : diagTransfer * diagTransfer = diagTransfer := by
  funext i j
  show (∑ s : OpIdx, diagTransfer i s * diagTransfer s j) = diagTransfer i j
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)
    (fun s _ hs => by simp [diagTransfer_apply, fun e : s = 0 => hs e])]
  simp only [diagTransfer_apply]
  simp

/-- Every block of `L ≥ 1` consecutive diagonal columns has the same transfer matrix. -/
theorem diagTransfer_pow (L : ℕ) (hL : 0 < L) : diagTransfer ^ L = diagTransfer := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases h : L = 0
    · subst h
      simp
    · rw [pow_succ, ih (by omega), diagTransfer_mul]

/-- `diagTransfer` as an outer product. -/
lemma diagTransfer_eq_vecMulVec :
    diagTransfer = Matrix.vecMulVec (fun _ : OpIdx => 1) (fun r : OpIdx => if r = 0 then 1 else 0) := by
  ext i j
  simp [diagTransfer, Matrix.vecMulVec_apply]

/-- **Every block of `L ≥ 1` consecutive diagonal columns has rank 1.** -/
theorem diag_block_rank (L : ℕ) (hL : 0 < L) : (diagTransfer ^ L).rank = 1 := by
  rw [diagTransfer_pow L hL, diagTransfer_eq_vecMulVec]
  refine rank_vecMulVec_eq_one _ _ (by intro h; have := congrFun h 0; simp at this) ?_
  intro h
  have := congrFun h 0
  simp at this

/-- **No second eigenvalue**: the characteristic polynomial of the transfer matrix of a diagonal
column (hence of every block of `L ≥ 1` columns) is `X ^ 15 (X - 1)`: one eigenvalue `1`, the others
`0`. -/
theorem diag_transfer_charpoly (L : ℕ) (hL : 0 < L) :
    (diagTransfer ^ L).charpoly = X ^ 15 * (X - C 1) := by
  have hcard : Fintype.card OpIdx = 16 := by simp
  have hpos : 0 < Fintype.card OpIdx := Fintype.card_pos_iff.2 ⟨(0, 0), (0, 0)⟩
  rw [diagTransfer_pow L hL, diagTransfer_eq_vecMulVec, charpoly_vecMulVec, hcard]
  norm_num [dotProduct]

/-- **In the repository's state model**: a phase times the all-zero bit string has cut rank 1 across
every cut. -/
theorem cutRank_delta {n : ℕ} (c : ℂ) (hc : c ≠ 0) (S : Finset (Fin n)) :
    cutRank (fun x : BitString n => if x = (fun _ => false) then c else 0) S = 1 := by
  have hglue : ∀ (a : ↥S → Bool) (b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool),
      (fun q => if h : q ∈ S then a ⟨q, h⟩ else b ⟨q, by simp [Finset.mem_filter, h]⟩) = (fun _ => false) ↔
        (a = (fun _ => false) ∧ b = (fun _ => false)) := by
    intro a b
    constructor
    · intro h
      constructor
      · funext q
        have := congrFun h (q : Fin n)
        rw [dite_eq_left q.2] at this
        simpa using this
      · funext q
        have hq : (q : Fin n) ∉ S := by
          have hq' := q.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq'
          exact hq'
        have := congrFun h (q : Fin n)
        rw [dite_eq_right hq] at this
        simpa using this
    · intro h
      obtain ⟨ha, hb⟩ := h
      cases ha
      cases hb
      funext q
      simp
  have hmat : cutMatrix (fun x : BitString n => if x = (fun _ => false) then c else 0) S
      = Matrix.vecMulVec (fun a : ↥S → Bool => if a = (fun _ => false) then c else 0)
          (fun b : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool =>
            if b = (fun _ => false) then 1 else 0) := by
    funext a b
    show (if (fun q => if h : q ∈ S then a ⟨q, h⟩ else b ⟨q, by simp [Finset.mem_filter, h]⟩) = (fun _ => false) then c else 0) = _
    simp only [hglue a b]
    rw [Matrix.vecMulVec_apply]
    show (if a = (fun _ => false) ∧ b = (fun _ => false) then c else 0) =
      (if a = (fun _ => false) then c else 0) * (if b = (fun _ => false) then 1 else 0)
    by_cases ha : a = (fun _ => false) <;> by_cases hb : b = (fun _ => false) <;> simp [ha, hb]
  unfold cutRank
  rw [hmat]
  refine rank_vecMulVec_eq_one _ _ (by
    intro h
    have := congrFun h (fun _ => false)
    simp [hc] at this) ?_
  intro h
  have := congrFun h (fun _ => false)
  simp at this

/-! ### The graph/Clifford subclass -/

/-- `1/2`, as a complex scalar. -/
noncomputable def hc : ℂ := ((1 / 2 : ℝ) : ℂ)

lemma hc_sq : hc * hc = 1 / 4 := by
  unfold hc
  norm_num

lemma hc_real : conj hc = hc := by
  unfold hc
  exact Complex.conj_ofReal (1 / 2)

lemma hc4 : hc * hc * 4 = 1 := by
  unfold hc
  norm_num

lemma cz_comm (x a : Cfg) : cz x a = cz a x := by
  simp [cz, ThreeColumnBlockRankOne.dot, Nat.mul_comm]

/-- The Hadamard on the two qubits of a column: `A i j = (1/2) (-1)^{⟨i, j⟩}`. -/
noncomputable def hhGate : Cfg → Cfg → ℂ := fun i j => hc * cz i j

lemma hhGate_col (a b : Cfg) : (∑ x, conj (hhGate x a) * hhGate x b) = if a = b then 1 else 0 := by
  have hterm : ∀ x : Cfg, conj (hhGate x a) * hhGate x b = (1 / 4 : ℂ) * (cz a x * cz b x) := by
    intro x
    calc conj (hhGate x a) * hhGate x b = (conj hc * cz x a) * (hc * cz x b) := by
          unfold hhGate
          rw [map_mul, conj_cz]
      _ = (hc * hc) * (cz a x * cz b x) := by rw [cz_comm x a, cz_comm x b, hc_real]; ring
      _ = (1 / 4 : ℂ) * (cz a x * cz b x) := by rw [hc_sq]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum, sum_cz_mul_cz]
  by_cases h : a = b
  · subst h
    norm_num
  · simp [h]

lemma hhGate_row (a b : Cfg) : (∑ x, hhGate a x * conj (hhGate b x)) = if a = b then 1 else 0 := by
  have hterm : ∀ x : Cfg, hhGate a x * conj (hhGate b x) = (1 / 4 : ℂ) * (cz a x * cz b x) := by
    intro x
    calc hhGate a x * conj (hhGate b x) = (hc * cz a x) * (conj hc * cz b x) := by
          unfold hhGate
          rw [map_mul, conj_cz]
      _ = (hc * hc) * (cz a x * cz b x) := by rw [hc_real]; ring
      _ = (1 / 4 : ℂ) * (cz a x * cz b x) := by rw [hc_sq]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum, sum_cz_mul_cz]
  by_cases h : a = b
  · subst h
    norm_num
  · simp [h]

/-- `cz 0 r = 1`. -/
lemma cz_zero (r : Cfg) : cz 0 r = 1 := by simp [cz, ThreeColumnBlockRankOne.dot, sgnPow_zero]

/-- The first row of the Hadamard, as a product with its conjugate. -/
lemma hhGate0_prod (a b : Cfg) : hhGate 0 a * conj (hhGate 0 b) = hc * hc := by
  unfold hhGate hc
  rw [cz_zero a, cz_zero b, map_mul, Complex.conj_ofReal]
  norm_num

/-- The diagonal matrix with the entries `d` on the diagonal. -/
def diagMat (d : Cfg → ℂ) : Cfg → Cfg → ℂ := fun i j => if i = j then d i else 0

lemma IsDiagGate_diagMat (d : Cfg → ℂ) : IsDiagGate (diagMat d) := fun i j h => by simp [diagMat, h]

/-- The entries of `diagMat`. -/
lemma diagMat_apply (d : Cfg → ℂ) (i j : Cfg) : diagMat d i j = if i = j then d i else 0 := rfl

lemma diagMat_self (d : Cfg → ℂ) (i : Cfg) : diagMat d i i = d i := by
  rw [diagMat_apply]
  simp

lemma diagMat_eq_zero_of (d : Cfg → ℂ) {i j : Cfg} (h : i ≠ j) : diagMat d i j = 0 := by
  rw [diagMat_apply]
  simp [h]

lemma diagMat_col {d : Cfg → ℂ} (hd : ∀ i, d i * conj (d i) = 1) (a b : Cfg) :
    (∑ x, conj (diagMat d x a) * diagMat d x b) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) (fun x _ hx => by
      rw [diagMat_eq_zero_of d (fun e => hx e)]
      simp)]
    rw [diagMat_self]
    simp only [ite_true]
    rw [mul_comm]
    exact hd a
  · rw [Finset.sum_eq_zero (fun x _ => by
      by_cases hx : x = a
      · rw [hx, diagMat_self, diagMat_eq_zero_of d h]
        simp
      · rw [diagMat_eq_zero_of d hx]
        simp)]
    simp [h]

lemma diagMat_row {d : Cfg → ℂ} (hd : ∀ i, d i * conj (d i) = 1) (a b : Cfg) :
    (∑ x, diagMat d a x * conj (diagMat d b x)) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) (fun x _ hx => by
      rw [diagMat_eq_zero_of d (fun e => hx e.symm)]
      simp)]
    rw [diagMat_self]
    simp only [ite_true]
    exact hd a
  · rw [Finset.sum_eq_zero (fun x _ => by
      by_cases hx : a = x
      · rw [hx, diagMat_self, diagMat_eq_zero_of d (fun e => h (hx.trans e.symm))]
        simp
      · rw [diagMat_eq_zero_of d hx]
        simp)]
    simp [h]

/-- **A column of the graph/Clifford subclass**: the first layer is the Hadamard on both qubits, the
other three layers are diagonal with entries of modulus one (identity, `S`, `Z`). -/
structure CliffCol : Type where
  β : Cfg → ℂ
  γ : Cfg → ℂ
  δ : Cfg → ℂ
  hβ : ∀ i, β i * conj (β i) = 1
  hγ : ∀ i, γ i * conj (γ i) = 1
  hδ : ∀ i, δ i * conj (δ i) = 1

/-- A column of the graph/Clifford subclass, as a column of the general family. -/
noncomputable def CliffCol.toGates (gc : CliffCol) : ColGates :=
  ⟨hhGate, diagMat gc.β, diagMat gc.γ, diagMat gc.δ, hhGate_col, hhGate_row, diagMat_col gc.hβ,
    diagMat_row gc.hβ, diagMat_col gc.hγ, diagMat_row gc.hγ, diagMat_col gc.hδ, diagMat_row gc.hδ⟩

lemma phase_sq (gc : CliffCol) (r : Cfg) :
    (gc.β r * czv r * gc.γ r) * conj (gc.β r * czv r * gc.γ r) = 1 := by
  rw [map_mul, map_mul, conj_czv]
  rw [show gc.β r * czv r * gc.γ r * (conj (gc.β r) * czv r * conj (gc.γ r))
      = (gc.β r * conj (gc.β r)) * (czv r * czv r) * (gc.γ r * conj (gc.γ r)) from by ring]
  rw [gc.hβ r, gc.hγ r, czv_mul_self]
  ring

lemma HH_cliff (gc : CliffCol) (r r' : Cfg) :
    HH gc.toGates r r' = if r' = r then gc.β r * czv r * gc.γ r else 0 := by
  rw [HH_diag gc.toGates (IsDiagGate_diagMat _) (IsDiagGate_diagMat _) r r']
  simp only [CliffCol.toGates, diagMat_apply, ite_true]

lemma HH_cliff_self (gc : CliffCol) (r : Cfg) : HH gc.toGates r r = gc.β r * czv r * gc.γ r := by
  rw [HH_cliff]
  simp

/-- `GG` of a Clifford column: a phase times `cz`. -/
lemma GG_cliff (gc : CliffCol) (l r : Cfg) :
    GG gc.toGates l r = hc * (gc.β r * czv r * gc.γ r) * cz l r := by
  show (∑ a, gc.toGates.A 0 a * cz l a * HH gc.toGates a r) = _
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r) (fun a _ ha => by
    rw [HH_cliff gc a r]
    simp [(show r ≠ a from fun e => ha e.symm)])]
  rw [HH_cliff_self]
  show hhGate 0 r * cz l r * (gc.β r * czv r * gc.γ r) = _
  rw [hhGate, cz_zero]
  ring

lemma GG_cliff_prod (gc : CliffCol) (l₁ l₂ r : Cfg) :
    GG gc.toGates l₁ r * conj (GG gc.toGates l₂ r) = hc * hc * (cz l₁ r * cz l₂ r) := by
  rw [GG_cliff, GG_cliff]
  have h1 : hc * (gc.β r * czv r * gc.γ r) * cz l₁ r * conj (hc * (gc.β r * czv r * gc.γ r) * cz l₂ r)
      = (hc * hc) * ((gc.β r * czv r * gc.γ r) * conj (gc.β r * czv r * gc.γ r)) * (cz l₁ r * cz l₂ r) := by
    simp only [map_mul, conj_cz, hc_real]
    ring
  rw [h1, phase_sq, hc_sq]
  ring

lemma GG_cliff_sq (gc : CliffCol) (l r : Cfg) : GG gc.toGates l r * conj (GG gc.toGates l r) = hc * hc := by
  rw [GG_cliff_prod, cz_mul_self, mul_one]

/-- `KK` of a Clifford column: diagonal, with the characters `cz`. -/
lemma KK_cliff (gc : CliffCol) (l₁ l₂ r₁ r₂ : Cfg) :
    KK gc.toGates l₁ l₂ r₁ r₂ = if r₁ = r₂ then cz l₁ r₁ * cz l₂ r₁ else 0 := by
  show (∑ r', HH gc.toGates r₁ r' * conj (HH gc.toGates r₂ r') * cz l₁ r' * cz l₂ r') = _
  rw [Finset.sum_eq_single_of_mem r₂ (Finset.mem_univ r₂) (fun r' _ hr' => by
    rw [HH_cliff gc r₂ r']
    simp [(show r' ≠ r₂ from fun e => hr' e)])]
  by_cases h : r₁ = r₂
  · subst h
    rw [HH_cliff_self, phase_sq]
    simp
  · rw [HH_cliff gc r₁ r₂]
    simp [h, Ne.symm h]

/-- A two-factor product, entrywise. -/
lemma two_mul_apply (E0 E1 : OpIdx → OpIdx → ℂ) (i j : OpIdx) :
    (Matrix.of E0 * Matrix.of E1) i j = ∑ r₁, ∑ r₂, E0 i (r₁, r₂) * E1 (r₁, r₂) j := by
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type (f := fun q : OpIdx => E0 i q * E1 q j)]

/-- The indicator of the diagonal pairs `(r, r)`. -/
def diagInd : OpIdx → ℂ := fun i => if i.1 = i.2 then 1 else 0

lemma diagInd_apply (i : OpIdx) : diagInd i = if i.1 = i.2 then 1 else 0 := rfl

/-- The block of an odd column followed by an even one. -/
def blockOE (g₀ g₁ : ColGates) : Matrix OpIdx OpIdx ℂ :=
  transferOf (tensorOdd g₀) * transferOf (tensorEven g₁)

/-- The block of an even column followed by an odd one. -/
def blockEO (g₀ g₁ : ColGates) : Matrix OpIdx OpIdx ℂ :=
  transferOf (tensorEven g₀) * transferOf (tensorOdd g₁)

/-- **The two-column block of an odd and an even Clifford column** is `(1/4) e eᵀ`, entrywise. -/
theorem blockOE_cliff (gc₀ gc₁ : CliffCol) (l₁ l₂ s₁ s₂ : Cfg) :
    blockOE gc₀.toGates gc₁.toGates (l₁, l₂) (s₁, s₂) =
      hc * hc * diagInd (l₁, l₂) * diagInd (s₁, s₂) := by
  unfold blockOE
  show (Matrix.of (transferOfFun (tensorOdd gc₀.toGates)) *
      Matrix.of (transferOfFun (tensorEven gc₁.toGates))) (l₁, l₂) (s₁, s₂) = _
  rw [two_mul_apply]
  simp only [transferOf_odd, transferOf_even]
  have hterm : ∀ r₁ r₂ : Cfg,
      (GG gc₀.toGates l₁ r₁ * conj (GG gc₀.toGates l₂ r₂) * (if r₁ = r₂ then 1 else 0)) *
          (gc₁.toGates.A 0 s₁ * conj (gc₁.toGates.A 0 s₂) * KK gc₁.toGates r₁ r₂ s₁ s₂)
        = (if r₂ = r₁ then
            (if s₁ = s₂ then 1 else 0) * ((hc * hc) * (hc * hc)) * (cz l₁ r₁ * cz l₂ r₁) else 0) := by
    intro r₁ r₂
    by_cases h : r₁ = r₂
    · subst h
      have hA : gc₁.toGates.A 0 s₁ * conj (gc₁.toGates.A 0 s₂) = hc * hc := hhGate0_prod s₁ s₂
      rw [hA, KK_self, GG_cliff_prod]
      simp only [ite_true, mul_one]
      ring
    · have h0 : (if r₁ = r₂ then (1 : ℂ) else 0) = 0 := by simp [h]
      rw [h0]
      simp [Ne.symm h]
  rw [Finset.sum_congr rfl (fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => hterm r₁ r₂)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum, sum_cz_mul_cz, diagInd_apply]
  by_cases h1 : l₁ = l₂
  · subst h1
    have h4 : hc * hc * (hc * hc) * 4 = hc * hc := by
      rw [show hc * hc * (hc * hc) * 4 = hc * hc * (hc * hc * 4) from by ring, hc4, mul_one]
    by_cases h2 : s₁ = s₂
    · rw [h2, diagInd_apply]
      simp only [ite_true, one_mul]
      rw [h4, mul_one, mul_one]
    · rw [diagInd_apply]
      simp [h2]
  · simp [h1, diagInd]

/-- **The two-column block of an even and an odd Clifford column** is `(1/4) e eᵀ`, entrywise. -/
theorem blockEO_cliff (gc₀ gc₁ : CliffCol) (l₁ l₂ t₁ t₂ : Cfg) :
    blockEO gc₀.toGates gc₁.toGates (l₁, l₂) (t₁, t₂) =
      hc * hc * diagInd (l₁, l₂) * diagInd (t₁, t₂) := by
  unfold blockEO
  show (Matrix.of (transferOfFun (tensorEven gc₀.toGates)) *
      Matrix.of (transferOfFun (tensorOdd gc₁.toGates))) (l₁, l₂) (t₁, t₂) = _
  rw [two_mul_apply]
  simp only [transferOf_even, transferOf_odd]
  by_cases hts : t₁ = t₂
  · rw [hts]
    have hterm : ∀ r₁ r₂ : Cfg,
        (gc₀.toGates.A 0 r₁ * conj (gc₀.toGates.A 0 r₂) * KK gc₀.toGates l₁ l₂ r₁ r₂) *
            (GG gc₁.toGates r₁ t₂ * conj (GG gc₁.toGates r₂ t₂) * (if t₂ = t₂ then 1 else 0))
          = (if r₁ = r₂ then (hc * hc) * (hc * hc * (cz l₁ r₁ * cz l₂ r₁)) else 0) := by
      intro r₁ r₂
      by_cases h : r₁ = r₂
      · rw [h]
        have hA : gc₀.toGates.A 0 r₂ * conj (gc₀.toGates.A 0 r₂) = hc * hc := hhGate0_prod r₂ r₂
        rw [hA, KK_cliff, GG_cliff_sq]
        simp only [ite_true]
        ring
      · rw [KK_cliff]
        simp [h]
    rw [Finset.sum_congr rfl (fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => hterm r₁ r₂)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_cz_mul_cz, diagInd_apply]
    by_cases h1 : l₁ = l₂
    · subst h1
      simp only [ite_true]
      rw [hc4, diagInd_apply]
      simp only [ite_true, mul_one]
    · simp [h1]
  · rw [Finset.sum_eq_zero (fun r₁ _ => Finset.sum_eq_zero fun r₂ _ => by simp [hts])]
    simp [hts, diagInd]

lemma diagInd_ne_zero : diagInd ≠ 0 := by
  intro h
  have := congrFun h ((0, 0), (0, 0))
  simp [diagInd] at this

/-- **Both two-column blocks of Clifford columns are the rank-one matrix `(1/4) e eᵀ`.** -/
theorem blockOE_eq (gc₀ gc₁ : CliffCol) :
    blockOE gc₀.toGates gc₁.toGates = Matrix.vecMulVec ((hc * hc) • diagInd) diagInd := by
  funext i j
  rcases i with ⟨l₁, l₂⟩
  rcases j with ⟨s₁, s₂⟩
  rw [blockOE_cliff, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]

theorem blockEO_eq (gc₀ gc₁ : CliffCol) :
    blockEO gc₀.toGates gc₁.toGates = Matrix.vecMulVec ((hc * hc) • diagInd) diagInd := by
  funext i j
  rcases i with ⟨l₁, l₂⟩
  rcases j with ⟨t₁, t₂⟩
  rw [blockEO_cliff, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]

/-- **Rank 1** for the two-column blocks of the graph/Clifford subclass, in either order. -/
theorem rank_blockOE_cliff (gc₀ gc₁ : CliffCol) : (blockOE gc₀.toGates gc₁.toGates).rank = 1 := by
  rw [blockOE_eq]
  refine rank_vecMulVec_eq_one _ _ (by
    intro h
    have := congrFun h ((0, 0), (0, 0))
    simp [hc, diagInd] at this) diagInd_ne_zero

theorem rank_blockEO_cliff (gc₀ gc₁ : CliffCol) : (blockEO gc₀.toGates gc₁.toGates).rank = 1 := by
  rw [blockEO_eq]
  refine rank_vecMulVec_eq_one _ _ (by
    intro h
    have := congrFun h ((0, 0), (0, 0))
    simp [hc, diagInd] at this) diagInd_ne_zero

/-- The number of diagonal pairs. -/
lemma sum_diagInd : (∑ i : OpIdx, diagInd i) = 4 := by
  simp only [diagInd, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  norm_num

/-- **No second eigenvalue for the two-column block either**: its characteristic polynomial is
`X ^ 15 (X - 1)`. -/
theorem blockOE_cliff_charpoly (gc₀ gc₁ : CliffCol) :
    (blockOE gc₀.toGates gc₁.toGates).charpoly = X ^ 15 * (X - C 1) := by
  have hcard : Fintype.card OpIdx = 16 := by simp
  have hpos : 0 < Fintype.card OpIdx := Fintype.card_pos_iff.2 ⟨(0, 0), (0, 0)⟩
  have hdot : diagInd ⬝ᵥ ((hc * hc) • diagInd) = 1 := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ i : OpIdx, diagInd i * diagInd i = diagInd i := by
      intro i
      rw [diagInd_apply]
      split
      · ring
      · ring
    calc (∑ i, diagInd i * (hc * hc * diagInd i)) = (∑ i, hc * hc * (diagInd i * diagInd i)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, hc * hc * diagInd i) := Finset.sum_congr rfl fun i _ => by rw [hterm i]
      _ = hc * hc * 4 := by rw [← Finset.mul_sum, sum_diagInd]
      _ = 1 := hc4
  rw [blockOE_eq, charpoly_vecMulVec, hcard, hdot]

theorem blockEO_cliff_charpoly (gc₀ gc₁ : CliffCol) :
    (blockEO gc₀.toGates gc₁.toGates).charpoly = X ^ 15 * (X - C 1) := by
  rw [blockEO_eq, ← blockOE_eq]
  exact blockOE_cliff_charpoly gc₀ gc₁

/-- A strip of Clifford columns. -/
noncomputable def CliffCol.strip {W : ℕ} (gc : Fin W → CliffCol) : Fin W → ColGates :=
  fun w => (gc w).toGates

/-- **Three columns** of the graph/Clifford subclass: rank 1 (by `P40-1`, which holds for every
instance) and characteristic polynomial `X ^ 15 (X - C ν)` (by `P40-1b`). -/
theorem rank_block_cliff {W : ℕ} (gc : Fin W → CliffCol) (c : ℕ) (hc : c + 2 < W) :
    (block (CliffCol.strip gc) c hc).rank = 1 := rank_block (CliffCol.strip gc) c hc

theorem block_cliff_charpoly {W : ℕ} (gc : Fin W → CliffCol) (c : ℕ) (hc : c + 2 < W) :
    ∃ ν : ℂ, (block (CliffCol.strip gc) c hc).charpoly = X ^ 15 * (X - C ν) ∧
      ∀ v : OpIdx → ℂ, v ≠ 0 → ∀ μ : ℂ, block (CliffCol.strip gc) c hc *ᵥ v = μ • v → μ ≠ 0 → μ = ν :=
  block_charpoly (CliffCol.strip gc) c hc

/-- **Two consecutive columns** of the graph/Clifford subclass, whichever the parity of the first. -/
noncomputable def block2 {W : ℕ} (gc : Fin W → CliffCol) (c : ℕ) (hc : c + 1 < W) : Matrix OpIdx OpIdx ℂ :=
  if c % 2 = 1 then blockOE (gc ⟨c, by omega⟩).toGates (gc ⟨c + 1, by omega⟩).toGates
  else blockEO (gc ⟨c, by omega⟩).toGates (gc ⟨c + 1, by omega⟩).toGates

/-- **Two consecutive columns of the graph/Clifford subclass: rank 1.** -/
theorem rank_block2_cliff {W : ℕ} (gc : Fin W → CliffCol) (c : ℕ) (hc : c + 1 < W) :
    (block2 gc c hc).rank = 1 := by
  unfold block2
  split
  · exact rank_blockOE_cliff _ _
  · exact rank_blockEO_cliff _ _

/-- Their characteristic polynomial is `X ^ 15 (X - 1)`: no second eigenvalue. -/
theorem block2_cliff_charpoly {W : ℕ} (gc : Fin W → CliffCol) (c : ℕ) (hc : c + 1 < W) :
    (block2 gc c hc).charpoly = X ^ 15 * (X - C 1) := by
  unfold block2
  split
  · exact blockOE_cliff_charpoly _ _
  · exact blockEO_cliff_charpoly _ _

/-! ### The light cone of the graph mode, in the repository's gate model -/

/-- `CZ` between the columns `w` and `w+1`, on both rows. -/
def hGatePair (W : ℕ) (w : Fin W) (hw : w.val + 1 < W) : List (Gate (W * 2)) :=
  [Gate.CZ (ConeSeparation.site W w 0) (ConeSeparation.site W ⟨w.val + 1, hw⟩ 0),
    Gate.CZ (ConeSeparation.site W w 1) (ConeSeparation.site W ⟨w.val + 1, hw⟩ 1)]

lemma mem_hGatePair (W : ℕ) (w : Fin W) (hw : w.val + 1 < W) (g : Gate (W * 2)) :
    g ∈ hGatePair W w hw ↔
      (g = Gate.CZ (ConeSeparation.site W w 0) (ConeSeparation.site W ⟨w.val + 1, hw⟩ 0) ∨
        g = Gate.CZ (ConeSeparation.site W w 1) (ConeSeparation.site W ⟨w.val + 1, hw⟩ 1)) := by
  simp [hGatePair]

/-- The auxiliary list behind the horizontal `CZ` layer of boundary parity `p`. -/
def hLayerAux (W p : ℕ) : List (Fin W) → List (Gate (W * 2))
  | [] => []
  | w :: l =>
    if h : w.val % 2 = p ∧ w.val + 1 < W then hGatePair W w h.2 ++ hLayerAux W p l else hLayerAux W p l

/-- The horizontal `CZ` layer of boundary parity `p`: one gate pair for each column `w` with
`w % 2 = p` and `w + 1 < W`. -/
def hLayer (W p : ℕ) : List (Gate (W * 2)) := hLayerAux W p (List.finRange W)

/-- The vertical `CZ` layer: one gate per column. -/
def vLayer (W : ℕ) : List (Gate (W * 2)) :=
  (List.finRange W).map fun w : Fin W => Gate.CZ (ConeSeparation.site W w 0) (ConeSeparation.site W w 1)

/-- The layer of a Hadamard on every qubit, as a list of gates. -/
def h1qLayer (n : ℕ) : List (Gate n) := (List.finRange n).map Gate.H

lemma IsOneQGate_of_mem_h1qLayer {n : ℕ} {g : Gate n} (hg : g ∈ h1qLayer n) : ConeSeparation.IsOneQGate g := by
  unfold h1qLayer at hg
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
  trivial

/-- The gate list of the graph mode: `CZ` on the horizontal edges of the odd boundaries, then the
vertical `CZ` layer, then a Hadamard on every qubit followed by `CZ` on the horizontal edges of the
even boundaries. -/
def cliffordGates (W : ℕ) : List (Gate (W * 2)) :=
  hLayer W 1 ++ vLayer W ++ (h1qLayer (W * 2) ++ hLayer W 0)

lemma mem_hLayerAux (W p : ℕ) (l : List (Fin W)) (g : Gate (W * 2)) :
    (g ∈ hLayerAux W p l) ↔
      ∃ w ∈ l, ∃ hw : w.val + 1 < W, w.val % 2 = p ∧
        (g = Gate.CZ (ConeSeparation.site W w 0) (ConeSeparation.site W ⟨w.val + 1, hw⟩ 0) ∨
          g = Gate.CZ (ConeSeparation.site W w 1) (ConeSeparation.site W ⟨w.val + 1, hw⟩ 1)) := by
  induction l with
  | nil => simp [hLayerAux]
  | cons w l ih =>
    by_cases h : w.val % 2 = p ∧ w.val + 1 < W
    · rw [hLayerAux, dite_eq_left h, List.mem_append, mem_hGatePair, ih]
      constructor
      · rintro (h1 | ⟨w', hw', hb, hp, h1⟩)
        · exact ⟨w, List.mem_cons_self .., h.2, h.1, h1⟩
        · exact ⟨w', List.mem_cons_of_mem _ hw', hb, hp, h1⟩
      · rintro ⟨w', hw', hb, hp, h1⟩
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact Or.inl h1
        · exact Or.inr ⟨w', hw', hb, hp, h1⟩
    · rw [hLayerAux, dite_eq_right h, ih]
      constructor
      · rintro ⟨w', hw', hb, hp, h1⟩
        exact ⟨w', List.mem_cons_of_mem _ hw', hb, hp, h1⟩
      · rintro ⟨w', hw', hb, hp, h1⟩
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact absurd ⟨hp, hb⟩ h
        · exact ⟨w', hw', hb, hp, h1⟩

lemma mem_hLayer {W : ℕ} {p : ℕ} {g : Gate (W * 2)} :
    g ∈ hLayer W p ↔
      ∃ (w : Fin W) (hw : w.val + 1 < W), w.val % 2 = p ∧
        (g = Gate.CZ (ConeSeparation.site W w 0) (ConeSeparation.site W ⟨w.val + 1, hw⟩ 0) ∨
          g = Gate.CZ (ConeSeparation.site W w 1) (ConeSeparation.site W ⟨w.val + 1, hw⟩ 1)) := by
  unfold hLayer
  rw [mem_hLayerAux]
  constructor
  · rintro ⟨w, -, hw, hp, h⟩
    exact ⟨w, hw, hp, h⟩
  · rintro ⟨w, hw, hp, h⟩
    exact ⟨w, List.mem_finRange w, hw, hp, h⟩

lemma mem_vLayer {W : ℕ} {g : Gate (W * 2)} :
    g ∈ vLayer W ↔ ∃ w : Fin W, g = Gate.CZ (ConeSeparation.site W w 0) (ConeSeparation.site W w 1) := by
  unfold vLayer
  rw [List.mem_map]
  constructor
  · rintro ⟨w, -, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, List.mem_finRange w, rfl⟩

lemma IsHGate_of_mem_hLayer {W : ℕ} {p : ℕ} {g : Gate (W * 2)} (hg : g ∈ hLayer W p) :
    ConeSeparation.IsHGate p g := by
  rw [mem_hLayer] at hg
  obtain ⟨w, hw, hp, h | h⟩ := hg
  · exact ⟨w.val, w.isLt, hw, 0, 0, hp, h⟩
  · exact ⟨w.val, w.isLt, hw, 1, 1, hp, h⟩

lemma IsVGate_of_mem_vLayer {W : ℕ} {g : Gate (W * 2)} (hg : g ∈ vLayer W) : ConeSeparation.IsVGate g := by
  rw [mem_vLayer] at hg
  obtain ⟨w, h⟩ := hg
  exact ⟨w.val, w.isLt, 0, 1, h⟩

/-- **The gate list of the graph mode is an instance of the depth-3 `H, V, H` family.** -/
theorem isP40Gates_cliffordGates (W : ℕ) : ConeSeparation.IsP40Gates (cliffordGates W) := by
  refine ⟨hLayer W 1, vLayer W, h1qLayer (W * 2) ++ hLayer W 0, rfl,
    fun g hg => Or.inl (IsHGate_of_mem_hLayer hg), fun g hg => Or.inl (IsVGate_of_mem_vLayer hg), ?_⟩
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact Or.inr (IsOneQGate_of_mem_h1qLayer h)
  · exact Or.inl (IsHGate_of_mem_hLayer h)

/-- **The light cone of the graph mode**: for every `c`, the marginal distribution factorises across the
columns `≤ c-1` and `≥ c+3`, and their classical mutual information is zero. -/
theorem clifford_zero (W c : ℕ) :
    (∀ a : ↥(ConeSeparation.leftRegion W c) → Bool, ∀ r : ↥(ConeSeparation.rightRegion W c) → Bool,
        marginal (genProb (applyGates (cliffordGates W) (allZeroState (W * 2))))
            (ConeSeparation.leftRegion W c ∪ ConeSeparation.rightRegion W c) (combine _ _ a r) =
          marginal (genProb (applyGates (cliffordGates W) (allZeroState (W * 2)))) (ConeSeparation.leftRegion W c) a *
            marginal (genProb (applyGates (cliffordGates W) (allZeroState (W * 2)))) (ConeSeparation.rightRegion W c) r) ∧
      classicalCMI (genProb (applyGates (cliffordGates W) (allZeroState (W * 2))))
        (ConeSeparation.leftRegion W c) ∅ (ConeSeparation.rightRegion W c) = 0 :=
  ConnectedCorrelationZero.connected_correlation_summary_p40 (cliffordGates W) (isP40Gates_cliffordGates W)

/-- The same for the reduced states: the state on the union of the two regions is the tensor product of
its two marginals (after the canonical reindexing), by `P40-2`. -/
theorem clifford_rho_factorization (W c : ℕ) :
    kron (rho (applyGates (cliffordGates W) (allZeroState (W * 2))) (ConeSeparation.leftRegion W c))
        (rho (applyGates (cliffordGates W) (allZeroState (W * 2))) (ConeSeparation.rightRegion W c)) =
      (rho (applyGates (cliffordGates W) (allZeroState (W * 2)))
        (ConeSeparation.leftRegion W c ∪ ConeSeparation.rightRegion W c)).submatrix
        (unionRhoRowEquiv (subset_refl (ConeSeparation.leftRegion W c))
          (subset_complFinset_of_disjoint_right
            (disjoint_of_subset_bcone (ConeSeparation.cone_separation W c (cliffordGates W) (isP40Gates_cliffordGates W))))
          (disjoint_of_subset_bcone (ConeSeparation.cone_separation W c (cliffordGates W) (isP40Gates_cliffordGates W)))).symm
        (unionRhoRowEquiv (subset_refl (ConeSeparation.leftRegion W c))
          (subset_complFinset_of_disjoint_right
            (disjoint_of_subset_bcone (ConeSeparation.cone_separation W c (cliffordGates W) (isP40Gates_cliffordGates W))))
          (disjoint_of_subset_bcone (ConeSeparation.cone_separation W c (cliffordGates W) (isP40Gates_cliffordGates W)))).symm :=
  (ConnectedCorrelationZero.connected_correlation_zero_p40 (cliffordGates W) (isP40Gates_cliffordGates W)).1

end QuantumComplexityTheory.Shallow2DBoundary.SubclassBlockSpectrum
