import QuantumComplexityTheory.Shallow2DBoundary.StripRank

/-!

# P34-4, first step: the single-crossing-layer rank formula

Source: the research draft, §3.1,
Theorem P34-4.  For a cut `S | Sᶜ` crossed by exactly one `CZ` layer `M` (which is a
matching) and with every `1q` layer strictly below that layer `Z`-diagonal, the source
predicts the exact rank

`rank B_S = 2 ^ free(M)`,  `free(M) = #{e = (u,v) ∈ M : |P_u| = |P_v| = 2}`,

where `P_q ⊆ {0,1}` is the support of `L_0 |0⟩` at qubit `q`.

This file formalizes the **formula itself**, in the sense made precise in `README.md`.

* §1 contains the `4 + 3` layer state of (1.1) (`shallowState`), built from the existing
  `apply1q`/`applyCZ` gates, together with the crossing/matching predicates
  (`Crosses`, `Avoids`, `Matching`, `PerfectMatching`, `SingleCrossing`) and the count
  `freeCount`.
* §2 computes the rank of the **single-crossing tile**: for a product input `⊗_q u_q`
  followed by the `CZ` layer on a matching `M` all of whose edges cross `S`, the cut
  rank is exactly `2 ^ freeCount`.  This covers **every** matching size, not a small one.
* §3 assembles the tile: the cut matrix of the crossing layer is the row amplitude times
  the matching kernel times the column amplitude (`cutMatrix_tile`); deleting the zero
  rows/columns (`rank_submatrix_of_support`), removing the nonzero scalings
  (`rank_diag_scale`) and dropping the coordinates outside the edges
  (`surjective_edgeRestrict`) leaves the edge-indexed tensor
  (`rank_scaled_tile`), whose rank is `2 ^ freeCount`
  (`cutRank_applyCZLayer_localProduct`).  The source-shaped corollary is
  `cutRank_singleCrossing_tile` and the rank-one criterion is `cutRank_eq_one_iff`.

**Boundary.**  The main theorem assumes that the state *entering* the crossing layer is
the product input `⊗_q u_q`.  In the source this is a consequence of "all `1q` layers
strictly below the crossing layer are `Z`-diagonal" together with "no other `CZ` layer
crosses"; that reduction, and the rank invariance under the (local, invertible) layers
above, are **not** formalized here.  Nothing here asserts P34-4 in full generality; see
the README (stage 2o) for the exact boundary and the missing lemmas.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped Matrix

noncomputable section

/-! ## 1. Data of the four-plus-three-layer state -/

/-- The computational-basis support of a single-qubit amplitude vector. -/
def localSupp (u : Bool → ℂ) : Finset Bool :=
  Finset.univ.filter (fun b => u b ≠ 0)

/-- A product input state: qubit `q` carries the single-qubit vector `u q`.  For the
source's instance this is `L_0 |0^n⟩` with `u q` the first column of `L_0` at `q`. -/
def localProductState {n : ℕ} (u : (q : Fin n) → Bool → ℂ) : State n :=
  fun x => ∏ q : Fin n, u q (x q)

/-- A product single-qubit layer: qubit `q` carries the matrix `U q`.  Reuses
`apply1q`; the fold order over the register is irrelevant for the value. -/
def apply1qLayer {n : ℕ} (U : (q : Fin n) → Matrix2) (ψ : State n) : State n :=
  (List.finRange n).foldr (fun q acc => apply1q (U q) q acc) ψ

/-- The phase picked up by the `CZ` layer on the edge set `M`. -/
def czPhase {n : ℕ} (M : Finset (Fin n × Fin n)) (x : BitString n) : ℂ :=
  ∏ e ∈ M, (if x e.1 = true ∧ x e.2 = true then (-1 : ℂ) else 1)

/-- The `CZ` layer on the edge set `M`: a diagonal phase operator.  It is the
composition of the gates `applyCZ e.1 e.2` over the edges (`applyCZLayer_insert`). -/
def applyCZLayer {n : ℕ} (M : Finset (Fin n × Fin n)) (ψ : State n) : State n :=
  fun x => czPhase M x * ψ x

/-- **The `CZ` layer is the iterated `applyCZ` gate**: inserting an edge multiplies the
state by exactly the phase of that `CZ`. -/
lemma applyCZLayer_insert {n : ℕ} (M : Finset (Fin n × Fin n)) (e : Fin n × Fin n)
    (he : e ∉ M) (ψ : State n) :
    applyCZLayer (insert e M) ψ = applyCZLayer M (applyCZ e.1 e.2 ψ) := by
  funext x
  unfold applyCZLayer czPhase applyCZ
  rw [Finset.prod_insert he]
  by_cases h : x e.1 = true ∧ x e.2 = true
  · rw [ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h, one_mul]

lemma applyCZLayer_empty {n : ℕ} (ψ : State n) :
    applyCZLayer (∅ : Finset (Fin n × Fin n)) ψ = ψ := by
  funext x
  simp [applyCZLayer, czPhase]

/-- The edge `(i,j)` crosses the cut `S | Sᶜ`. -/
def Crosses {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) : Prop := (i ∈ S) ≠ (j ∈ S)

/-- No edge of `M` crosses the cut. -/
def Avoids {n : ℕ} (S : Finset (Fin n)) (M : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ M, ¬ Crosses S e.1 e.2

/-- The edge set `M` is a matching: distinct edges share no endpoint. -/
def Matching {n : ℕ} (M : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f

/-- The edge set `M` is a perfect matching on the register. -/
def PerfectMatching {n : ℕ} (M : Finset (Fin n × Fin n)) : Prop :=
  Matching M ∧ ∀ q : Fin n, ∃ e ∈ M, q = e.1 ∨ q = e.2

/-- **The cut `S` spans only the `CZ` layer `M`**: every edge of `M` crosses `S | Sᶜ`,
none of the other two `CZ` layers has a crossing edge, and `M` is a perfect matching.
The index `k₀` of the source is absorbed into the naming of the three layers. -/
def SingleCrossing {n : ℕ} (S : Finset (Fin n))
    (M Ma Mb : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, Crosses S e.1 e.2) ∧ Avoids S Ma ∧ Avoids S Mb ∧ PerfectMatching M

/-- **The number of free cross-cut edges**: edges whose two endpoints both have a
two-dimensional `L_0 |0⟩` support. -/
def freeCount {n : ℕ} (u : (q : Fin n) → Bool → ℂ) (M : Finset (Fin n × Fin n)) : ℕ :=
  (M.filter (fun e => (localSupp (u e.1)).card = 2 ∧ (localSupp (u e.2)).card = 2)).card

/-- The `4 + 3` layer state of the source,
`ψ = L3 · CZ2 · L2 · CZ1 · L1 · CZ0 · L0 |0^n⟩`. -/
def shallowState {n : ℕ} (L0 L1 L2 L3 : (q : Fin n) → Matrix2)
    (M0 M1 M2 : Finset (Fin n × Fin n)) : State n :=
  apply1qLayer L3 (applyCZLayer M2 (apply1qLayer L2 (applyCZLayer M1
    (apply1qLayer L1 (applyCZLayer M0 (apply1qLayer L0 (allZeroState n)))))))

/-! ## 2. The single-crossing tile

The `CZ` kernel on one edge is the unnormalised `2×2` Hadamard `!![1, 1; 1, -1]`;
after a `CZ` layer on a matching it acts as a tensor product over the edges.  Pinning an
endpoint restricts the corresponding side of the `2×2` block to a row (or a column),
which is rank one; keeping both endpoints free keeps the whole `2×2` block, which has
rank two. -/

/-- The `CZ` kernel on one edge, indexed by `Bool`: `!![1, 1; 1, -1]`. -/
def czKernel (x y : Bool) : ℂ := if x = true ∧ y = true then -1 else 1

/-- The `2×2` `CZ` kernel as a matrix over `Bool`. -/
def czKernelMat : Matrix Bool Bool ℂ := fun x y => czKernel x y

lemma czKernel_ne_zero (x y : Bool) : czKernel x y ≠ 0 := by
  unfold czKernel
  split <;> norm_num

/-- The `CZ` kernel restricted to the supports `P`, `Q`. -/
def czBlock (P Q : Finset Bool) : Matrix ↥P ↥Q ℂ :=
  fun x y => czKernel (x : Bool) (y : Bool)

/-- The `CZ` kernel is a tensor product over the edges of a matching: entry `(a,b)` is
the product of the one-edge kernels. -/
def tensorSupp {k : ℕ} (L R : Fin k → Finset Bool) :
    Matrix ((i : Fin k) → ↥(L i)) ((i : Fin k) → ↥(R i)) ℂ :=
  fun a b => ∏ i, czKernel (a i) (b i)

/-- Splitting the first coordinate off a dependent function on `Fin (k+1)`. -/
def piFinSucc {k : ℕ} {α : Fin (k + 1) → Type*} :
    ((i : Fin (k + 1)) → α i) ≃ α 0 × ((i : Fin k) → α i.succ) where
  toFun f := (f 0, fun (i : Fin k) => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    exact congrFun (Fin.cons_self_tail f) i
  right_inv p := by
    simp [Fin.cons_zero, Fin.cons_succ]

@[simp] lemma piFinSucc_apply {k : ℕ} {α : Fin (k + 1) → Type*}
    (f : (i : Fin (k + 1)) → α i) :
    piFinSucc f = (f 0, fun (i : Fin k) => f i.succ) := rfl

@[simp] lemma piFinSucc_symm_apply {k : ℕ} {α : Fin (k + 1) → Type*}
    (p : α 0 × ((i : Fin k) → α i.succ)) (i : Fin (k + 1)) :
    piFinSucc.symm p i = Fin.cons p.1 p.2 i := rfl

/-- The canonical identification `↥univ ≃ Bool`. -/
def univBoolEquiv : ↥(Finset.univ : Finset Bool) ≃ Bool where
  toFun x := x.1
  invFun x := ⟨x, Finset.mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The tile splits as the Kronecker product of the first block and the rest. -/
lemma tensorSupp_succ {k : ℕ} (L R : Fin (k + 1) → Finset Bool) :
    tensorSupp L R =
      (kron (czBlock (L 0) (R 0))
        (tensorSupp (fun i => L i.succ) (fun i => R i.succ))).reindex
        (piFinSucc (α := fun i => ↥(L i))).symm
        (piFinSucc (α := fun i => ↥(R i))).symm := by
  ext a b
  simp only [Matrix.reindex_apply, tensorSupp]
  rw [Fin.prod_univ_succ]
  simp [czBlock, tensorSupp]

/-- **Rank of the single-crossing tile**, for an arbitrary matching size: the rank is the
product of the ranks of the restricted one-edge blocks. -/
theorem rank_tensorSupp {k : ℕ} :
    ∀ (L R : Fin k → Finset Bool),
      (tensorSupp L R).rank = ∏ i, (czBlock (L i) (R i)).rank := by
  induction k with
  | zero =>
    intro L R
    have hzero : tensorSupp L R = (fun _ _ => (1 : ℂ) : Matrix ((i : Fin 0) → ↥(L i))
        ((i : Fin 0) → ↥(R i)) ℂ) := by
      ext a b
      simp [tensorSupp]
    have hne1 : (fun _ : ((i : Fin 0) → ↥(L i)) => (1 : ℂ)) ≠ 0 := by
      intro h
      exact one_ne_zero (congrFun h (fun i => i.elim0))
    have hne2 : (fun _ : ((i : Fin 0) → ↥(R i)) => (1 : ℂ)) ≠ 0 := by
      intro h
      exact one_ne_zero (congrFun h (fun i => i.elim0))
    have hvv : (fun _ _ => (1 : ℂ) : Matrix ((i : Fin 0) → ↥(L i))
        ((i : Fin 0) → ↥(R i)) ℂ) = Matrix.vecMulVec
        (fun _ : ((i : Fin 0) → ↥(L i)) => (1 : ℂ))
        (fun _ : ((i : Fin 0) → ↥(R i)) => (1 : ℂ)) := by
      ext a b
      simp [Matrix.vecMulVec_apply]
    rw [hzero, hvv, rank_vecMulVec_eq_one _ _ hne1 hne2]
    simp
  | succ k ih =>
    intro L R
    rw [tensorSupp_succ, Matrix.rank_reindex, rank_kron, Fin.prod_univ_succ]
    congr 1
    exact ih (fun i => L i.succ) (fun i => R i.succ)

lemma czKernelMat_mul_self :
    czKernelMat * czKernelMat = (2 : ℂ) • (1 : Matrix Bool Bool ℂ) := by
  ext x y
  cases x <;> cases y <;> simp [czKernelMat, czKernel, Matrix.mul_apply]
  norm_num

/-- The full `2×2` `CZ` kernel has rank two. -/
lemma czKernelMat_rank : czKernelMat.rank = 2 := by
  have hsq : (czKernelMat * czKernelMat).rank = 2 := by
    rw [czKernelMat_mul_self,
      Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (show (2 : ℂ) ≠ 0 by norm_num))]
    simp
  have hle : (czKernelMat * czKernelMat).rank ≤ czKernelMat.rank := Matrix.rank_mul_le_left _ _
  rw [hsq] at hle
  have hcard : czKernelMat.rank ≤ 2 := by
    simpa using Matrix.rank_le_card_width czKernelMat
  omega

/-- **The rank of one restricted `CZ` block.**  With both supports nonempty (each is a
subset of `{0,1}`), the block has rank two exactly when both endpoints are free, and
rank one otherwise. -/
lemma czBlock_rank (P Q : Finset Bool) (hP : P.Nonempty) (hQ : Q.Nonempty) :
    (czBlock P Q).rank = if P.card = 2 ∧ Q.card = 2 then 2 else 1 := by
  classical
  have hPle : P.card ≤ 2 := by
    have h := Finset.card_le_card (Finset.subset_univ P)
    simpa using h
  have hQle : Q.card ≤ 2 := by
    have h := Finset.card_le_card (Finset.subset_univ Q)
    simpa using h
  have hPpos : 0 < P.card := Finset.card_pos.mpr hP
  have hQpos : 0 < Q.card := Finset.card_pos.mpr hQ
  by_cases hcase : P.card = 2 ∧ Q.card = 2
  · rw [ite_eq_left hcase]
    obtain ⟨hP2, hQ2⟩ := hcase
    have hPuniv : P = Finset.univ := Finset.eq_univ_of_card P (by simpa using hP2)
    have hQuniv : Q = Finset.univ := Finset.eq_univ_of_card Q (by simpa using hQ2)
    subst hPuniv hQuniv
    have hblock : czBlock (Finset.univ : Finset Bool) (Finset.univ : Finset Bool) =
        czKernelMat.reindex univBoolEquiv.symm univBoolEquiv.symm := by
      ext x y
      rfl
    rw [hblock, Matrix.rank_reindex, czKernelMat_rank]
  · rw [ite_eq_right hcase]
    have hone : P.card = 1 ∨ Q.card = 1 := by
      by_contra h
      push Not at h
      exact hcase ⟨by omega, by omega⟩
    rcases hone with hP1 | hQ1
    · have : Subsingleton ↥P :=
        Finset.card_le_one_iff_subsingleton_coe.mp (by omega)
      obtain ⟨p₀, hp₀⟩ := hP
      let p₁ : ↥P := ⟨p₀, hp₀⟩
      have hcol : czBlock P Q = Matrix.vecMulVec
          (fun _ => (1 : ℂ)) (fun y : ↥Q => czKernel (p₁ : Bool) (y : Bool)) := by
        ext x y
        rw [Matrix.vecMulVec_apply]
        have hx : x = p₁ := Subsingleton.elim x p₁
        rw [hx]
        simp [czBlock]
      rw [hcol, rank_vecMulVec_eq_one]
      · intro h
        exact one_ne_zero (congrFun h p₁)
      · intro h
        obtain ⟨y, hy⟩ := hQ
        exact czKernel_ne_zero _ _ (congrFun h ⟨y, hy⟩)
    · have : Subsingleton ↥Q :=
        Finset.card_le_one_iff_subsingleton_coe.mp (by omega)
      obtain ⟨q₀, hq₀⟩ := hQ
      let q₁ : ↥Q := ⟨q₀, hq₀⟩
      have hrow : czBlock P Q = Matrix.vecMulVec
          (fun x : ↥P => czKernel (x : Bool) (q₁ : Bool)) (fun _ => (1 : ℂ)) := by
        ext x y
        rw [Matrix.vecMulVec_apply]
        have hy : y = q₁ := Subsingleton.elim y q₁
        rw [hy]
        simp [czBlock]
      rw [hrow, rank_vecMulVec_eq_one]
      · intro h
        obtain ⟨x, hx⟩ := hP
        exact czKernel_ne_zero _ _ (congrFun h ⟨x, hx⟩)
      · intro h
        exact one_ne_zero (congrFun h q₁)

/-- **A product of `if p then 2 else 1` is `2` to the number of `p`'s.** -/
lemma prod_ite_two {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (∏ i ∈ s, (if p i then (2 : ℕ) else 1)) = 2 ^ (s.filter p).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not (s := s) (p := p)]
  have h1 : (∏ i ∈ s.filter p, (if p i then (2 : ℕ) else 1)) = 2 ^ (s.filter p).card := by
    rw [Finset.prod_congr rfl (g := fun _ => (2 : ℕ)) (fun i hi => ?_)]
    · rw [Finset.prod_const]
    · exact ite_eq_left (Finset.mem_filter.mp hi).2
  have h2 : (∏ i ∈ s.filter (fun i => ¬ p i), (if p i then (2 : ℕ) else 1)) = 1 := by
    refine Finset.prod_eq_one (fun i hi => ?_)
    exact ite_eq_right (Finset.mem_filter.mp hi).2
  rw [h1, h2, mul_one]


/-! ## 3. From the source's hypotheses to the tile

The cut matrix of the state below the crossing layer is a product state, so it is a
rank-one matrix `rowAmp a * colAmp b`, and its entries vanish exactly when an assignment
leaves a local support.  The `CZ` layer on `M` multiplies it entrywise by the matching
kernel `∏_{e ∈ M} czKernel`.  The reduction therefore runs

`cut matrix → (zero rows/columns removed) → (row/column scalings removed) → tile`.
-/

section Bridge

variable {n : ℕ}

/-- The `Sᶜ`-side cut index type of `cutMatrix` (a reducible abbreviation). -/
abbrev ComplIndex (S : Finset (Fin n)) : Type :=
  ↥(Finset.univ.filter (fun q : Fin n => q ∉ S))

/-- The supported assignments on the `S` side. -/
abbrev CutRows (S : Finset (Fin n)) (Pu : Fin n → Finset Bool) : Type :=
  {a : ↥S → Bool // ∀ q : ↥S, a q ∈ Pu q.1}

/-- The supported assignments on the `Sᶜ` side. -/
abbrev CutCols (S : Finset (Fin n)) (Pu : Fin n → Finset Bool) : Type :=
  {b : ComplIndex S → Bool // ∀ q : ComplIndex S, b q ∈ Pu q.1}

/-- Two lemmas about the gluing of `cutMatrix` index sets already available in
`StripRank.lean`: the value of the glued assignment on the two sides. -/
lemma glueBits_of_mem {S : Finset (Fin n)} {a : ↥S → Bool}
    {b : ComplIndex S → Bool}
    {q : Fin n} (h : q ∈ S) : glueBits S a b q = a ⟨q, h⟩ := by
  simp [glueBits, h]

lemma glueBits_of_not_mem {S : Finset (Fin n)} {a : ↥S → Bool}
    {b : ComplIndex S → Bool}
    {q : Fin n} (h : q ∉ S) : glueBits S a b q = b ⟨q, mem_complFilter.mpr h⟩ := by
  simp [glueBits, h]

/-- The amplitude of the product input carried by the `S` side. -/
def rowAmp (S : Finset (Fin n)) (u : (q : Fin n) → Bool → ℂ) (a : ↥S → Bool) : ℂ :=
  ∏ q : ↥S, u q.1 (a q)

/-- The amplitude of the product input carried by the `Sᶜ` side. -/
def colAmp (S : Finset (Fin n)) (u : (q : Fin n) → Bool → ℂ)
    (b : ComplIndex S → Bool) : ℂ :=
  ∏ q : ComplIndex S, u q.1 (b q)

lemma prod_split (S : Finset (Fin n)) (f : Fin n → ℂ) :
    (∏ q : Fin n, f q) =
      (∏ q : ↥S, f q.1) *
        (∏ q : ComplIndex S, f q.1) := by
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun q => q ∈ S) (f := f)).symm
  rw [hsplit,
    Finset.prod_coe_sort (s := S) (f := f),
    Finset.prod_coe_sort (s := Finset.univ.filter (fun q : Fin n => q ∉ S)) (f := f)]
  have h1 : (Finset.univ.filter (fun q : Fin n => q ∈ S)) = S := by
    ext q
    simp
  have h2 : (Finset.univ.filter (fun q : Fin n => ¬ q ∈ S))
      = (Finset.univ.filter (fun q : Fin n => q ∉ S)) := rfl
  rw [h1, h2]

lemma localProductState_glue (S : Finset (Fin n)) (u : (q : Fin n) → Bool → ℂ)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    localProductState u (glueBits S a b) = rowAmp S u a * colAmp S u b := by
  unfold localProductState rowAmp colAmp
  rw [prod_split S (fun q => u q (glueBits S a b q))]
  congr 1
  · exact Finset.prod_congr rfl (fun q _ => by rw [glueBits_of_mem q.2])
  · exact Finset.prod_congr rfl (fun q _ => by rw [glueBits_of_not_mem (mem_complFilter.mp q.2)])

lemma rowAmp_ne_zero_iff (S : Finset (Fin n)) (u : (q : Fin n) → Bool → ℂ)
    (a : ↥S → Bool) :
    rowAmp S u a ≠ 0 ↔ ∀ q : ↥S, a q ∈ localSupp (u q.1) := by
  unfold rowAmp localSupp
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h q
    simpa using h q (Finset.mem_univ q)
  · intro h q _
    simpa using h q

lemma colAmp_ne_zero_iff (S : Finset (Fin n)) (u : (q : Fin n) → Bool → ℂ)
    (b : ComplIndex S → Bool) :
    colAmp S u b ≠ 0 ↔
      ∀ q : ComplIndex S, b q ∈ localSupp (u q.1) := by
  unfold colAmp localSupp
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h q
    simpa using h q (Finset.mem_univ q)
  · intro h q _
    simpa using h q

/-! ### Rank toolbox: deleting zero rows/columns and removing nonzero scalings -/

/-- **Rows and columns outside their support do not contribute to the rank.** -/
lemma rank_submatrix_of_support {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (p : m → Prop) (q : n → Prop) [DecidablePred p] [DecidablePred q]
    (hp : ∀ i, ¬ p i → ∀ j, A i j = 0) (hq : ∀ j, ¬ q j → ∀ i, A i j = 0) :
    A.rank = (A.submatrix (Subtype.val : {i // p i} → m) (Subtype.val : {j // q j} → n)).rank := by
  classical
  set Asub : Matrix {i // p i} {j // q j} ℂ :=
    A.submatrix (Subtype.val : {i // p i} → m) (Subtype.val : {j // q j} → n) with hAsub
  have hle : Asub.rank ≤ A.rank := Matrix.rank_submatrix_le A _ _
  refine le_antisymm ?_ hle
  set E : Matrix m {i // p i} ℂ := Matrix.of (fun i a => if (a : m) = i then 1 else 0) with hE
  set F : Matrix {j // q j} n ℂ := Matrix.of (fun b j => if (b : n) = j then 1 else 0) with hF
  have hEA : ∀ (i : m) (b : {j // q j}), (E * Asub) i b = A i b := by
    intro i b
    rw [Matrix.mul_apply]
    by_cases hi : p i
    · rw [Fintype.sum_eq_single (⟨i, hi⟩ : {i // p i})]
      · rw [hE, hAsub]
        simp [Matrix.of_apply, Matrix.submatrix_apply]
      · intro a ha
        rw [hE]
        simp only [Matrix.of_apply]
        have hne : ¬ ((a : m) = i) := fun h => ha (Subtype.ext h)
        rw [ite_eq_right hne, zero_mul]
    · have h0 : A i b = 0 := hp i hi b
      rw [h0]
      refine Finset.sum_eq_zero (fun a _ => ?_)
      rw [hE]
      simp only [Matrix.of_apply]
      have hne : ¬ ((a : m) = i) := fun h => hi (h ▸ a.2)
      rw [ite_eq_right hne, zero_mul]
  have hEAF : E * Asub * F = A := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hj : q j
    · rw [Fintype.sum_eq_single (⟨j, hj⟩ : {j // q j})]
      · rw [hEA, hF]
        simp [Matrix.of_apply]
      · intro b hb
        rw [hF]
        simp only [Matrix.of_apply]
        have hne : ¬ ((b : n) = j) := fun h => hb (Subtype.ext h)
        rw [ite_eq_right hne, mul_zero]
    · have h0 : A i j = 0 := hq j hj i
      rw [h0]
      refine Finset.sum_eq_zero (fun b _ => ?_)
      rw [hF]
      simp only [Matrix.of_apply]
      have hne : ¬ ((b : n) = j) := fun h => hj (h ▸ b.2)
      rw [ite_eq_right hne, mul_zero]
  calc A.rank = (E * Asub * F).rank := by rw [hEAF]
    _ ≤ (E * Asub).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Asub.rank := Matrix.rank_mul_le_right _ _

/-- **Nonzero row and column scalings do not change the rank.** -/
lemma rank_diag_scale {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (d : m → ℂ) (e : n → ℂ) (hd : ∀ i, d i ≠ 0) (he : ∀ j, e j ≠ 0) :
    Matrix.rank ((fun i j => d i * A i j * e j) : Matrix m n ℂ) = A.rank := by
  classical
  have hdet_d : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
  have hdet_e : (Matrix.diagonal e).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => he j)
  have hEq : ((fun i j => d i * A i j * e j) : Matrix m n ℂ)
      = Matrix.diagonal d * A * Matrix.diagonal e := by
    ext i j
    simp
  rw [hEq, Matrix.rank_mul_eq_left_of_det_ne_zero (Matrix.diagonal e) _ hdet_e,
    Matrix.rank_mul_eq_right_of_det_ne_zero (Matrix.diagonal d) A hdet_d]

/-! ### The edge data of the crossing layer -/

/-- The `S`-endpoint of an edge of `M`, as an element of `↥S`. -/
def edgeRow (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (e : ↥M) : ↥S :=
  ⟨e.1.1, (hcross e.1 e.2).1⟩

/-- The `Sᶜ`-endpoint of an edge of `M`, as an element of the complement index type. -/
def edgeCol (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (e : ↥M) :
    ComplIndex S :=
  ⟨e.1.2, mem_complFilter.mpr (hcross e.1 e.2).2⟩

/-- The `S`-endpoints of the edges, enumerated by `Fin M.card`. -/
def edgeRowFin (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (i : Fin M.card) : ↥S :=
  edgeRow S M hcross (M.equivFin.symm i)

/-- The `Sᶜ`-endpoints of the edges, enumerated by `Fin M.card`. -/
def edgeColFin (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (i : Fin M.card) :
    ComplIndex S :=
  edgeCol S M hcross (M.equivFin.symm i)

/-- The matching kernel of the crossing layer, on the full cut index sets. -/
def tileKernel (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) : ℂ :=
  ∏ i : Fin M.card,
    czKernel (a (edgeRowFin S M hcross i)) (b (edgeColFin S M hcross i))

lemma edgeRow_injective (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M) :
    Function.Injective (edgeRow S M hcross) := by
  intro e f h
  have h1 : (e : Fin n × Fin n).1 = (f : Fin n × Fin n).1 := congrArg Subtype.val h
  exact Subtype.ext (hmatch e.1 e.2 f.1 f.2 (Or.inl h1))

lemma edgeCol_injective (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M) :
    Function.Injective (edgeCol S M hcross) := by
  intro e f h
  have h1 : (e : Fin n × Fin n).2 = (f : Fin n × Fin n).2 := congrArg Subtype.val h
  exact Subtype.ext (hmatch e.1 e.2 f.1 f.2 (Or.inr (Or.inr (Or.inr h1))))

/-- **Extension of a supported edge assignment**: a value supported at every edge endpoint
extends to a supported assignment on all of `S`.  This is where the matching hypothesis
enters — it makes the endpoint map injective. -/
lemma exists_assign_of_injective {ι : Type*} [Fintype ι] (T : Finset (Fin n))
    (P : ι → ↥T) (hP : Function.Injective P)
    (Pu : Fin n → Finset Bool) (hPu : ∀ q : Fin n, ∃ b, b ∈ Pu q)
    (α : ι → Bool) (hα : ∀ i, α i ∈ Pu (P i).1) :
    ∃ a : (q : ↥T) → Bool, (∀ q, a q ∈ Pu q.1) ∧ ∀ i, a (P i) = α i := by
  classical
  let a : (q : ↥T) → Bool := fun q =>
    if h : ∃ i, P i = q then α (Classical.choose h)
    else Classical.choose (hPu q.1)
  have ha_mem : ∀ q, a q ∈ Pu q.1 := by
    intro q
    by_cases h : ∃ i, P i = q
    · have hq : (P (Classical.choose h)).1 = q.1 :=
        congrArg Subtype.val (Classical.choose_spec h)
      simp only [a, dite_eq_left h]
      exact hq ▸ hα (Classical.choose h)
    · simp only [a, dite_eq_right h]
      exact Classical.choose_spec (hPu q.1)
  refine ⟨a, ha_mem, fun i => ?_⟩
  have h : ∃ j, P j = P i := ⟨i, rfl⟩
  have hii : Classical.choose h = i := hP (Classical.choose_spec h)
  simp only [a, dite_eq_left h]
  rw [hii]

/-- The restriction map from supported assignments to edge assignments is surjective. -/
lemma surjective_edgeRestrict {ι : Type*} [Fintype ι] (T : Finset (Fin n))
    (P : ι → ↥T) (hP : Function.Injective P)
    (Pu : Fin n → Finset Bool) (hPu : ∀ q : Fin n, ∃ b, b ∈ Pu q) :
    Function.Surjective (fun (a : (q : ↥T) → ↥(Pu q.1)) (i : ι) => a (P i)) := by
  intro α
  obtain ⟨f, hf, hfα⟩ := exists_assign_of_injective T P hP Pu hPu
    (fun i => (α i : Bool)) (fun i => (α i).2)
  exact ⟨fun q => ⟨f q, hf q⟩, funext fun i => Subtype.ext (hfα i)⟩


/-- **The `CZ` phase of the crossing layer is the matching kernel** on the cut index sets. -/
lemma czPhase_glue (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    czPhase M (glueBits S a b) = tileKernel S M hcross a b := by
  unfold czPhase tileKernel
  rw [← Finset.prod_coe_sort (s := M)]
  rw [Fintype.prod_equiv (Finset.equivFin M)
    (fun e : ↥M => if glueBits S a b e.1.1 = true ∧ glueBits S a b e.1.2 = true then
      (-1 : ℂ) else 1)
    (fun i : Fin M.card => if glueBits S a b (M.equivFin.symm i).1.1 = true ∧
      glueBits S a b (M.equivFin.symm i).1.2 = true then (-1 : ℂ) else 1)
    (fun e => by rw [Equiv.symm_apply_apply])]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have h1 := (hcross (M.equivFin.symm i).1 (M.equivFin.symm i).2).1
  have h2 := (hcross (M.equivFin.symm i).1 (M.equivFin.symm i).2).2
  rw [glueBits_of_mem h1, glueBits_of_not_mem h2]
  rfl

/-- **The cut matrix of the crossing layer is the scaled matching kernel.** -/
lemma cutMatrix_tile (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (u : (q : Fin n) → Bool → ℂ) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    cutMatrix (applyCZLayer M (localProductState u)) S a b
      = rowAmp S u a * tileKernel S M hcross a b * colAmp S u b := by
  have h1 : cutMatrix (applyCZLayer M (localProductState u)) S a b
      = applyCZLayer M (localProductState u) (glueBits S a b) := cutMatrix_apply_eq _ _ _ _
  rw [h1]
  have h2 : applyCZLayer M (localProductState u) (glueBits S a b)
      = czPhase M (glueBits S a b) * localProductState u (glueBits S a b) := rfl
  rw [h2, czPhase_glue S M hcross, localProductState_glue]
  ring

/-- **Rank of a scaled, supported matching kernel.**  After deleting the zero rows and
columns and removing the nonzero row/column scalings, the matrix is the tensor product of
the restricted one-edge blocks. -/
lemma rank_scaled_tile {k : ℕ} {n : ℕ}
    (S : Finset (Fin n)) (R : Fin k → ↥S) (C : Fin k → ComplIndex S)
    (hR : Function.Injective R) (hC : Function.Injective C)
    (d : (↥S → Bool) → ℂ) (e : (ComplIndex S → Bool) → ℂ)
    (Pu : Fin n → Finset Bool) (hPu : ∀ q : Fin n, (Pu q).Nonempty)
    (hd : ∀ a, d a ≠ 0 ↔ ∀ q : ↥S, a q ∈ Pu q.1)
    (he : ∀ b, e b ≠ 0 ↔ ∀ q : ComplIndex S, b q ∈ Pu q.1) :
    Matrix.rank ((fun a b => d a * (∏ i : Fin k, czKernel (a (R i)) (b (C i))) * e b) :
      Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ)
      = (tensorSupp (fun i => Pu (R i).1) (fun i => Pu (C i).1)).rank := by
  classical
  set A : Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ :=
    fun a b => d a * (∏ i : Fin k, czKernel (a (R i)) (b (C i))) * e b with hA
  -- (1) delete the zero rows and columns
  have hzero : A.rank
      = (A.submatrix (Subtype.val : {a : ↥S → Bool // d a ≠ 0} → (↥S → Bool))
          (Subtype.val : {b : ComplIndex S → Bool // e b ≠ 0} →
            (ComplIndex S → Bool))).rank := by
    refine rank_submatrix_of_support A (fun a => d a ≠ 0) (fun b => e b ≠ 0) ?_ ?_
    · intro a ha b
      have h0 : d a = 0 := not_not.mp ha
      simp [hA, h0]
    · intro b hb a
      have h0 : e b = 0 := not_not.mp hb
      simp [hA, h0]
  -- (2) remove the nonzero row and column scalings
  have hdiag : (A.submatrix (Subtype.val : {a : ↥S → Bool // d a ≠ 0} → (↥S → Bool))
      (Subtype.val : {b : ComplIndex S → Bool // e b ≠ 0} →
        (ComplIndex S → Bool))).rank
      = Matrix.rank ((fun (a : {a : ↥S → Bool // d a ≠ 0})
          (b : {b : ComplIndex S → Bool // e b ≠ 0}) =>
            ∏ i : Fin k, czKernel (a.1 (R i)) (b.1 (C i))) :
          Matrix {a : ↥S → Bool // d a ≠ 0} {b : ComplIndex S → Bool // e b ≠ 0} ℂ) := by
    have hscale := rank_diag_scale
      (A := (fun (a : {a : ↥S → Bool // d a ≠ 0}) (b : {b : ComplIndex S → Bool // e b ≠ 0}) =>
        ∏ i : Fin k, czKernel (a.1 (R i)) (b.1 (C i))))
      (d := fun a => d a.1) (e := fun b => e b.1) (fun a => a.2) (fun b => b.2)
    have hEq : (A.submatrix (Subtype.val : {a : ↥S → Bool // d a ≠ 0} → (↥S → Bool))
        (Subtype.val : {b : ComplIndex S → Bool // e b ≠ 0} → (ComplIndex S → Bool)))
        = ((fun (a : {a : ↥S → Bool // d a ≠ 0}) (b : {b : ComplIndex S → Bool // e b ≠ 0}) =>
            d a.1 * (∏ i : Fin k, czKernel (a.1 (R i)) (b.1 (C i))) * e b.1) :
          Matrix {a : ↥S → Bool // d a ≠ 0} {b : ComplIndex S → Bool // e b ≠ 0} ℂ) := by
      rw [hA]
      rfl
    rw [hEq, hscale]
  -- (3) the surviving matrix is the tensor product over the edges
  have hsurj : Matrix.rank ((fun (a : {a : ↥S → Bool // d a ≠ 0})
        (b : {b : ComplIndex S → Bool // e b ≠ 0}) =>
          ∏ i : Fin k, czKernel (a.1 (R i)) (b.1 (C i))) :
        Matrix {a : ↥S → Bool // d a ≠ 0} {b : ComplIndex S → Bool // e b ≠ 0} ℂ)
      = (tensorSupp (fun i => Pu (R i).1) (fun i => Pu (C i).1)).rank := by
    have hsub : ((fun (a : {a : ↥S → Bool // d a ≠ 0})
          (b : {b : ComplIndex S → Bool // e b ≠ 0}) =>
            ∏ i : Fin k, czKernel (a.1 (R i)) (b.1 (C i))) :
          Matrix {a : ↥S → Bool // d a ≠ 0} {b : ComplIndex S → Bool // e b ≠ 0} ℂ)
        = (tensorSupp (fun i => Pu (R i).1) (fun i => Pu (C i).1)).submatrix
          (fun (a : {a : ↥S → Bool // d a ≠ 0}) (i : Fin k) =>
            (⟨a.1 (R i), (hd a.1).mp a.2 (R i)⟩ : ↥(Pu (R i).1)))
          (fun (b : {b : ComplIndex S → Bool // e b ≠ 0}) (i : Fin k) =>
            (⟨b.1 (C i), (he b.1).mp b.2 (C i)⟩ : ↥(Pu (C i).1))) := rfl
    rw [hsub]
    refine rank_submatrix_of_surjective _ _ _ (fun α => ?_) (fun β => ?_)
    · obtain ⟨f, hf⟩ := surjective_edgeRestrict (ι := Fin k) S R hR Pu hPu α
      refine ⟨⟨fun q => (f q : Bool), ?_⟩, funext fun i => ?_⟩
      · exact (hd (fun q => (f q : Bool))).mpr (fun q => (f q).2)
      · exact Subtype.ext (congrArg Subtype.val (congrFun hf i))
    · obtain ⟨f, hf⟩ := surjective_edgeRestrict (ι := Fin k)
        (Finset.univ.filter (fun q : Fin n => q ∉ S)) C hC Pu hPu β
      refine ⟨⟨fun q => (f q : Bool), ?_⟩, funext fun i => ?_⟩
      · exact (he (fun q => (f q : Bool))).mpr (fun q => (f q).2)
      · exact Subtype.ext (congrArg Subtype.val (congrFun hf i))
  rw [hzero, hdiag, hsurj]

/-- **P34-4 for a product input**: the cut rank of the crossing `CZ` layer on a matching is
`2 ^ freeCount`, for an arbitrary matching size. -/
theorem cutRank_applyCZLayer_localProduct (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (u : (q : Fin n) → Bool → ℂ)
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (hmatch : Matching M)
    (hPu : ∀ q, (localSupp (u q)).Nonempty) :
    cutRank (applyCZLayer M (localProductState u)) S = 2 ^ freeCount u M := by
  classical
  have hrowinj : Function.Injective (edgeRowFin S M hcross) := by
    intro i j hij
    have h2 : (Finset.equivFin M).symm i = (Finset.equivFin M).symm j :=
      edgeRow_injective S M hcross hmatch hij
    exact (Finset.equivFin M).symm.injective h2
  have hcolinj : Function.Injective (edgeColFin S M hcross) := by
    intro i j hij
    have h2 : (Finset.equivFin M).symm i = (Finset.equivFin M).symm j :=
      edgeCol_injective S M hcross hmatch hij
    exact (Finset.equivFin M).symm.injective h2
  have hrank := rank_scaled_tile (k := M.card) S (edgeRowFin S M hcross)
    (edgeColFin S M hcross) hrowinj hcolinj (rowAmp S u) (colAmp S u)
    (fun q => localSupp (u q)) hPu
    (fun a => rowAmp_ne_zero_iff S u a) (fun b => colAmp_ne_zero_iff S u b)
  have hcut : cutRank (applyCZLayer M (localProductState u)) S
      = Matrix.rank ((fun a b => rowAmp S u a *
          (∏ i : Fin M.card,
            czKernel (a (edgeRowFin S M hcross i)) (b (edgeColFin S M hcross i))) *
          colAmp S u b) : Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ) := by
    unfold cutRank
    congr 1
    ext a b
    exact cutMatrix_tile S M u hcross a b
  rw [hcut, hrank, rank_tensorSupp]
  have hblocks : (∏ i : Fin M.card,
      (czBlock (localSupp (u (edgeRowFin S M hcross i).1))
        (localSupp (u (edgeColFin S M hcross i).1))).rank)
      = ∏ i : Fin M.card,
        (if (localSupp (u (edgeRowFin S M hcross i).1)).card = 2 ∧
          (localSupp (u (edgeColFin S M hcross i).1)).card = 2 then (2 : ℕ) else 1) := by
    exact Finset.prod_congr rfl (fun i _ => czBlock_rank _ _ (hPu _) (hPu _))
  rw [hblocks]
  rw [← Fintype.prod_equiv (Finset.equivFin M)
    (fun e : ↥M => (if (localSupp (u e.1.1)).card = 2 ∧
      (localSupp (u e.1.2)).card = 2 then (2 : ℕ) else 1))
    (fun i : Fin M.card => (if (localSupp (u (edgeRowFin S M hcross i).1)).card = 2 ∧
      (localSupp (u (edgeColFin S M hcross i).1)).card = 2 then (2 : ℕ) else 1))
    (fun e => by simp [edgeRowFin, edgeColFin, edgeRow, edgeCol, Equiv.symm_apply_apply])]
  rw [Finset.prod_coe_sort (s := M) (f := fun e : Fin n × Fin n =>
    (if (localSupp (u e.1)).card = 2 ∧ (localSupp (u e.2)).card = 2 then (2 : ℕ) else 1))]
  rw [prod_ite_two]
  rfl

/-- **P34-4a, rank-one criterion** (for the tile): the cut rank is one exactly when every
crossing edge has at least one pinned endpoint, i.e. no crossing edge is free. -/
theorem cutRank_eq_one_iff (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (u : (q : Fin n) → Bool → ℂ)
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (hPu : ∀ q, (localSupp (u q)).Nonempty) :
    cutRank (applyCZLayer M (localProductState u)) S = 1 ↔
      ∀ e ∈ M, ¬ ((localSupp (u e.1)).card = 2 ∧ (localSupp (u e.2)).card = 2) := by
  rw [cutRank_applyCZLayer_localProduct S M u hcross hmatch hPu, Nat.pow_eq_one,
    freeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- **P34-4 in the shape of the source's hypotheses**, for the crossing tile: the cut
spans exactly the `CZ` layer `M`, that layer is a perfect matching, and `M` is written
with each edge oriented from its `S`-endpoint to its `Sᶜ`-endpoint (the source's matching
is undirected; the orientation is a naming convention and `czKernel` is symmetric). -/
theorem cutRank_singleCrossing_tile
    (S : Finset (Fin n)) (M Ma Mb : Finset (Fin n × Fin n))
    (u : (q : Fin n) → Bool → ℂ)
    (hSC : SingleCrossing S M Ma Mb)
    (hori : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (hPu : ∀ q, (localSupp (u q)).Nonempty) :
    cutRank (applyCZLayer M (localProductState u)) S = 2 ^ freeCount u M :=
  cutRank_applyCZLayer_localProduct S M u hori hSC.2.2.2.1 hPu

end Bridge

end

end QuantumComplexityTheory.Shallow2DBoundary
