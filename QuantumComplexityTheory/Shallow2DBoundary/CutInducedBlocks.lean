import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.StripFactor
import QuantumComplexityTheory.Shallow2DBoundary.SupportStabilizer

/-!

# T9.1: cut-induced block decomposition (first layer: the marginal distribution)

Source: the research draft §9.16.2,
theorem T9.1, and the block decomposition of `AFFINE-HULL-P5.md` §3.2 (inventory
rows `T9.1`, `L9.4`). The state-level input is `StripFactor.lean`: a circuit whose
gates each stay inside one block of a pairwise disjoint family prepares a
`blockProduct P φ` state (`exists_blockProduct_applyCircuit`,
`exists_stripProductState_of_circuit`). This file starts from that state and
formalizes the **classical** part of T9.1, i.e. the statement

`p_S = ⨂_j p_j`

for the marginal distribution on the cut `S`:

* the marginal support `marginalSupport ψ S` (the set of assignments on `S` that
  occur with nonzero amplitude) and the local supports `supportOn` /
  `marginalSupportOn` of a local factor on its block;
* the assembly lemma `exists_bitString_of_blockAssign`: a bit string is the same
  thing as one assignment per block of a pairwise disjoint covering family
  (this is the index bookkeeping behind both the support and the mass
  factorization);
* **support factorization** (`mem_marginalSupport_blockProduct`): the marginal
  support of a block product state is the Cartesian product of the local marginal
  supports, i.e. `a ∈ A ↔ ∀ j, a|_{S ∩ A_j} ∈ A_j` in the notation of the source;
* **mass factorization** (`marginalMass_blockProduct`): the unnormalised marginal
  mass `∑_{x|_{S} = a} ‖ψ x‖²` is the product of the local marginal masses.
  Normalizing by the total mass is deliberately not taken as a definition here:
  the unnormalised statement is what the block decomposition of `W_A` and `G_u`
  uses, and it does not require a `ProbabilityMassFunction` interface.

Sections 5 and 6 prove the direct-sum decompositions `W_A = ⊕_j W_{A_j}` and
`G_u = ⊕_j G_{A_j}` (the latter through the dot-product splitting
`dot_eq_sum_blockPiece` and the `L9.1` identity `G_u = W_A^⊥`). See `README.md`
for the current "未证清单" and the remaining gaps.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. The marginal support and the marginal mass -/

/-- The **marginal support** of `ψ` on the cut `S`: the assignments on `S` that
occur as the restriction of a basis string with nonzero amplitude. -/
def marginalSupport {n : ℕ} (ψ : State n) (S : Finset (Fin n)) : Finset (↥S → Bool) :=
  (support ψ).image (restrictBits S)

/-- Membership in the marginal support. -/
lemma mem_marginalSupport {n : ℕ} {ψ : State n} {S : Finset (Fin n)} {a : ↥S → Bool} :
    a ∈ marginalSupport ψ S ↔ ∃ x : BitString n, ψ x ≠ 0 ∧ restrictBits S x = a := by
  rw [marginalSupport, Finset.mem_image]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, mem_support.mp hx, h⟩,
    fun ⟨x, hx, h⟩ => ⟨x, mem_support.mpr hx, h⟩⟩

/-- The restriction of an assignment on the cut `S` to its part `S ∩ A` inside the
block `A` (the `T`-side of `restrictAssign` in `ThreeBlock.lean`). -/
def cutPieceAssign {n : ℕ} (S A : Finset (Fin n)) (a : ↥S → Bool) : ↥(S ∩ A) → Bool :=
  restrictAssign Finset.inter_subset_left a

/-- The value of `cutPieceAssign` at a coordinate. -/
lemma cutPieceAssign_apply {n : ℕ} {S A : Finset (Fin n)} {a : ↥S → Bool}
    {q : ↥(S ∩ A)} :
    cutPieceAssign S A a q = a ⟨q.1, (Finset.mem_inter.mp q.2).1⟩ := rfl

/-- The **unnormalised marginal mass** of `ψ` on `S` at the assignment `a`: the sum
of `‖ψ x‖²` over the basis strings whose restriction to `S` is `a`. -/
def marginalMass {n : ℕ} (ψ : State n) (S : Finset (Fin n)) (a : ↥S → Bool) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : BitString n => restrictBits S x = a),
    Complex.normSq (ψ x)

/-! ## 2. Local factors on a block -/

/-- The support of a local factor `σ` on its block `A`. -/
def supportOn {n : ℕ} (A : Finset (Fin n)) (σ : (↥A → Bool) → ℂ) : Finset (↥A → Bool) :=
  Finset.univ.filter (fun y => σ y ≠ 0)

/-- Membership in the support of a local factor. -/
lemma mem_supportOn {n : ℕ} {A : Finset (Fin n)} {σ : (↥A → Bool) → ℂ}
    {y : ↥A → Bool} : y ∈ supportOn A σ ↔ σ y ≠ 0 := by
  simp [supportOn]

/-- The **marginal support of a local factor** on a subset `T ⊆ A` of its block:
the assignments on `T` that extend to a nonzero-amplitude assignment on `A`. -/
def marginalSupportOn {n : ℕ} (A : Finset (Fin n)) (σ : (↥A → Bool) → ℂ)
    (T : Finset (Fin n)) (hTA : T ⊆ A) : Finset (↥T → Bool) :=
  (supportOn A σ).image (fun y => fun q : ↥T => y ⟨q.1, hTA q.2⟩)

/-- Membership in the marginal support of a local factor. -/
lemma mem_marginalSupportOn {n : ℕ} {A : Finset (Fin n)} {σ : (↥A → Bool) → ℂ}
    {T : Finset (Fin n)} {hTA : T ⊆ A} {b : ↥T → Bool} :
    b ∈ marginalSupportOn A σ T hTA ↔
      ∃ y : ↥A → Bool, σ y ≠ 0 ∧ (fun q : ↥T => y ⟨q.1, hTA q.2⟩) = b := by
  rw [marginalSupportOn, Finset.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ => ⟨y, mem_supportOn.mp hy, h⟩,
    fun ⟨y, hy, h⟩ => ⟨y, mem_supportOn.mpr hy, h⟩⟩

/-- The **unnormalised marginal mass of a local factor** on a subset `T ⊆ A`: the
sum of `‖σ y‖²` over the assignments of `A` whose restriction to `T` is `b`. -/
def marginalMassOn {n : ℕ} (A : Finset (Fin n)) (σ : (↥A → Bool) → ℂ)
    (T : Finset (Fin n)) (hTA : T ⊆ A) (b : ↥T → Bool) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : ↥A → Bool =>
      (fun q : ↥T => y ⟨q.1, hTA q.2⟩) = b), Complex.normSq (σ y)

/-! ## 3. Assembling a register assignment from one assignment per block

A pairwise disjoint covering family of blocks gives a bijection between bit strings
of the register and one assignment per block. Both the support and the mass
factorization below are reindexings along this bijection. -/

/-- **Assembling a bit string from one assignment per block.** For a pairwise
disjoint family `P` and assignments `y A` on each block `A ∈ P`, there is one bit
string whose restriction to every block is `y A`. (Covering the register is not
needed for this direction; it is used when the assembled string is read back on
the cut, see `restrictBits_eq_of_forall_blockPiece`.) -/
lemma exists_bitString_of_blockAssign {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (y : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool)) :
    ∃ x : BitString n, ∀ A : ↥P, restrictBits (A : Finset (Fin n)) x = y A := by
  classical
  have h := exists_assign_of_pairwiseDisjoint (T := Finset.univ) P id
    (fun A _ => Finset.subset_univ _) hdisj
    (fun A => if h : A ∈ P then y ⟨A, h⟩ else fun _ => false)
  obtain ⟨a, ha⟩ := h
  refine ⟨fun q => a ⟨q, Finset.mem_univ q⟩, fun A => ?_⟩
  funext q
  have hA := ha (A : Finset (Fin n)) A.2
  rw [dite_eq_left A.2] at hA
  simpa [restrictBits] using congrFun hA q

/-- **Two bit strings with the same block restrictions are equal.** -/
lemma eq_of_blockAssign_eq {n : ℕ} {P : Finset (Finset (Fin n))}
    (hcover : P.biUnion id = Finset.univ) {x x' : BitString n}
    (h : ∀ A : ↥P, restrictBits (A : Finset (Fin n)) x = restrictBits (A : Finset (Fin n)) x') :
    x = x' := by
  classical
  funext q
  obtain ⟨A, hA, hqA⟩ :=
    Finset.mem_biUnion.mp (by rw [hcover]; exact Finset.mem_univ q)
  have hq := congrFun (h ⟨A, hA⟩) ⟨q, hqA⟩
  simpa [restrictBits] using hq

/-- A block restriction of `x` whose piece on `S ∩ A` is prescribed by `a`. -/
lemma restrictBits_block_eq_cutPieceAssign {n : ℕ} {S A : Finset (Fin n)}
    {x : BitString n} {a : ↥S → Bool} (hx : restrictBits S x = a) :
    (fun q : ↥(S ∩ A) => restrictBits A x ⟨q.1, Finset.inter_subset_right q.2⟩) =
      cutPieceAssign S A a := by
  funext q
  have h := congrFun hx ⟨q.1, (Finset.mem_inter.mp q.2).1⟩
  simpa [restrictBits, cutPieceAssign, restrictAssign] using h

/-- **Reading the restriction to `S` off the block restrictions.** If every block
restriction of `x` lies in the local fibre prescribed by the assignment `a` on
`S`, then the restriction of `x` to `S` is `a`. -/
lemma restrictBits_eq_of_forall_blockPiece {n : ℕ} {P : Finset (Finset (Fin n))}
    (hcover : P.biUnion id = Finset.univ) {S : Finset (Fin n)} {a : ↥S → Bool}
    {x : BitString n}
    (hx : ∀ A : ↥P, (fun q : ↥(S ∩ (A : Finset (Fin n))) =>
        restrictBits (A : Finset (Fin n)) x ⟨q.1, Finset.inter_subset_right q.2⟩) =
      cutPieceAssign S (A : Finset (Fin n)) a) :
    restrictBits S x = a := by
  classical
  funext q
  obtain ⟨A, hA, hqA⟩ :=
    Finset.mem_biUnion.mp (by rw [hcover]; exact Finset.mem_univ (q : Fin n))
  have h := congrFun (hx ⟨A, hA⟩) ⟨(q : Fin n), Finset.mem_inter.mpr ⟨q.2, hqA⟩⟩
  simpa [cutPieceAssign, restrictAssign, restrictBits] using h

/-! ## 4. The marginal distribution of a block product state factorizes -/

/-- The squared norm of a block product amplitude is the product of the squared
norms of the local amplitudes. -/
lemma normSq_blockProduct {n : ℕ} (P : Finset (Finset (Fin n)))
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ) (x : BitString n) :
    Complex.normSq (blockProduct P φ x) =
      ∏ A : ↥P, Complex.normSq (φ A (restrictBits (A : Finset (Fin n)) x)) := by
  rw [blockProduct_apply]
  exact map_prod Complex.normSq (fun A => φ A (restrictBits (A : Finset (Fin n)) x))
    Finset.univ

/-- **T9.1, support of the marginal: `A = ∏_j A_j`.** The marginal support of a
block product state on the cut `S` is the Cartesian product of the local marginal
supports: an assignment on `S` occurs exactly when each of its pieces on
`S ∩ A_j` occurs in the corresponding local factor.

This is the support-level form of `p_S = ⨂_j p_j`; it is the input of the
direct-sum decomposition of `W_A` and `G_u` below. -/
theorem mem_marginalSupport_blockProduct {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    {S : Finset (Fin n)} {a : ↥S → Bool} :
    a ∈ marginalSupport (blockProduct P φ) S ↔
      ∀ A : ↥P, cutPieceAssign S (A : Finset (Fin n)) a ∈
        marginalSupportOn (A : Finset (Fin n)) (φ A) (S ∩ (A : Finset (Fin n)))
          Finset.inter_subset_right := by
  classical
  constructor
  · intro hmem
    obtain ⟨x, hx, rfl⟩ := mem_marginalSupport.mp hmem
    have hprod : ∀ A : ↥P, φ A (restrictBits (A : Finset (Fin n)) x) ≠ 0 := by
      have h := hx
      rw [blockProduct_apply] at h
      exact fun A => (Finset.prod_ne_zero_iff.mp h) A (Finset.mem_univ A)
    intro A
    refine Finset.mem_image.mpr ⟨restrictBits (A : Finset (Fin n)) x, ?_, ?_⟩
    · exact mem_supportOn.mpr (hprod A)
    · rfl
  · intro h
    choose y hy using fun A : ↥P => mem_marginalSupportOn.mp (h A)
    obtain ⟨x, hx⟩ := exists_bitString_of_blockAssign hdisj y
    refine mem_marginalSupport.mpr ⟨x, ?_, ?_⟩
    · rw [blockProduct_apply]
      refine Finset.prod_ne_zero_iff.mpr (fun A _ => ?_)
      rw [hx A]
      exact (hy A).1
    · exact restrictBits_eq_of_forall_blockPiece hcover
        (fun A => by rw [hx A]; exact (hy A).2)

/-- **T9.1, the marginal mass: `p_S = ⨂_j p_j` in unnormalised form.** The
unnormalised marginal mass of a block product state on the cut `S` is the product
of the local marginal masses at the corresponding pieces. -/
theorem marginalMass_blockProduct {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    {S : Finset (Fin n)} (a : ↥S → Bool) :
    marginalMass (blockProduct P φ) S a =
      ∏ A : ↥P, marginalMassOn (A : Finset (Fin n)) (φ A)
        (S ∩ (A : Finset (Fin n))) Finset.inter_subset_right
        (cutPieceAssign S (A : Finset (Fin n)) a) := by
  classical
  -- the summand is the product of the local squared norms
  have hL : marginalMass (blockProduct P φ) S a =
      ∑ x ∈ Finset.univ.filter (fun x : BitString n => restrictBits S x = a),
        ∏ A : ↥P, Complex.normSq (φ A (restrictBits (A : Finset (Fin n)) x)) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact normSq_blockProduct P φ x
  rw [hL]
  simp only [marginalMassOn]
  -- the local fibres
  set t : (A : ↥P) → Finset (↥(A : Finset (Fin n)) → Bool) := fun A =>
    Finset.univ.filter (fun y : ↥(A : Finset (Fin n)) → Bool =>
      (fun q : ↥(S ∩ (A : Finset (Fin n))) => y ⟨q.1, Finset.inter_subset_right q.2⟩) =
        cutPieceAssign S (A : Finset (Fin n)) a) with ht
  -- reindex the global fibre as the product of the local fibres
  have hbij : (∑ x ∈ Finset.univ.filter (fun x : BitString n => restrictBits S x = a),
        ∏ A : ↥P, Complex.normSq (φ A (restrictBits (A : Finset (Fin n)) x))) =
      ∑ w ∈ Fintype.piFinset t, ∏ A : ↥P, Complex.normSq (φ A (w A)) := by
    refine Finset.sum_bij
      (fun x _ => fun A => restrictBits (A : Finset (Fin n)) x) ?_ ?_ ?_ ?_
    · -- the image lies in the product of the local fibres
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Fintype.mem_piFinset]
      intro A
      rw [ht]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact restrictBits_block_eq_cutPieceAssign hx
    · -- distinct bit strings have distinct block-restriction tuples
      intro x _ x' _ h
      exact eq_of_blockAssign_eq hcover (fun A => congrFun h A)
    · -- every tuple of local fibre elements comes from a bit string
      intro w hw
      rw [Fintype.mem_piFinset] at hw
      have hwA : ∀ A : ↥P,
          (fun q : ↥(S ∩ (A : Finset (Fin n))) =>
            w A ⟨q.1, Finset.inter_subset_right q.2⟩) =
          cutPieceAssign S (A : Finset (Fin n)) a := by
        intro A
        have h := hw A
        rw [ht] at h
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h
      obtain ⟨x, hx⟩ := exists_bitString_of_blockAssign hdisj w
      refine ⟨x, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact restrictBits_eq_of_forall_blockPiece hcover (fun A => by rw [hx A]; exact hwA A)
      · funext A
        exact hx A
    · intro x _
      rfl
  rw [hbij, ← Finset.prod_univ_sum t (fun A y => Complex.normSq (φ A y))]

/-! ## 5. The block projection and the direct sum `W_A = ⊕_j W_{A_j}`

For a block product state the support is the Cartesian product of the local
supports, so the difference span `W_A` (the `diffSpan` of `SupportStabilizer.lean`)
decomposes as the direct sum of the local difference spans. The statement is
phrased inside the ambient register: `blockPiece A d` keeps the coordinates of
`d` in the block `A`, and `blockSupportVec A σ` is the local support of the factor
`σ` read in the ambient register (zero outside `A`). Under the canonical
identification `↥A ≃ Fin A.card`, `blockSupportVec A σ` is `supportVec σ`, so the
theorem below is exactly

`d ∈ diffSpan (supportVec ψ) ↔ ∀ A ∈ P, blockPiece A d ∈ diffSpan (supportVec (φ A))`.

All blocks are assumed to have nonempty local support, which is automatic for a
nonzero block product state (`hne`); without it the statement fails, since a zero
local factor makes the global support empty while other blocks can still carry a
nonzero `blockPiece`. -/

/-- The **block projection** of a vector onto `A`: keep the coordinates in `A` and
set all others to zero. -/
def blockPiece {n : ℕ} (A : Finset (Fin n)) (d : F2Vec n) : F2Vec n :=
  fun i => if i ∈ A then d i else 0

@[simp] lemma blockPiece_apply {n : ℕ} {A : Finset (Fin n)} {d : F2Vec n}
    {i : Fin n} : blockPiece A d i = if i ∈ A then d i else 0 := rfl

lemma blockPiece_zero {n : ℕ} (A : Finset (Fin n)) :
    blockPiece A (0 : F2Vec n) = 0 := by
  classical
  funext i
  by_cases h : i ∈ A <;> simp [blockPiece, h]

lemma blockPiece_add {n : ℕ} (A : Finset (Fin n)) (d₁ d₂ : F2Vec n) :
    blockPiece A (d₁ + d₂) = blockPiece A d₁ + blockPiece A d₂ := by
  classical
  funext i
  by_cases h : i ∈ A <;> simp [blockPiece, h]

lemma blockPiece_sub {n : ℕ} (A : Finset (Fin n)) (d₁ d₂ : F2Vec n) :
    blockPiece A (d₁ - d₂) = blockPiece A d₁ - blockPiece A d₂ := by
  classical
  funext i
  by_cases h : i ∈ A <;> simp [blockPiece, h]

lemma blockPiece_smul {n : ℕ} (A : Finset (Fin n)) (c : ZMod 2) (d : F2Vec n) :
    blockPiece A (c • d) = c • blockPiece A d := by
  classical
  funext i
  by_cases h : i ∈ A <;> simp [blockPiece, h]

lemma blockPiece_idem {n : ℕ} (A : Finset (Fin n)) (d : F2Vec n) :
    blockPiece A (blockPiece A d) = blockPiece A d := by
  classical
  funext i
  by_cases h : i ∈ A <;> simp [blockPiece, h]

/-- **Summing the block projections recovers the vector.** For a pairwise disjoint
covering family `P`, `d` is the sum of its projections on the blocks. -/
lemma sum_blockPiece {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ) (d : F2Vec n) :
    ∑ A : ↥P, blockPiece (A : Finset (Fin n)) d = d := by
  classical
  funext i
  rw [Finset.sum_apply]
  obtain ⟨A₀, hA₀, hi⟩ :=
    Finset.mem_biUnion.mp (by rw [hcover]; exact Finset.mem_univ i)
  refine (Finset.sum_eq_single (⟨A₀, hA₀⟩ : ↥P) ?_ ?_).trans ?_
  · intro B _ hBA
    have hne : A₀ ≠ (B : Finset (Fin n)) := by
      intro h
      exact hBA (Subtype.ext h.symm)
    have hnot : i ∉ (B : Finset (Fin n)) := by
      intro hiB
      exact (Finset.disjoint_left.mp (hdisj A₀ hA₀ B B.2 hne)) hi hiB
    simp [blockPiece, hnot]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · have hi' : i ∈ A₀ := hi
    simp [blockPiece, hi']

/-- The embedding of a local assignment on the block `A` into the ambient
register: `false ↦ 0`, `true ↦ 1`, and `0` outside `A`. -/
def blockBitVec {n : ℕ} (A : Finset (Fin n)) (y : ↥A → Bool) : F2Vec n :=
  fun i => if h : i ∈ A then (if y ⟨i, h⟩ then 1 else 0) else 0

lemma blockPiece_blockBitVec {n : ℕ} (A : Finset (Fin n)) (y : ↥A → Bool) :
    blockPiece A (blockBitVec A y) = blockBitVec A y := by
  classical
  funext i
  by_cases h : i ∈ A <;> simp [blockPiece, blockBitVec, h]

/-- On a global bit string, the block embedding of the restriction to `A` is the
block projection of the embedded string. -/
lemma blockBitVec_restrictBits {n : ℕ} (A : Finset (Fin n)) (x : BitString n) :
    blockBitVec A (restrictBits A x) = blockPiece A (bitVec x) := by
  classical
  funext i
  by_cases h : i ∈ A
  · by_cases hx : x i <;> simp [blockBitVec, blockPiece, bitVec, restrictBits, h, hx]
  · simp [blockBitVec, blockPiece, h]

/-- **The block projection of a difference of basis vectors.** -/
lemma blockPiece_sub_bitVec {n : ℕ} (A : Finset (Fin n)) (x x' : BitString n) :
    blockPiece A (bitVec x - bitVec x') =
      blockBitVec A (restrictBits A x) - blockBitVec A (restrictBits A x') := by
  rw [blockPiece_sub, blockBitVec_restrictBits, blockBitVec_restrictBits]

/-- The support of a local factor on its block, read in the ambient register.
Under the canonical identification `↥A ≃ Fin A.card` this is `supportVec` of the
local factor `σ`. -/
def blockSupportVec {n : ℕ} (A : Finset (Fin n)) (σ : (↥A → Bool) → ℂ) :
    Finset (F2Vec n) :=
  (supportOn A σ).image (blockBitVec A)

lemma mem_blockSupportVec {n : ℕ} {A : Finset (Fin n)} {σ : (↥A → Bool) → ℂ}
    {p : F2Vec n} :
    p ∈ blockSupportVec A σ ↔ ∃ y : ↥A → Bool, σ y ≠ 0 ∧ blockBitVec A y = p := by
  rw [blockSupportVec, Finset.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ => ⟨y, mem_supportOn.mp hy, h⟩,
    fun ⟨y, hy, h⟩ => ⟨y, mem_supportOn.mpr hy, h⟩⟩

/-- Membership in the support of a block product: the amplitude is nonzero exactly
when every local factor is nonzero at the corresponding restriction. -/
lemma blockProduct_ne_zero_iff {n : ℕ} {P : Finset (Finset (Fin n))}
    {φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ} {x : BitString n} :
    blockProduct P φ x ≠ 0 ↔
      ∀ A : ↥P, φ A (restrictBits (A : Finset (Fin n)) x) ≠ 0 := by
  rw [blockProduct_apply, Finset.prod_ne_zero_iff]
  simp

/-- The support of a block product, read through the basis embedding. -/
lemma mem_supportVec_blockProduct {n : ℕ} {P : Finset (Finset (Fin n))}
    {φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ} {p : F2Vec n} :
    p ∈ supportVec (blockProduct P φ) ↔
      ∃ x : BitString n, bitVec x = p ∧
        ∀ A : ↥P, φ A (restrictBits (A : Finset (Fin n)) x) ≠ 0 := by
  rw [mem_supportVec]
  exact ⟨fun ⟨x, hbit, hx⟩ => ⟨x, hbit, blockProduct_ne_zero_iff.mp hx⟩,
    fun ⟨x, hbit, hx⟩ => ⟨x, hbit, blockProduct_ne_zero_iff.mpr hx⟩⟩

/-- A local assignment that survives in the local support of its block, embedded
in the ambient register, is a member of `blockSupportVec`. -/
lemma blockBitVec_restrictBits_mem_blockSupportVec {n : ℕ}
    {P : Finset (Finset (Fin n))}
    {φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ} {x : BitString n}
    (hx : ∀ A : ↥P, φ A (restrictBits (A : Finset (Fin n)) x) ≠ 0)
    (A : ↥P) :
    blockBitVec (A : Finset (Fin n)) (restrictBits (A : Finset (Fin n)) x) ∈
      blockSupportVec (A : Finset (Fin n)) (φ A) :=
  Finset.mem_image.mpr
    ⟨_, mem_supportOn.mpr (hx A), rfl⟩

/-- **The direct sum `⊕_j W_{A_j}` read inside the ambient register.** A vector
belongs to it when its projection on every block lies in the local difference
span. -/
def blockwiseDiffSpan {n : ℕ} (P : Finset (Finset (Fin n)))
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ) :
    Submodule (ZMod 2) (F2Vec n) where
  carrier := {d | ∀ A : ↥P, blockPiece (A : Finset (Fin n)) d ∈
    diffSpan (blockSupportVec (A : Finset (Fin n)) (φ A))}
  zero_mem' := by
    intro A
    rw [blockPiece_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    intro d₁ d₂ h₁ h₂ A
    rw [blockPiece_add]
    exact Submodule.add_mem _ (h₁ A) (h₂ A)
  smul_mem' := by
    intro c d hd A
    rw [blockPiece_smul]
    exact Submodule.smul_mem _ c (hd A)

@[simp] lemma mem_blockwiseDiffSpan {n : ℕ} {P : Finset (Finset (Fin n))}
    {φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ} {d : F2Vec n} :
    d ∈ blockwiseDiffSpan P φ ↔
      ∀ A : ↥P, blockPiece (A : Finset (Fin n)) d ∈
        diffSpan (blockSupportVec (A : Finset (Fin n)) (φ A)) :=
  Iff.rfl

/-- **`W_A ⊆ ⊕_j W_{A_j}`.** Every difference of two supported strings projects,
on each block, to a difference of two local supported strings. -/
lemma diffSpan_supportVec_le_blockwiseDiffSpan {n : ℕ} {P : Finset (Finset (Fin n))}
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ) :
    diffSpan (supportVec (blockProduct P φ)) ≤ blockwiseDiffSpan P φ := by
  classical
  rw [diffSpan, Submodule.span_le]
  rintro v ⟨p, hp, q, hq, rfl⟩
  obtain ⟨x, rfl, hx⟩ := mem_supportVec_blockProduct.mp hp
  obtain ⟨x', rfl, hx'⟩ := mem_supportVec_blockProduct.mp hq
  intro A
  rw [blockPiece_sub_bitVec, diffSpan]
  have hmem : blockBitVec (A : Finset (Fin n)) (restrictBits (A : Finset (Fin n)) x) -
      blockBitVec (A : Finset (Fin n)) (restrictBits (A : Finset (Fin n)) x') ∈
      pairDiffs (blockSupportVec (A : Finset (Fin n)) (φ A)) :=
    ⟨_, blockBitVec_restrictBits_mem_blockSupportVec hx A, _,
      blockBitVec_restrictBits_mem_blockSupportVec hx' A, rfl⟩
  exact Submodule.mem_span_of_mem (R := ZMod 2) hmem

/-- Overwrite a global bit string by a local assignment on the block `A`, keeping
the string outside `A`. -/
def fillBlock {n : ℕ} (A : Finset (Fin n)) (x : BitString n) (y : ↥A → Bool) :
    BitString n :=
  fun i => if h : i ∈ A then y ⟨i, h⟩ else x i

lemma restrictBits_fillBlock_self {n : ℕ} {A : Finset (Fin n)} {x : BitString n}
    {y : ↥A → Bool} : restrictBits A (fillBlock A x y) = y := by
  funext q
  simp [restrictBits, fillBlock, q.2]

lemma restrictBits_fillBlock_of_disjoint {n : ℕ} {A B : Finset (Fin n)}
    (hAB : Disjoint A B) {x : BitString n} {y : ↥A → Bool} :
    restrictBits B (fillBlock A x y) = restrictBits B x := by
  funext q
  have hqA : (q.1 : Fin n) ∉ A :=
    fun hmem => Finset.disjoint_left.mp hAB hmem q.2
  simp [restrictBits, fillBlock, hqA]

/-- **`⊕_j W_{A_j} ⊆ W_A`.** Each local difference span embeds into the difference
span of the full product support, provided every block has nonempty local support
(so that the other blocks can be filled by a supported assignment). -/
lemma diffSpan_blockSupportVec_le {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (hne : ∀ A : ↥P, (supportOn (A : Finset (Fin n)) (φ A)).Nonempty)
    (A : ↥P) :
    diffSpan (blockSupportVec (A : Finset (Fin n)) (φ A)) ≤
      diffSpan (supportVec (blockProduct P φ)) := by
  classical
  -- a supported assignment on every block, used as the common filler
  choose w hw using hne
  have hwne : ∀ B : ↥P, φ B (w B) ≠ 0 := fun B => mem_supportOn.mp (hw B)
  obtain ⟨xw, hxw⟩ := exists_bitString_of_blockAssign hdisj w
  rw [diffSpan, Submodule.span_le]
  rintro v ⟨p, hp, q, hq, rfl⟩
  obtain ⟨y, hy, rfl⟩ := mem_blockSupportVec.mp hp
  obtain ⟨z, hz, rfl⟩ := mem_blockSupportVec.mp hq
  -- extend `y` and `z` to global strings, keeping the same filler elsewhere
  set x : BitString n := fillBlock (A : Finset (Fin n)) xw y with hxdef
  set x' : BitString n := fillBlock (A : Finset (Fin n)) xw z with hx'def
  have hxA : restrictBits (A : Finset (Fin n)) x = y :=
    restrictBits_fillBlock_self
  have hxA' : restrictBits (A : Finset (Fin n)) x' = z :=
    restrictBits_fillBlock_self
  have hxB : ∀ B : ↥P, B ≠ A →
      restrictBits (B : Finset (Fin n)) x = w B := by
    intro B hBA
    rw [hxdef, restrictBits_fillBlock_of_disjoint]
    · exact hxw B
    · exact (hdisj (B : Finset (Fin n)) B.2 (A : Finset (Fin n)) A.2
        (fun h => hBA (Subtype.ext h))).symm
  have hxB' : ∀ B : ↥P, B ≠ A →
      restrictBits (B : Finset (Fin n)) x' = w B := by
    intro B hBA
    rw [hx'def, restrictBits_fillBlock_of_disjoint]
    · exact hxw B
    · exact (hdisj (B : Finset (Fin n)) B.2 (A : Finset (Fin n)) A.2
        (fun h => hBA (Subtype.ext h))).symm
  have hxne : blockProduct P φ x ≠ 0 := by
    rw [blockProduct_ne_zero_iff]
    intro B
    by_cases hBA : B = A
    · subst hBA
      rw [hxA]
      exact hy
    · rw [hxB B hBA]
      exact hwne B
  have hxne' : blockProduct P φ x' ≠ 0 := by
    rw [blockProduct_ne_zero_iff]
    intro B
    by_cases hBA : B = A
    · subst hBA
      rw [hxA']
      exact hz
    · rw [hxB' B hBA]
      exact hwne B
  -- the two global strings differ only inside the block `A`
  have hdiff : bitVec x - bitVec x' =
      blockBitVec (A : Finset (Fin n)) y - blockBitVec (A : Finset (Fin n)) z := by
    funext i
    by_cases hi : i ∈ (A : Finset (Fin n))
    · have hxi : x i = y ⟨i, hi⟩ := by
        have := congrFun hxA ⟨i, hi⟩
        simpa [restrictBits] using this
      have hxi' : x' i = z ⟨i, hi⟩ := by
        have := congrFun hxA' ⟨i, hi⟩
        simpa [restrictBits] using this
      simp [bitVec, blockBitVec, hi, hxi, hxi']
    · obtain ⟨B, hB, hiB⟩ :=
        Finset.mem_biUnion.mp (by rw [hcover]; exact Finset.mem_univ i)
      have hBA : B ≠ (A : Finset (Fin n)) := by
        intro h
        subst h
        exact hi hiB
      have hBsub : (⟨B, hB⟩ : ↥P) ≠ A := fun h => hBA (congrArg Subtype.val h)
      have hxi : x i = x' i := by
        have h1 := congrFun (hxB ⟨B, hB⟩ hBsub) ⟨i, hiB⟩
        have h2 := congrFun (hxB' ⟨B, hB⟩ hBsub) ⟨i, hiB⟩
        simpa [restrictBits] using h1.trans h2.symm
      simp [bitVec, blockBitVec, hi, hxi]
  rw [diffSpan, ← hdiff]
  have hmem : bitVec x - bitVec x' ∈
      pairDiffs (supportVec (blockProduct P φ)) :=
    ⟨bitVec x, mem_supportVec.mpr ⟨x, rfl, hxne⟩, bitVec x',
      mem_supportVec.mpr ⟨x', rfl, hxne'⟩, rfl⟩
  exact Submodule.mem_span_of_mem (R := ZMod 2) hmem

/-- **T9.1, `W_A = ⊕_j W_{A_j}`.** The difference span of the support of a block
product state is the direct sum of the local difference spans. In ambient-register
form: `d` lies in `W_A` exactly when its projection on every block lies in the
corresponding local `W_{A_j}`.

The hypothesis `hne` (nonempty local support on every block) is needed for the
reverse direction; it holds automatically for a nonzero block product state
(`supportOn_nonempty_of_blockProduct_ne_zero`). -/
theorem mem_diffSpan_blockProduct_iff {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (hne : ∀ A : ↥P, (supportOn (A : Finset (Fin n)) (φ A)).Nonempty)
    (d : F2Vec n) :
    d ∈ diffSpan (supportVec (blockProduct P φ)) ↔
      ∀ A : ↥P, blockPiece (A : Finset (Fin n)) d ∈
        diffSpan (blockSupportVec (A : Finset (Fin n)) (φ A)) := by
  constructor
  · intro hd
    exact diffSpan_supportVec_le_blockwiseDiffSpan φ hd
  · intro hd
    have hsum : ∑ A : ↥P, blockPiece (A : Finset (Fin n)) d = d :=
      sum_blockPiece hdisj hcover d
    rw [← hsum]
    refine Submodule.sum_mem _ (fun A _ => ?_)
    exact diffSpan_blockSupportVec_le hdisj hcover φ hne A (hd A)

/-! ## 6. The `Z`-stabilizer group: `G_u = ⊕_j G_{A_j}`

`G_u` is the orthogonal complement `W_A^⊥` of the difference span
(`SupportStabilizer.zStabilizerSet_eq_orth_diffSpan`), so the direct sum
`W_A = ⊕_j W_{A_j}` passes to `G_u` as soon as the `𝔽₂` dot product splits over
the blocks. This section proves that splitting and derives the blockwise
membership `d ∈ G_u ↔ ∀ A, blockPiece A d ∈ G_{A_j}`.

The local group `G_{A_j}` of the factor `φ A` is stated in the ambient register,
as the orthogonal complement `blockStabilizer A (φ A)` of the local difference
span `diffSpan (blockSupportVec A (φ A))`; under the canonical identification
`↥A ≃ Fin A.card` this is `zStabilizerSet (φ A)` (see `README.md`, 阶段 2bl
未证清单第 1 条, for the missing explicit `LinearEquiv`). -/

/-- **The dot product against a vector supported on `A` only sees the part of `d`
inside `A`.** -/
lemma dot_blockPiece_blockPiece {n : ℕ} (A : Finset (Fin n)) (d w : F2Vec n) :
    dot (blockPiece A d) (blockPiece A w) = dot d (blockPiece A w) := by
  classical
  rw [dot, dot]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : i ∈ A <;> simp [blockPiece, h]

/-- **The dot product is additive in its second argument over a finite sum.** -/
lemma dot_sum_right {n : ℕ} {ι : Type*} [Fintype ι] (d : F2Vec n)
    (f : ι → F2Vec n) :
    dot d (∑ i, f i) = ∑ i, dot d (f i) := by
  classical
  simp only [dot, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- **T9.1, the dot product splits over the blocks.**
`d · w = ∑_j (d|_{A_j}) · (w|_{A_j})`; the sum may be taken over the block family
`P` because each block projection is supported on its own block. -/
theorem dot_eq_sum_blockPiece {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ) (d w : F2Vec n) :
    dot d w = ∑ A : ↥P, dot (blockPiece (A : Finset (Fin n)) d)
      (blockPiece (A : Finset (Fin n)) w) := by
  classical
  conv_lhs => rw [← sum_blockPiece hdisj hcover w]
  rw [dot_sum_right]
  exact Finset.sum_congr rfl
    (fun A _ => (dot_blockPiece_blockPiece (A : Finset (Fin n)) d w).symm)

/-- **A vector in the local difference span `W_{A_j}` is supported on `A`.**
Difference vectors of a support inside `A` stay inside `A`, so projecting a
member of `diffSpan (blockSupportVec A σ)` on `A` changes nothing. -/
lemma blockPiece_eq_self_of_mem_diffSpan_blockSupportVec {n : ℕ}
    (A : Finset (Fin n)) (σ : (↥A → Bool) → ℂ) {v : F2Vec n}
    (hv : v ∈ diffSpan (blockSupportVec A σ)) : blockPiece A v = v := by
  classical
  refine Submodule.span_induction (p := fun v _ => blockPiece A v = v) ?_ ?_ ?_ ?_ hv
  · rintro v ⟨p, hp, q, hq, rfl⟩
    have hp' : blockPiece A p = p := by
      obtain ⟨y, hy, rfl⟩ := mem_blockSupportVec.mp hp
      exact blockPiece_blockBitVec A y
    have hq' : blockPiece A q = q := by
      obtain ⟨y, hy, rfl⟩ := mem_blockSupportVec.mp hq
      exact blockPiece_blockBitVec A y
    rw [blockPiece_sub, hp', hq']
  · exact blockPiece_zero A
  · intro x y _ _ hx hy
    rw [blockPiece_add, hx, hy]
  · intro c x _ hx
    rw [blockPiece_smul, hx]

/-- The `Z`-stabilizer group `G_{A_j} = W_{A_j}^⊥` of the local factor `σ` on the
block `A`, read in the ambient register: the orthogonal complement of the local
difference span `diffSpan (blockSupportVec A σ)`. -/
def blockStabilizer {n : ℕ} (A : Finset (Fin n))
    (σ : (↥A → Bool) → ℂ) : Submodule (ZMod 2) (F2Vec n) :=
  orth (diffSpan (blockSupportVec A σ))

/-- The local stabilizer group as a set of ambient vectors. -/
def blockZStabilizerSet {n : ℕ} (A : Finset (Fin n))
    (σ : (↥A → Bool) → ℂ) : Set (F2Vec n) :=
  (blockStabilizer A σ : Set (F2Vec n))

@[simp] lemma mem_blockStabilizer {n : ℕ} {A : Finset (Fin n)}
    {σ : (↥A → Bool) → ℂ} {d : F2Vec n} :
    d ∈ blockStabilizer A σ ↔
      ∀ w ∈ diffSpan (blockSupportVec A σ), dot d w = 0 :=
  Iff.rfl

lemma mem_blockZStabilizerSet {n : ℕ} {A : Finset (Fin n)}
    {σ : (↥A → Bool) → ℂ} {d : F2Vec n} :
    d ∈ blockZStabilizerSet A σ ↔
      ∀ w ∈ diffSpan (blockSupportVec A σ), dot d w = 0 :=
  Iff.rfl

/-- Membership in the local stabilizer group only depends on the block projection:
coordinates outside `A` cannot be seen by `W_{A_j}`. -/
lemma blockPiece_mem_blockZStabilizerSet_iff {n : ℕ} {A : Finset (Fin n)}
    {σ : (↥A → Bool) → ℂ} {d : F2Vec n} :
    blockPiece A d ∈ blockZStabilizerSet A σ ↔ d ∈ blockZStabilizerSet A σ := by
  constructor
  · intro h w hw
    have hw' : blockPiece A w = w :=
      blockPiece_eq_self_of_mem_diffSpan_blockSupportVec A σ hw
    calc dot d w = dot d (blockPiece A w) := by rw [hw']
      _ = dot (blockPiece A d) (blockPiece A w) :=
        (dot_blockPiece_blockPiece A d w).symm
      _ = dot (blockPiece A d) w := by rw [hw']
      _ = 0 := h w hw
  · intro h w hw
    have hw' : blockPiece A w = w :=
      blockPiece_eq_self_of_mem_diffSpan_blockSupportVec A σ hw
    rw [← hw', dot_blockPiece_blockPiece, hw']
    exact h w hw

/-- **`⊕_j G_{A_j}` read inside the ambient register.** A vector belongs to it
when its projection on every block lies in the local stabilizer group. -/
def blockwiseStabilizer {n : ℕ} (P : Finset (Finset (Fin n)))
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ) :
    Submodule (ZMod 2) (F2Vec n) where
  carrier := {d | ∀ A : ↥P, blockPiece (A : Finset (Fin n)) d ∈
    blockStabilizer (A : Finset (Fin n)) (φ A)}
  zero_mem' := by
    intro A
    rw [blockPiece_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    intro d₁ d₂ h₁ h₂ A
    rw [blockPiece_add]
    exact Submodule.add_mem _ (h₁ A) (h₂ A)
  smul_mem' := by
    intro c d hd A
    rw [blockPiece_smul]
    exact Submodule.smul_mem _ c (hd A)

@[simp] lemma mem_blockwiseStabilizer {n : ℕ} {P : Finset (Finset (Fin n))}
    {φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ} {d : F2Vec n} :
    d ∈ blockwiseStabilizer P φ ↔
      ∀ A : ↥P, blockPiece (A : Finset (Fin n)) d ∈
        blockStabilizer (A : Finset (Fin n)) (φ A) :=
  Iff.rfl

/-- **T9.1, `G_u ⊆ ⊕_j G_{A_j}`.** A global stabilizer restricts to a local
stabilizer on every block: the local difference span embeds in the global one
(`diffSpan_blockSupportVec_le`), and the dot product only sees the block part. -/
lemma orth_diffSpan_blockProduct_le_blockwiseStabilizer {n : ℕ}
    {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (hne : ∀ A : ↥P, (supportOn (A : Finset (Fin n)) (φ A)).Nonempty) :
    orth (diffSpan (supportVec (blockProduct P φ))) ≤ blockwiseStabilizer P φ := by
  classical
  intro d hd
  rw [mem_blockwiseStabilizer]
  intro A
  rw [mem_blockStabilizer]
  intro v hv
  have hvV : v ∈ diffSpan (supportVec (blockProduct P φ)) :=
    diffSpan_blockSupportVec_le hdisj hcover φ hne A hv
  have hv' : blockPiece (A : Finset (Fin n)) v = v :=
    blockPiece_eq_self_of_mem_diffSpan_blockSupportVec (A : Finset (Fin n)) (φ A) hv
  calc dot (blockPiece (A : Finset (Fin n)) d) v
      = dot (blockPiece (A : Finset (Fin n)) d) (blockPiece (A : Finset (Fin n)) v) := by
        rw [hv']
    _ = dot d (blockPiece (A : Finset (Fin n)) v) := dot_blockPiece_blockPiece _ d v
    _ = dot d v := by rw [hv']
    _ = 0 := hd v hvV

/-- **T9.1, `⊕_j G_{A_j} ⊆ G_u`.** Conversely, blockwise stabilizing vectors
stabilize the block product: write `w = ∑_j w|_{A_j}` and use the block
decomposition of the dot product. -/
lemma blockwiseStabilizer_le_orth_diffSpan_blockProduct {n : ℕ}
    {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (hne : ∀ A : ↥P, (supportOn (A : Finset (Fin n)) (φ A)).Nonempty) :
    blockwiseStabilizer P φ ≤ orth (diffSpan (supportVec (blockProduct P φ))) := by
  classical
  intro d hd
  rw [mem_orth]
  intro w hw
  have hblocks : ∀ A : ↥P, blockPiece (A : Finset (Fin n)) w ∈
      diffSpan (blockSupportVec (A : Finset (Fin n)) (φ A)) :=
    (mem_diffSpan_blockProduct_iff hdisj hcover φ hne w).mp hw
  have hdw : ∀ A : ↥P, dot d (blockPiece (A : Finset (Fin n)) w) = 0 := by
    intro A
    rw [← dot_blockPiece_blockPiece]
    exact (mem_blockStabilizer.mp ((mem_blockwiseStabilizer.mp hd) A))
      (blockPiece (A : Finset (Fin n)) w) (hblocks A)
  conv_lhs => rw [← sum_blockPiece hdisj hcover w]
  rw [dot_sum_right]
  exact Finset.sum_eq_zero (fun A _ => hdw A)

/-- **T9.1, `G_u = ⊕_j G_{A_j}` as submodules.** The stabilizer group of a block
product state is the blockwise direct sum of the local stabilizer groups. -/
theorem orth_diffSpan_blockProduct_eq_blockwiseStabilizer {n : ℕ}
    {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (hne : ∀ A : ↥P, (supportOn (A : Finset (Fin n)) (φ A)).Nonempty) :
    orth (diffSpan (supportVec (blockProduct P φ))) = blockwiseStabilizer P φ :=
  le_antisymm (orth_diffSpan_blockProduct_le_blockwiseStabilizer hdisj hcover φ hne)
    (blockwiseStabilizer_le_orth_diffSpan_blockProduct hdisj hcover φ hne)

/-- **T9.1, `G_u = ⊕_j G_{A_j}` in membership form.** A vector stabilizes the
block product state exactly when its projection on every block stabilizes the
corresponding local factor. -/
theorem mem_zStabilizerSet_blockProduct_iff {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (hne : ∀ A : ↥P, (supportOn (A : Finset (Fin n)) (φ A)).Nonempty)
    (d : F2Vec n) :
    ZStabilizes d (blockProduct P φ) ↔
      ∀ A : ↥P, blockPiece (A : Finset (Fin n)) d ∈
        blockZStabilizerSet (A : Finset (Fin n)) (φ A) := by
  rw [zStabilizes_iff_mem_orth_diffSpan,
    orth_diffSpan_blockProduct_eq_blockwiseStabilizer hdisj hcover φ hne,
    mem_blockwiseStabilizer]
  rfl

/-- **`G_u = ⊕_j G_{A_j}` as sets.** Same statement as
`orth_diffSpan_blockProduct_eq_blockwiseStabilizer`, written with the set of
stabilizing vectors. -/
theorem zStabilizerSet_blockProduct_eq {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (hne : ∀ A : ↥P, (supportOn (A : Finset (Fin n)) (φ A)).Nonempty) :
    {d : F2Vec n | ZStabilizes d (blockProduct P φ)} =
      (blockwiseStabilizer P φ : Set (F2Vec n)) := by
  ext d
  rw [Set.mem_ofPred_eq, mem_zStabilizerSet_blockProduct_iff hdisj hcover φ hne d]
  rfl

/-- **`hne` is automatic for a nonzero block product state.** If
`blockProduct P φ ≠ 0`, every local factor has nonempty support, so the hypothesis
`hne` of the direct-sum statements needs no separate verification. -/
lemma supportOn_nonempty_of_blockProduct_ne_zero {n : ℕ}
    {P : Finset (Finset (Fin n))}
    {φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ}
    (hψ : blockProduct P φ ≠ 0) :
    ∀ A : ↥P, (supportOn (A : Finset (Fin n)) (φ A)).Nonempty := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : BitString n, blockProduct P φ x ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hψ (funext h)
  intro A
  exact ⟨restrictBits (A : Finset (Fin n)) x,
    mem_supportOn.mpr ((blockProduct_ne_zero_iff.mp hx) A)⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
