/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P40-1, the three-column block of the depth-3 `H,V,H` strip has rank one

Source: `DELTA2D5-P40.md`, §1 (objects), theorem P40-1 and corollary P40-1b of §2.3.

**The instance.** A `2 × W` strip; every column `w` carries four one-qubit layers `L0 … L3`, written as
unitary matrices `A, B, C, Dv` on the column's two qubits (`ColGates`; in the circuit each is a tensor
product of two one-qubit gates; any unitary on the two qubits is allowed, which contains the family,
and only unitarity is used). The circuit order is
`L0 → (CZ H₀, L1) → (CZ V, L2) → (CZ H₁, L3)`, with the horizontal `CZ` layer `H₀` on the boundaries
`w — w+1` of even `w`, the vertical `CZ` layer `V` inside each column, and `H₁` on the boundaries of odd
`w`. The input is `|00⟩` per column.

**Column tensors (an exact MPS with bond `4`).** The bond on the left of column `w` carries the bits of
column `w − 1` on which the horizontal layer crossing that boundary acts: the bits after `L0` when `w` is
odd (`H₀`), the bits after `L2` when `w` is even (`H₁`). So an odd column is `tensorOdd`, an even column
`tensorEven`; `transferOf` is the transfer matrix of §1,
`E (l₁,l₂) (r₁,r₂) = ∑ x, M l₁ x r₁ * conj (M l₂ x r₂)`.

**What is proved.**

*Structure.* `transferOf_odd`: the transfer matrix of an odd column is diagonal in its right index
(`GG g l₁ r * conj (GG g l₂ r)`) because the last layer is unitary. `transferOf_even`: the transfer
matrix of an even column is `|A 0 r₁⟩⟨A 0 r₂| · KK`, where `KK` contracts the composite `L1, V, L2`;
`KK_self`: `KK` with equal left indices is the identity matrix.

*The tensors are the circuit.* `circuitAmplitude` is the amplitude of the circuit by histories: in every
column a history `(a, b, r)` through `L0, L1, V, L2, L3`, with the horizontal `CZ` signs against the bits
handed over by the neighbour (`H₀` on the bits after `L0` at even boundaries, `H₁` on the bits after
`L2` at odd boundaries), summed over all histories. `mpsAmplitude` is the contraction of the MPS made of
the column tensors (left bond `0`, right bond summed). `mpsAmplitude_eq_circuitAmplitude`: the two are
equal, for every strip. The proof (`mpsGo_eq_circuitGo`) is one induction over the columns: at each
column the factor of the history sum is the tensor with its inner sums written out.

*The theorem.* `blockOdd_eq`, `blockEven_eq`: the product of three consecutive transfer matrices is an
outer product `vecMulVec a b` of two nonzero vectors (odd–even–odd and even–odd–even starts). Hence
`rank_blockOdd`, `rank_blockEven`, and `rank_block`: for every strip, every `W` and every column
position `c` with `c + 2 < W`, the block `E_c E_{c+1} E_{c+2}` has rank exactly `1`.
`rank_block_gauge`: the rank is unchanged under invertible transformations of the two outer bonds
(the source's `P ↦ L P R`), so the statement holds in every bond gauge.

*Corollary P40-1b.* `block_eigenvalue`: there is one number `ν` such that every nonzero eigenvalue of
the block equals `ν`, whatever the eigenvector — at most one nonzero eigenvalue.

*How it differs from the source's proof.* No MPS correlation identity and no spanning argument: the rank
is computed directly from the structure of the two kinds of columns. This also covers degenerate
instances (for which the source's spanning argument needs a smaller bond).

**Not formalised** (outside the statement of the item):

* the ordering of the eigenvalues behind the symbol `λ₂` of corollary P40-1b (stated as "at most one
  nonzero eigenvalue");
* the remark of corollary P40-1b that in a right-canonical gauge every column channel is unital and
  `P · vec 1 = vec 1`: that gauge is not constructed here (the outer product `P = a bᵀ` is proved for
  the vectors `a`, `b` of the explicit gauge);
* the identity of `circuitAmplitude` with the gate model `State`/`applyGates` of the repository: that
  model has no gate for a general unitary on two qubits, and the amplitude is defined by histories
  (matrix elements of the layers and `CZ` signs), which is the amplitude of the circuit.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ThreeColumnBlockRankOne

open scoped _root_.Matrix BigOperators ComplexConjugate

noncomputable section

/-! ### Signs -/

/-- A bit. -/
abbrev Bit := Fin 2

/-- The two bits of a column of the two-row strip: row `0` and row `1`. -/
abbrev Cfg := Bit × Bit

/-- The index of the bond operator space of a cut: a pair of bond configurations. -/
abbrev OpIdx := Cfg × Cfg

/-- `(-1)^k`. -/
def sgnPow (k : ℕ) : ℂ := if k % 2 = 0 then 1 else -1

lemma sgnPow_zero : sgnPow 0 = 1 := rfl

lemma sgnPow_add (m n : ℕ) : sgnPow (m + n) = sgnPow m * sgnPow n := by
  by_cases hm : m % 2 = 0
  · by_cases hn : n % 2 = 0
    · have hm' : m % 2 = 0 := hm
      have hn' : n % 2 = 0 := hn
      simp [sgnPow, hm', hn', Nat.add_mod]
    · have hm' : m % 2 = 0 := hm
      have hn' : n % 2 = 1 := by omega
      simp [sgnPow, hm', hn', Nat.add_mod]
  · by_cases hn : n % 2 = 0
    · have hm' : m % 2 = 1 := by omega
      have hn' : n % 2 = 0 := hn
      simp [sgnPow, hm', hn', Nat.add_mod]
    · have hm' : m % 2 = 1 := by omega
      have hn' : n % 2 = 1 := by omega
      simp [sgnPow, hm', hn', Nat.add_mod]

lemma sgnPow_mul_self (k : ℕ) : sgnPow k * sgnPow k = 1 := by
  rw [← sgnPow_add]
  have h : k + k = 2 * k := by ring
  rw [h]
  simp [sgnPow, Nat.mul_mod_right]

lemma sgnPow_ne_zero (k : ℕ) : sgnPow k ≠ 0 := by
  unfold sgnPow
  split
  · norm_num
  · norm_num

/-- The exponent of the `CZ` sign between two configurations that face each other across a column
boundary: the number of pairs of bits that are both `1`. -/
def dot (l a : Cfg) : ℕ := l.1.val * a.1.val + l.2.val * a.2.val

/-- The `CZ` sign between two configurations that face each other across a column boundary. -/
def cz (l a : Cfg) : ℂ := sgnPow (dot l a)

/-- The vertical `CZ` sign inside a column. -/
def czv (b : Cfg) : ℂ := sgnPow (b.1.val * b.2.val)

lemma conj_cz (l a : Cfg) : conj (cz l a) = cz l a := by
  unfold cz sgnPow
  split
  · simp
  · simp

lemma conj_czv (b : Cfg) : conj (czv b) = czv b := by
  unfold czv sgnPow
  split
  · simp
  · simp

lemma cz_mul_self (l a : Cfg) : cz l a * cz l a = 1 := sgnPow_mul_self (dot l a)

lemma czv_mul_self (b : Cfg) : czv b * czv b = 1 := sgnPow_mul_self (b.1.val * b.2.val)

/-! ### The columns of the strip -/

/-- The four one-qubit layers `L0 … L3` of a column, as matrices on the column's two qubits, written as
functions on pairs of configurations (rows: input, columns: output). In the circuit each is a tensor
product of two one-qubit gates; only unitarity is used. The two unitarity identities are stated entrywise:
orthonormal columns (`hA`) and orthonormal rows (`hA'`). -/
structure ColGates : Type where
  /-- the layer `L0`, acting on the input `|00⟩` -/
  A : Cfg → Cfg → ℂ
  /-- the layer `L1`, after the first horizontal `CZ` layer -/
  B : Cfg → Cfg → ℂ
  /-- the layer `L2`, after the vertical `CZ` layer -/
  C : Cfg → Cfg → ℂ
  /-- the layer `L3`, after the second horizontal `CZ` layer -/
  Dv : Cfg → Cfg → ℂ
  hA : ∀ a b, ∑ x, conj (A x a) * A x b = if a = b then 1 else 0
  hA' : ∀ a b, ∑ x, A a x * conj (A b x) = if a = b then 1 else 0
  hB : ∀ a b, ∑ x, conj (B x a) * B x b = if a = b then 1 else 0
  hB' : ∀ a b, ∑ x, B a x * conj (B b x) = if a = b then 1 else 0
  hC : ∀ a b, ∑ x, conj (C x a) * C x b = if a = b then 1 else 0
  hC' : ∀ a b, ∑ x, C a x * conj (C b x) = if a = b then 1 else 0
  hD : ∀ a b, ∑ x, conj (Dv x a) * Dv x b = if a = b then 1 else 0
  hD' : ∀ a b, ∑ x, Dv a x * conj (Dv b x) = if a = b then 1 else 0

/-- A sum over `x` of a product of two sums, contracted with an orthonormal family `p`. -/
lemma sum_sum_ortho {f g : Cfg → ℂ} {p : Cfg → Cfg → ℂ}
    (hp : ∀ a b, ∑ x, p a x * conj (p b x) = if a = b then 1 else 0) :
    ∑ x, (∑ r', f r' * p r' x) * conj (∑ r'', g r'' * p r'' x) = ∑ r', f r' * conj (g r') := by
  have step1 : ∀ x, (∑ r', f r' * p r' x) * conj (∑ r'', g r'' * p r'' x)
      = ∑ r', ∑ r'', (f r' * p r' x) * conj (g r'' * p r'' x) := fun x => by
    rw [map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun x _ => step1 x)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.sum_comm]
  calc ∑ r'', ∑ x, (f r' * p r' x) * conj (g r'' * p r'' x)
      = ∑ r'', (if r' = r'' then f r' * conj (g r'') else 0) := by
        refine Finset.sum_congr rfl fun r'' _ => ?_
        calc ∑ x, (f r' * p r' x) * conj (g r'' * p r'' x)
            = ∑ x, (f r' * conj (g r'')) * (p r' x * conj (p r'' x)) :=
              Finset.sum_congr rfl fun x _ => by rw [map_mul]; ring
          _ = f r' * conj (g r'') * (∑ x, p r' x * conj (p r'' x)) := by rw [Finset.mul_sum]
          _ = f r' * conj (g r'') * (if r' = r'' then 1 else 0) := by rw [hp]
          _ = if r' = r'' then f r' * conj (g r'') else 0 := by split <;> ring
    _ = f r' * conj (g r') := by simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The entries of the composite `L1`, vertical `CZ`, `L2`. -/
def HH (g : ColGates) (r r' : Cfg) : ℂ := ∑ b, g.B r b * czv b * g.C b r'

/-- Orthogonality of the columns of the composite `L1`, `V`, `L2`. -/
lemma HH_dot (g : ColGates) (r₁ r₂ : Cfg) :
    ∑ r', HH g r₁ r' * conj (HH g r₂ r') = if r₁ = r₂ then 1 else 0 := by
  have h1 : ∑ r', HH g r₁ r' * conj (HH g r₂ r') = ∑ b, (g.B r₁ b * czv b) * conj (g.B r₂ b * czv b) := by
    have h := sum_sum_ortho (f := fun b => g.B r₁ b * czv b) (g := fun b => g.B r₂ b * czv b)
      (p := g.C) (g.hC')
    unfold HH
    exact h
  rw [h1]
  calc ∑ b, (g.B r₁ b * czv b) * conj (g.B r₂ b * czv b)
      = ∑ b, g.B r₁ b * conj (g.B r₂ b) * (czv b * czv b) :=
        Finset.sum_congr rfl fun b _ => by rw [map_mul, conj_czv]; ring
    _ = ∑ b, g.B r₁ b * conj (g.B r₂ b) := by simp only [czv_mul_self, mul_one]
    _ = if r₁ = r₂ then 1 else 0 := g.hB' r₁ r₂

/-! ### Column tensors and transfer matrices -/

/-- The factor of an odd column before the last layer: the bits `a` after `L0` receive the `CZ` sign of the
left neighbour, then `L1`, the vertical `CZ` and `L2`. -/
def GG (g : ColGates) (l r : Cfg) : ℂ := ∑ a, g.A 0 a * cz l a * HH g a r

/-- The column tensor of an odd column `w`. The left bond `l` carries the bits of the left neighbour after
`L0` (the boundary `w − 1 — w` with `w − 1` even is crossed by `H₀`, which acts on those bits); the right
bond `r` carries the bits of the column after `L2` (the boundary `w — w + 1` with `w` odd is crossed by
`H₁`). -/
def tensorOdd (g : ColGates) (l x r : Cfg) : ℂ := GG g l r * g.Dv r x

/-- The column tensor of an even column `w`: the left bond carries the left neighbour's bits after `L2`,
the right bond carries the column's bits after `L0`. -/
def tensorEven (g : ColGates) (l x r : Cfg) : ℂ :=
  ∑ r', g.A 0 r * HH g r r' * cz l r' * g.Dv r' x

/-- The entries of the transfer matrix of a column with tensors `M l x r`:
`E (l₁,l₂) (r₁,r₂) = ∑ x, M l₁ x r₁ * conj (M l₂ x r₂)`. -/
def transferOfFun (M : Cfg → Cfg → Cfg → ℂ) : OpIdx → OpIdx → ℂ :=
  fun (l₁, l₂) (r₁, r₂) => ∑ x, M l₁ x r₁ * conj (M l₂ x r₂)

/-- The transfer matrix of the column. -/
def transferOf (M : Cfg → Cfg → Cfg → ℂ) : Matrix OpIdx OpIdx ℂ := Matrix.of (transferOfFun M)

lemma transferOf_apply (M : Cfg → Cfg → Cfg → ℂ) (i j : OpIdx) :
    transferOf M i j = transferOfFun M i j := rfl

/-- **Structure of the transfer matrix of an odd column**: it is diagonal in the right index. -/
lemma transferOf_odd (g : ColGates) (l₁ l₂ r₁ r₂ : Cfg) :
    transferOfFun (tensorOdd g) (l₁, l₂) (r₁, r₂) =
      GG g l₁ r₁ * conj (GG g l₂ r₂) * (if r₁ = r₂ then 1 else 0) := by
  unfold transferOfFun
  simp only [tensorOdd, map_mul]
  calc ∑ x, (GG g l₁ r₁ * g.Dv r₁ x) * (conj (GG g l₂ r₂) * conj (g.Dv r₂ x))
      = ∑ x, GG g l₁ r₁ * conj (GG g l₂ r₂) * (g.Dv r₁ x * conj (g.Dv r₂ x)) :=
        Finset.sum_congr rfl fun x _ => by ring
    _ = GG g l₁ r₁ * conj (GG g l₂ r₂) * (∑ x, g.Dv r₁ x * conj (g.Dv r₂ x)) := by rw [Finset.mul_sum]
    _ = GG g l₁ r₁ * conj (GG g l₂ r₂) * (if r₁ = r₂ then 1 else 0) := by rw [g.hD']

/-- The contraction of the transfer matrix of an even column over its last layer. -/
def KK (g : ColGates) (l₁ l₂ r₁ r₂ : Cfg) : ℂ :=
  ∑ r', HH g r₁ r' * conj (HH g r₂ r') * cz l₁ r' * cz l₂ r'

/-- **Structure of the transfer matrix of an even column.** -/
lemma transferOf_even (g : ColGates) (l₁ l₂ r₁ r₂ : Cfg) :
    transferOfFun (tensorEven g) (l₁, l₂) (r₁, r₂) =
      g.A 0 r₁ * conj (g.A 0 r₂) * KK g l₁ l₂ r₁ r₂ := by
  show (∑ x, tensorEven g l₁ x r₁ * conj (tensorEven g l₂ x r₂)) = _
  unfold tensorEven KK
  rw [sum_sum_ortho (g.hD')]
  simp only [conj_cz, map_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r' _ => by ring

/-- **The even-column structure with equal left indices**: the transfer matrix is diagonal in its right
index. -/
lemma KK_self (g : ColGates) (s r₁ r₂ : Cfg) : KK g s s r₁ r₂ = if r₁ = r₂ then 1 else 0 := by
  unfold KK
  calc ∑ r', HH g r₁ r' * conj (HH g r₂ r') * cz s r' * cz s r'
      = ∑ r', HH g r₁ r' * conj (HH g r₂ r') :=
        Finset.sum_congr rfl fun r' _ => by
          rw [show HH g r₁ r' * conj (HH g r₂ r') * cz s r' * cz s r'
              = HH g r₁ r' * conj (HH g r₂ r') * (cz s r' * cz s r') by ring, cz_mul_self, mul_one]
    _ = if r₁ = r₂ then 1 else 0 := HH_dot g r₁ r₂

/-! ### The three-column block -/

/-- The three-column block that starts at an odd column: odd, even, odd. -/
def blockOdd (g₀ g₁ g₂ : ColGates) : Matrix OpIdx OpIdx ℂ :=
  transferOf (tensorOdd g₀) * transferOf (tensorEven g₁) * transferOf (tensorOdd g₂)

/-- The three-column block that starts at an even column: even, odd, even. -/
def blockEven (g₀ g₁ g₂ : ColGates) : Matrix OpIdx OpIdx ℂ :=
  transferOf (tensorEven g₀) * transferOf (tensorOdd g₁) * transferOf (tensorEven g₂)

/-- The left factor of a block that starts at an odd column: the Gram matrix of the rows `GG g₀ l ·`. -/
def ao (g₀ : ColGates) : OpIdx → ℂ := fun (l₁, l₂) => ∑ r, GG g₀ l₁ r * conj (GG g₀ l₂ r)

/-- Its right factor. -/
def bo (g₁ g₂ : ColGates) : OpIdx → ℂ := fun (t₁, t₂) =>
  (if t₁ = t₂ then 1 else 0) *
    ∑ s, g₁.A 0 s * conj (g₁.A 0 s) * (GG g₂ s t₁ * conj (GG g₂ s t₂))

/-- The left factor of a block that starts at an even column. -/
def ae (g₀ g₁ : ColGates) : OpIdx → ℂ := fun (l₁, l₂) =>
  ∑ s, (∑ r₁, ∑ r₂, g₀.A 0 r₁ * conj (g₀.A 0 r₂) * KK g₀ l₁ l₂ r₁ r₂ *
    (GG g₁ r₁ s * conj (GG g₁ r₂ s)))

/-- Its right factor. -/
def be (g₂ : ColGates) : OpIdx → ℂ := fun (t₁, t₂) => (if t₁ = t₂ then 1 else 0) * (g₂.A 0 t₁ * conj (g₂.A 0 t₂))

/-! ### Nonvanishing -/

/-- A sum of squares is zero only for the zero function. -/
lemma sum_sq_eq_zero_iff {v : Cfg → ℂ} : (∑ r, v r * conj (v r)) = 0 ↔ v = 0 := by
  have hcast : (∑ r, v r * conj (v r)) = Complex.ofReal (∑ r, Complex.normSq (v r)) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [mul_comm, Complex.normSq_eq_conj_mul_self]
  constructor
  · intro h
    have hR : (∑ r, (Complex.normSq (v r) : ℝ)) = 0 := Complex.ofReal_eq_zero.mp (hcast.symm.trans h)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => Complex.normSq_nonneg _)).mp hR
    funext r
    exact Complex.normSq_eq_zero.mp (hz r (Finset.mem_univ r))
  · rintro rfl
    simp

/-- A double sum of products of squared norms is zero only when every product is zero. -/
lemma sum_sum_normSq_mul_eq_zero_iff (u v : Cfg → Cfg → ℂ) :
    (∑ s, ∑ r, u r s * conj (u r s) * (v r s * conj (v r s))) = 0 ↔ ∀ r s, u r s * v r s = 0 := by
  have hcast : (∑ s, ∑ r, u r s * conj (u r s) * (v r s * conj (v r s)))
      = Complex.ofReal (∑ s, ∑ r, Complex.normSq (u r s) * Complex.normSq (v r s)) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun r _ => by
        push_cast
        rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
        ring
  constructor
  · intro h
    have hR : (∑ s, ∑ r, (Complex.normSq (u r s) * Complex.normSq (v r s) : ℝ)) = 0 :=
      Complex.ofReal_eq_zero.mp (hcast.symm.trans h)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ =>
      Finset.sum_nonneg (fun r _ => mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))).mp hR
    intro r s
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
      mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))).mp (hz s (Finset.mem_univ s))
      r (Finset.mem_univ r)
    rw [← Complex.normSq_mul, Complex.normSq_eq_zero] at hs
    exact hs
  · intro h
    rw [hcast, Complex.ofReal_eq_zero]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun r _ => ?_
    rw [← Complex.normSq_mul, Complex.normSq_eq_zero]
    exact h r s

/-- A sum of products of squared norms is zero only when every product is zero. -/
lemma sum_normSq_mul_eq_zero_iff (u v : Cfg → ℂ) :
    (∑ s, u s * conj (u s) * (v s * conj (v s))) = 0 ↔ ∀ s, u s * v s = 0 := by
  have hcast : (∑ s, u s * conj (u s) * (v s * conj (v s)))
      = Complex.ofReal (∑ s, Complex.normSq (u s) * Complex.normSq (v s)) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun s _ => by
      push_cast
      rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
      ring
  constructor
  · intro h
    have hR : (∑ s, Complex.normSq (u s) * Complex.normSq (v s)) = 0 :=
      Complex.ofReal_eq_zero.mp (hcast.symm.trans h)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ =>
      mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))).mp hR
    intro s
    have hs := hz s (Finset.mem_univ s)
    rw [← Complex.normSq_mul, Complex.normSq_eq_zero] at hs
    exact hs
  · intro h
    rw [hcast, Complex.ofReal_eq_zero]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← Complex.normSq_mul, Complex.normSq_eq_zero]
    exact h s

/-- The squared norm of the first row of the first layer is one. -/
lemma A0_norm (g : ColGates) : ∑ a, g.A 0 a * conj (g.A 0 a) = 1 := by
  have := g.hA' 0 0
  simpa using this

/-- The first row of the first layer is not zero. -/
lemma A0_ne_zero (g : ColGates) : ∃ a, g.A 0 a ≠ 0 := by
  by_contra h
  push Not at h
  have := A0_norm g
  rw [Finset.sum_eq_zero (fun a _ => by rw [h a]; ring)] at this
  norm_num at this

lemma GG_ne_zero (g : ColGates) (l : Cfg) : ∃ r, GG g l r ≠ 0 := by
  by_contra h
  push Not at h
  have hzero : ∀ x, ∑ a, (g.A 0 a * cz l a) * HH g a x = 0 := by
    intro x
    have hx := h x
    unfold GG at hx
    rw [hx]
  have key := sum_sum_ortho (f := fun a => g.A 0 a * cz l a) (g := fun a => g.A 0 a * cz l a)
    (p := HH g) (HH_dot g)
  rw [Finset.sum_congr rfl (fun x _ => by rw [hzero x, zero_mul])] at key
  simp only [Finset.sum_const_zero] at key
  have hv : (fun a => g.A 0 a * cz l a) = 0 := (sum_sq_eq_zero_iff).mp key.symm
  have hA0 : ∀ a, g.A 0 a = 0 := fun a =>
    (mul_eq_zero.mp (congrFun hv a)).resolve_right (sgnPow_ne_zero (dot l a))
  obtain ⟨a, ha⟩ := A0_ne_zero g
  exact ha (hA0 a)

lemma ao_ne_zero (g₀ : ColGates) : ao g₀ ≠ 0 := by
  intro h
  have h0 : (∑ r, GG g₀ 0 r * conj (GG g₀ 0 r)) = 0 := congrFun h (0, 0)
  obtain ⟨r, hr⟩ := GG_ne_zero g₀ 0
  exact hr (congrFun (sum_sq_eq_zero_iff.mp h0) r)

lemma bo_ne_zero (g₁ g₂ : ColGates) : bo g₁ g₂ ≠ 0 := by
  obtain ⟨s₀, hs₀⟩ := A0_ne_zero g₁
  obtain ⟨t₀, ht₀⟩ := GG_ne_zero g₂ s₀
  intro h
  have h0 : (∑ s, g₁.A 0 s * conj (g₁.A 0 s) * (GG g₂ s t₀ * conj (GG g₂ s t₀))) = 0 := by
    have := congrFun h (t₀, t₀)
    unfold bo at this
    simpa using this
  rcases mul_eq_zero.mp ((sum_normSq_mul_eq_zero_iff (fun s => g₁.A 0 s) (fun s => GG g₂ s t₀)).mp
    h0 s₀) with e | e
  · exact hs₀ e
  · exact ht₀ e

lemma ae_ne_zero (g₀ g₁ : ColGates) : ae g₀ g₁ ≠ 0 := by
  obtain ⟨r₀, hr₀⟩ := A0_ne_zero g₀
  obtain ⟨s₀, hs₀⟩ := GG_ne_zero g₁ r₀
  intro h
  have h0 : (∑ s, (∑ r₁, ∑ r₂, g₀.A 0 r₁ * conj (g₀.A 0 r₂) * KK g₀ 0 0 r₁ r₂ *
      (GG g₁ r₁ s * conj (GG g₁ r₂ s)))) = 0 := congrFun h (0, 0)
  have hstep : ∀ s, (∑ r₁, ∑ r₂, g₀.A 0 r₁ * conj (g₀.A 0 r₂) * KK g₀ 0 0 r₁ r₂ *
      (GG g₁ r₁ s * conj (GG g₁ r₂ s))) =
      ∑ r₁, g₀.A 0 r₁ * conj (g₀.A 0 r₁) * (GG g₁ r₁ s * conj (GG g₁ r₁ s)) := by
    intro s
    calc (∑ r₁, ∑ r₂, g₀.A 0 r₁ * conj (g₀.A 0 r₂) * KK g₀ 0 0 r₁ r₂ * (GG g₁ r₁ s * conj (GG g₁ r₂ s)))
        = ∑ r₁, ∑ r₂, (g₀.A 0 r₁ * conj (g₀.A 0 r₂) * (GG g₁ r₁ s * conj (GG g₁ r₂ s))) *
            (if r₁ = r₂ then 1 else 0) := by
          refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
          rw [KK_self]
          ring
      _ = ∑ r₁, g₀.A 0 r₁ * conj (g₀.A 0 r₁) * (GG g₁ r₁ s * conj (GG g₁ r₁ s)) := by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [hstep] at h0
  rcases mul_eq_zero.mp ((sum_sum_normSq_mul_eq_zero_iff (fun r _ => g₀.A 0 r) (fun r s => GG g₁ r s)).mp
    h0 r₀ s₀) with e | e
  · exact hr₀ e
  · exact hs₀ e

lemma be_ne_zero (g₂ : ColGates) : be g₂ ≠ 0 := by
  obtain ⟨t₀, ht₀⟩ := A0_ne_zero g₂
  intro h
  have h0 : g₂.A 0 t₀ * conj (g₂.A 0 t₀) = 0 := by
    have := congrFun h (t₀, t₀)
    unfold be at this
    simpa using this
  rcases mul_eq_zero.mp h0 with e | e
  · exact ht₀ e
  · exact ht₀ (by
      calc g₂.A 0 t₀ = conj (conj (g₂.A 0 t₀)) := (Complex.conj_conj _).symm
        _ = 0 := by rw [e, map_zero])

/-! ### The block is an outer product -/

/-- The entries of a product of three transfer matrices, with the bond sums written out. -/
lemma three_mul_apply (E0 E1 E2 : OpIdx → OpIdx → ℂ) (i j : OpIdx) :
    (Matrix.of E0 * Matrix.of E1 * Matrix.of E2) i j =
      ∑ s₁, ∑ s₂, ∑ r₁, ∑ r₂, E0 i (r₁, r₂) * E1 (r₁, r₂) (s₁, s₂) * E2 (s₁, s₂) j := by
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type (f := fun p : OpIdx => (∑ q : OpIdx, E0 i q * E1 q p) * E2 p j)]
  refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
  rw [Fintype.sum_prod_type (f := fun q : OpIdx => E0 i q * E1 q (s₁, s₂))]
  simp only [← Finset.sum_mul]

lemma three_mul_apply_even (E0 E1 E2 : OpIdx → OpIdx → ℂ) (i j : OpIdx) :
    (Matrix.of E0 * Matrix.of E1 * Matrix.of E2) i j =
      ∑ s₁, ∑ r₁, ∑ r₂, ∑ s₂, E0 i (r₁, r₂) * E1 (r₁, r₂) (s₁, s₂) * E2 (s₁, s₂) j := by
  rw [three_mul_apply]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_comm]

/-- The same entries with the bond of the first cut innermost and the bond of the last cut outermost. -/
lemma three_mul_apply_odd (E0 E1 E2 : OpIdx → OpIdx → ℂ) (i j : OpIdx) :
    (Matrix.of E0 * Matrix.of E1 * Matrix.of E2) i j =
      ∑ s₁, ∑ r₁, ∑ s₂, ∑ r₂, E0 i (r₁, r₂) * E1 (r₁, r₂) (s₁, s₂) * E2 (s₁, s₂) j := by
  rw [three_mul_apply]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [Finset.sum_comm]

theorem blockOdd_eq (g₀ g₁ g₂ : ColGates) :
    blockOdd g₀ g₁ g₂ = Matrix.vecMulVec (ao g₀) (bo g₁ g₂) := by
  funext (l₁, l₂) (t₁, t₂)
  unfold blockOdd ao bo
  rw [show (transferOf (tensorOdd g₀) * transferOf (tensorEven g₁) * transferOf (tensorOdd g₂)) (l₁, l₂)
        (t₁, t₂) =
      (Matrix.of (transferOfFun (tensorOdd g₀)) * Matrix.of (transferOfFun (tensorEven g₁)) *
        Matrix.of (transferOfFun (tensorOdd g₂))) (l₁, l₂) (t₁, t₂) from rfl, three_mul_apply_odd]
  show (∑ s₁, ∑ r₁, ∑ s₂, ∑ r₂,
        transferOfFun (tensorOdd g₀) (l₁, l₂) (r₁, r₂) *
          transferOfFun (tensorEven g₁) (r₁, r₂) (s₁, s₂) * transferOfFun (tensorOdd g₂) (s₁, s₂) (t₁, t₂)) =
    (∑ r, GG g₀ l₁ r * conj (GG g₀ l₂ r)) *
      ((if t₁ = t₂ then 1 else 0) *
        ∑ s, g₁.A 0 s * conj (g₁.A 0 s) * (GG g₂ s t₁ * conj (GG g₂ s t₂)))
  simp only [transferOf_odd, transferOf_even]
  by_cases ht : t₁ = t₂
  · subst ht
    simp only [ite_true, mul_one]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [KK_self]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    conv_rhs => rw [one_mul, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    ring
  · simp only [ht, ite_false, mul_zero, zero_mul, Finset.sum_const_zero]

/-- **Theorem P40-1 for a block that starts at an odd column.** -/
theorem rank_blockOdd (g₀ g₁ g₂ : ColGates) : (blockOdd g₀ g₁ g₂).rank = 1 := by
  rw [blockOdd_eq]
  exact rank_vecMulVec_eq_one _ _ (ao_ne_zero g₀) (bo_ne_zero g₁ g₂)

theorem blockEven_eq (g₀ g₁ g₂ : ColGates) :
    blockEven g₀ g₁ g₂ = Matrix.vecMulVec (ae g₀ g₁) (be g₂) := by
  funext (l₁, l₂) (t₁, t₂)
  unfold blockEven ae be
  rw [show (transferOf (tensorEven g₀) * transferOf (tensorOdd g₁) * transferOf (tensorEven g₂)) (l₁, l₂)
        (t₁, t₂) =
      (Matrix.of (transferOfFun (tensorEven g₀)) * Matrix.of (transferOfFun (tensorOdd g₁)) *
        Matrix.of (transferOfFun (tensorEven g₂))) (l₁, l₂) (t₁, t₂) from rfl, three_mul_apply_even]
  show (∑ s₁, ∑ r₁, ∑ r₂, ∑ s₂,
        transferOfFun (tensorEven g₀) (l₁, l₂) (r₁, r₂) *
          transferOfFun (tensorOdd g₁) (r₁, r₂) (s₁, s₂) * transferOfFun (tensorEven g₂) (s₁, s₂) (t₁, t₂)) =
    (∑ s, (∑ r₁, ∑ r₂, g₀.A 0 r₁ * conj (g₀.A 0 r₂) * KK g₀ l₁ l₂ r₁ r₂ *
        (GG g₁ r₁ s * conj (GG g₁ r₂ s)))) *
      ((if t₁ = t₂ then 1 else 0) * (g₂.A 0 t₁ * conj (g₂.A 0 t₂)))
  simp only [transferOf_even, transferOf_odd]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [KK_self]
  by_cases ht : t₁ = t₂
  · subst ht
    simp only [ite_true, mul_one, one_mul]
    conv_rhs => simp only [Finset.sum_mul]
  · simp only [ht, ite_false, mul_zero, Finset.sum_const_zero]

/-- **Theorem P40-1 for a block that starts at an even column.** -/
theorem rank_blockEven (g₀ g₁ g₂ : ColGates) : (blockEven g₀ g₁ g₂).rank = 1 := by
  rw [blockEven_eq]
  exact rank_vecMulVec_eq_one _ _ (ae_ne_zero g₀ g₁) (be_ne_zero g₂)

/-- **Any bond gauge.** The rank does not change under invertible transformations of the two outer bonds
(the source's `P ↦ L P R`). -/
theorem rank_blockOdd_gauge (g₀ g₁ g₂ : ColGates) (L R : Matrix OpIdx OpIdx ℂ)
    (hL : IsUnit L.det) (hR : IsUnit R.det) : (L * blockOdd g₀ g₁ g₂ * R).rank = 1 := by
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hR, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hL,
    rank_blockOdd]

theorem rank_blockEven_gauge (g₀ g₁ g₂ : ColGates) (L R : Matrix OpIdx OpIdx ℂ)
    (hL : IsUnit L.det) (hR : IsUnit R.det) : (L * blockEven g₀ g₁ g₂ * R).rank = 1 := by
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hR, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hL,
    rank_blockEven]

/-! ### The strip -/

/-- The transfer matrix of column `w` of a strip whose columns have the gates `g w`. -/
def columnTransfer {W : ℕ} (g : Fin W → ColGates) (w : Fin W) : Matrix OpIdx OpIdx ℂ :=
  transferOf (if w.val % 2 = 1 then tensorOdd (g w) else tensorEven (g w))

/-- The three-column block at the column position `c`: odd–even–odd or even–odd–even. -/
def block {W : ℕ} (g : Fin W → ColGates) (c : ℕ) (hc : c + 2 < W) : Matrix OpIdx OpIdx ℂ :=
  if c % 2 = 1 then blockOdd (g ⟨c, by omega⟩) (g ⟨c + 1, by omega⟩) (g ⟨c + 2, by omega⟩)
  else blockEven (g ⟨c, by omega⟩) (g ⟨c + 1, by omega⟩) (g ⟨c + 2, by omega⟩)

lemma block_eq_product {W : ℕ} (g : Fin W → ColGates) (c : ℕ) (hc : c + 2 < W) :
    block g c hc = columnTransfer g ⟨c, by omega⟩ * columnTransfer g ⟨c + 1, by omega⟩ *
      columnTransfer g ⟨c + 2, by omega⟩ := by
  unfold block columnTransfer
  by_cases hp : c % 2 = 1
  · have h1 : (c + 1) % 2 ≠ 1 := by omega
    have h2 : (c + 2) % 2 = 1 := by omega
    simp only [hp, h1, h2, ite_true, ite_false]
    rfl
  · have h0 : c % 2 ≠ 1 := by omega
    have h1 : (c + 1) % 2 = 1 := by omega
    have h2 : (c + 2) % 2 ≠ 1 := by omega
    simp only [h0, h1, h2, ite_true, ite_false]
    rfl

/-- **Theorem P40-1 (three-column block rank one).** For every strip of the family, every `W` and every
column position `c` with `c + 2 < W`: `rank (E_c E_{c+1} E_{c+2}) = 1`. -/
theorem rank_block {W : ℕ} (g : Fin W → ColGates) (c : ℕ) (hc : c + 2 < W) : (block g c hc).rank = 1 := by
  unfold block
  split
  · exact rank_blockOdd _ _ _
  · exact rank_blockEven _ _ _

/-- **Any bond gauge**, on the strip. -/
theorem rank_block_gauge {W : ℕ} (g : Fin W → ColGates) (c : ℕ) (hc : c + 2 < W)
    (L R : Matrix OpIdx OpIdx ℂ) (hL : IsUnit L.det) (hR : IsUnit R.det) :
    (L * block g c hc * R).rank = 1 := by
  unfold block
  split
  · exact rank_blockOdd_gauge _ _ _ _ _ hL hR
  · exact rank_blockEven_gauge _ _ _ _ _ hL hR

/-! ### Corollary P40-1b: the spectrum -/

/-- An outer product acts as `v ↦ (b ⬝ᵥ v) • a`. -/
lemma vecMulVec_mulVec (a b v : OpIdx → ℂ) : (Matrix.vecMulVec a b) *ᵥ v = (b ⬝ᵥ v) • a := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  rw [Finset.sum_congr rfl (fun j _ => show a i * b j * v j = a i * (b j * v j) by ring), ← Finset.mul_sum]
  ring

/-- **Corollary P40-1b (first half).** An outer product with nonzero factors has at most one nonzero
eigenvalue: every eigenvalue `μ ≠ 0` equals `b ⬝ᵥ a`. -/
lemma vecMulVec_eigenvalue {a b v : OpIdx → ℂ} {μ : ℂ} (ha : a ≠ 0) (hv : v ≠ 0)
    (h : (Matrix.vecMulVec a b) *ᵥ v = μ • v) (hμ : μ ≠ 0) : μ = b ⬝ᵥ a := by
  have h' := h
  rw [vecMulVec_mulVec] at h
  have hc : b ⬝ᵥ v ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at h
    exact hv ((smul_eq_zero.mp h.symm).resolve_left hμ)
  have hva : v = (μ⁻¹ * (b ⬝ᵥ v)) • a := by
    conv_rhs => rw [← smul_smul, h, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hPv : (Matrix.vecMulVec a b) *ᵥ v = ((μ⁻¹ * (b ⬝ᵥ v)) * (b ⬝ᵥ a)) • a := by
    conv_lhs => rw [hva]
    rw [Matrix.mulVec_smul, vecMulVec_mulVec, smul_smul]
  have h1 : ((μ⁻¹ * (b ⬝ᵥ v)) * (b ⬝ᵥ a)) • a = (b ⬝ᵥ v) • a := by
    rw [← hPv, h', ← h]
  have hk : (μ⁻¹ * (b ⬝ᵥ v)) * (b ⬝ᵥ a) = b ⬝ᵥ v := by
    have hz : ((μ⁻¹ * (b ⬝ᵥ v)) * (b ⬝ᵥ a) - b ⬝ᵥ v) • a = 0 := by
      rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp hz with e | e
    · exact sub_eq_zero.mp e
    · exact absurd e ha
  have h2 : μ⁻¹ * (b ⬝ᵥ a) = 1 := by
    refine mul_left_cancel₀ hc ?_
    rw [mul_one]
    calc b ⬝ᵥ v * (μ⁻¹ * (b ⬝ᵥ a)) = (μ⁻¹ * (b ⬝ᵥ v)) * (b ⬝ᵥ a) := by ring
      _ = b ⬝ᵥ v := hk
  exact (inv_mul_eq_one₀ hμ).mp h2

/-- **Corollary P40-1b**, for a block that starts at an odd column: every nonzero eigenvalue of the block
is the number `bo ⬝ᵥ ao`, whatever the eigenvector. -/
theorem blockOdd_eigenvalue (g₀ g₁ g₂ : ColGates) {v : OpIdx → ℂ} {μ : ℂ} (hv : v ≠ 0)
    (h : blockOdd g₀ g₁ g₂ *ᵥ v = μ • v) (hμ : μ ≠ 0) : μ = bo g₁ g₂ ⬝ᵥ ao g₀ :=
  vecMulVec_eigenvalue (ao_ne_zero g₀) hv (by rw [blockOdd_eq g₀ g₁ g₂] at h; exact h) hμ

/-- **Corollary P40-1b**, for a block that starts at an even column. -/
theorem blockEven_eigenvalue (g₀ g₁ g₂ : ColGates) {v : OpIdx → ℂ} {μ : ℂ} (hv : v ≠ 0)
    (h : blockEven g₀ g₁ g₂ *ᵥ v = μ • v) (hμ : μ ≠ 0) : μ = be g₂ ⬝ᵥ ae g₀ g₁ :=
  vecMulVec_eigenvalue (ae_ne_zero g₀ g₁) hv (by rw [blockEven_eq g₀ g₁ g₂] at h; exact h) hμ

/-- **Corollary P40-1b**, on the strip: there is one number `ν` such that every nonzero eigenvalue of the
three-column block equals `ν`; in particular at most one nonzero eigenvalue occurs. -/
theorem block_eigenvalue {W : ℕ} (g : Fin W → ColGates) (c : ℕ) (hc : c + 2 < W) :
    ∃ ν : ℂ, ∀ w : OpIdx → ℂ, w ≠ 0 → ∀ μ : ℂ, block g c hc *ᵥ w = μ • w → μ ≠ 0 → μ = ν := by
  unfold block
  split
  · exact ⟨bo (g ⟨c + 1, by omega⟩) (g ⟨c + 2, by omega⟩) ⬝ᵥ ao (g ⟨c, by omega⟩),
      fun w hw μ h hμ => blockOdd_eigenvalue _ _ _ hw h hμ⟩
  · exact ⟨be (g ⟨c + 2, by omega⟩) ⬝ᵥ ae (g ⟨c, by omega⟩) (g ⟨c + 1, by omega⟩),
      fun w hw μ h hμ => blockEven_eigenvalue _ _ _ hw h hμ⟩

/-! ### The tensors are an exact MPS of the circuit -/

/-- The tensor of a column at position `w`: `false` for an even `w`, `true` for an odd one. -/
def tensorAt : Bool → ColGates → Cfg → Cfg → Cfg → ℂ
  | false, g, l, x, r => tensorEven g l x r
  | true, g, l, x, r => tensorOdd g l x r

/-- One column of the circuit, as a history: the bits `a` after `L0`, `b` after `L1`, `r` after `L2`.
The horizontal `CZ` layer crossing the boundary on the left of the column multiplies by a sign against the
bits handed over by that neighbour: it is `H₀`, acting on the bits after `L0`, when the column is odd
(the boundary on its left is even), and `H₁`, acting on the bits after `L2`, when the column is even. -/
def columnFactor (g : ColGates) : Bool → Cfg → Cfg → Cfg → Cfg → ℂ
  | true, prev, a, b, r => g.A 0 a * cz prev a * g.B a b * czv b * g.C b r
  | false, prev, a, b, r => g.A 0 a * cz prev r * g.B a b * czv b * g.C b r

/-- The bits a column hands to the next one: after `L0` for an even column, after `L2` for an odd one. -/
def handedOver : Bool → Cfg → Cfg → Cfg
  | true, _, r => r
  | false, a, _ => a

/-- The amplitude of the circuit `L0 → H₀ → L1 → V → L2 → H₁ → L3` on a strip, by histories: a history
`(a, b, r)` through the four layers of every column, the `CZ` signs in between, and the last layer `L3`
leading to the output `x` of the column.  The first column gets no sign. -/
def circuitGo : Bool → Cfg → List ColGates → List Cfg → ℂ
  | _, _, [], [] => 1
  | odd, prev, g :: gs, x :: xs =>
      ∑ a, ∑ b, ∑ r, columnFactor g odd prev a b r * g.Dv r x *
        circuitGo (!odd) (handedOver odd a r) gs xs
  | _, _, _, _ => 0

/-- The contraction of the MPS made of the column tensors, with open boundary conditions: the left bond
of the first column is `0`, the right bond of the last column is summed over. -/
def mpsGo : Bool → Cfg → List ColGates → List Cfg → ℂ
  | _, _, [], [] => 1
  | odd, l, g :: gs, x :: xs => ∑ r, tensorAt odd g l x r * mpsGo (!odd) r gs xs
  | _, _, _, _ => 0

/-- The amplitude of the final configuration `x` of the circuit. -/
def circuitAmplitude (g : List ColGates) (x : List Cfg) : ℂ := circuitGo false 0 g x

/-- The amplitude of the final configuration `x` in the MPS made of the column tensors. -/
def mpsAmplitude (g : List ColGates) (x : List Cfg) : ℂ := mpsGo false 0 g x

/-- The sign against the dummy bond `0` is `1`: the first column gets no horizontal sign. -/
lemma cz_zero (a : Cfg) : cz 0 a = 1 := by
  simp [cz, dot, sgnPow]

/-- **The column tensors are an exact MPS of the circuit**: for every strip, the contraction of the
tensors is the amplitude of the circuit. -/
theorem mpsGo_eq_circuitGo : ∀ (gs : List ColGates) (xs : List Cfg) (odd : Bool) (l : Cfg),
    mpsGo odd l gs xs = circuitGo odd l gs xs := by
  intro gs
  induction gs with
  | nil =>
    intro xs odd l
    cases xs with
    | nil => rfl
    | cons x xs => simp [mpsGo, circuitGo]
  | cons g gs ih =>
    intro xs odd l
    cases xs with
    | nil => simp [mpsGo, circuitGo]
    | cons x xs =>
      cases odd with
      | false =>
        rw [mpsGo, circuitGo]
        simp only [Bool.not_false, handedOver]
        simp only [ih xs true]
        simp only [tensorAt, tensorEven, HH, columnFactor, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => by ring
      | true =>
        rw [mpsGo, circuitGo]
        simp only [Bool.not_true, handedOver]
        simp only [ih xs false]
        simp only [tensorAt, tensorOdd, GG, HH, columnFactor, Finset.sum_mul, Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => by ring

/-- **The MPS made of the column tensors is the state of the circuit.** -/
theorem mpsAmplitude_eq_circuitAmplitude (g : List ColGates) (x : List Cfg) :
    mpsAmplitude g x = circuitAmplitude g x :=
  mpsGo_eq_circuitGo g x false 0

/-- One column alone: the circuit `L0 → L1 → V → L2 → L3` of the column, with no horizontal sign. -/
lemma circuitAmplitude_single (g : ColGates) (x : Cfg) :
    circuitAmplitude [g] [x] =
      ∑ a, ∑ b, ∑ r, g.A 0 a * g.B a b * czv b * g.C b r * g.Dv r x := by
  rw [circuitAmplitude, circuitGo]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [columnFactor, cz_zero]
  have h1 : circuitGo (!false) (handedOver false a r) [] [] = 1 := by
    simp [circuitGo]
  rw [h1]
  ring

end

end QuantumComplexityTheory.Shallow2DBoundary.ThreeColumnBlockRankOne
