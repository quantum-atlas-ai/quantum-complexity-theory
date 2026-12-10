/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ConsumerRequirements

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The leading eigenvalue of the transfer matrix is exactly `1`

Source: `DELTA2D3-P32.md`, §2.1 (document lemma P32-1; inventory label P32-2, P9.119).

**The setting.** A column of the MPS has Kraus operators `M(x)` over a finite index set `X`. Its channel is
`Φ(Z) = ∑ x, M x * Z * (M x)ᴴ` (`channel`), in canonical form when `∑ x, (M x)ᴴ * M x = 1` (`TracePreserving`).
The transfer matrix in the basis of matrix units is
`T (a, b) (c, d) = ∑ x, M x a c * conj (M x b d)` (`transfer`); it acts on coordinates as the channel does
(`transfer_mulVec`).

**The claim.** For a trace-preserving column the trace is preserved, `Tr Φ(Z) = Tr Z` (`trace_of_channel`),
hence the coordinates of the identity are a left eigenvector of `T` with eigenvalue `1`
(`left_eigenvector`), i.e. `Tᵀ · e1 = e1` (`transpose_mulVec`), and `1` is a root of the characteristic
polynomial of `T` (`one_is_eigenvalue`).

**Convention.** The source writes `Φ(X) = ∑ M† X M` together with `∑ M† M = 1` as the trace-preservation
condition. By the cyclic property of the trace, `Tr (M† X M) = Tr (X M M†)`, so that order of factors goes with
`∑ M M† = 1`. The standard order `M X M†` with `∑ M† M = 1` is used here; the statement is the same.

**Composition.** The channel of two rows is the composition of the two row channels (`channel_comp`), with
the products `M₁ x₁ * M₀ x₀` as Kraus operators, and the composition preserves the trace (`comp_traceId`).

**Not formalised.** That `1` is the spectral radius (`|λᵢ| ≤ 1`, lemma P32-2: a contraction argument through
Stinespring), and the gap.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.TransferPerronOne

open scoped _root_.Matrix BigOperators

noncomputable section

variable {n : ℕ} {X : Type*} [Fintype X]

/-- The channel of the column: `Φ(Z) = ∑ x, M x * Z * (M x)ᴴ`. -/
def channel (M : X → Matrix (Fin n) (Fin n) ℂ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := ∑ x, M x * Z * (M x)ᴴ

/-- Canonical form: the channel is trace-preserving. -/
def TracePreserving (M : X → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ c d, (∑ x, (M x)ᴴ * M x) c d = if c = d then 1 else 0

/-- The channel preserves the trace. -/
def TraceId (M : X → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ Z, Matrix.trace (channel M Z) = Matrix.trace Z

/-- The transfer matrix in the basis of matrix units. -/
def transfer (M : X → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  Matrix.of fun (ab : Fin n × Fin n) (cd : Fin n × Fin n) => ∑ x, M x ab.1 cd.1 * star (M x ab.2 cd.2)

/-- The coordinates of a matrix. -/
def vec (Z : Matrix (Fin n) (Fin n) ℂ) : Fin n × Fin n → ℂ := fun p => Z p.1 p.2

/-- The coordinates of the identity matrix. -/
def e1 : Fin n × Fin n → ℂ := fun p => if p.1 = p.2 then 1 else 0

/-- Summing against `e1` picks out the diagonal. -/
lemma sum_e1 (f : Fin n × Fin n → ℂ) : ∑ p, e1 p * f p = ∑ a, f (a, a) := by
  simp only [e1, Fintype.sum_prod_type]
  simp

lemma e1_vec : e1 = vec (1 : Matrix (Fin n) (Fin n) ℂ) := by
  funext p
  simp [e1, vec, Matrix.one_apply]

/-- Entry of the transfer matrix. -/
lemma transfer_apply (M : X → Matrix (Fin n) (Fin n) ℂ) (p q : Fin n × Fin n) :
    transfer M p q = ∑ x, M x p.1 q.1 * star (M x p.2 q.2) := rfl

omit [Fintype X] in
/-- Entry of one Kraus term as a twofold sum. -/
lemma kraus_entry (M : X → Matrix (Fin n) (Fin n) ℂ) (Z : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n)
    (x : X) : (M x * Z * (M x)ᴴ) a b = ∑ c, ∑ d, M x a c * Z c d * star (M x b d) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Entry of the channel as a threefold sum. -/
lemma channel_apply (M : X → Matrix (Fin n) (Fin n) ℂ) (Z : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    channel M Z a b = ∑ x, ∑ c, ∑ d, M x a c * Z c d * star (M x b d) := by
  simp only [channel, Matrix.sum_apply (g := fun x => M x * Z * (M x)ᴴ), kraus_entry]

/-- **The transfer matrix acts on coordinates as the channel does.** -/
lemma transfer_mulVec (M : X → Matrix (Fin n) (Fin n) ℂ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin n × Fin n) : (transfer M *ᵥ vec Z) p = channel M Z p.1 p.2 := by
  show (∑ q, transfer M p q * Z q.1 q.2) = channel M Z p.1 p.2
  rw [channel_apply M Z p.1 p.2]
  rw [Fintype.sum_prod_type]
  show (∑ c : Fin n, ∑ d : Fin n, (∑ x, M x p.1 c * star (M x p.2 d)) * Z c d) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun d _ => Finset.sum_comm), Finset.sum_comm,
    Finset.sum_congr rfl (fun x _ => Finset.sum_comm)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- **The trace is preserved** by a trace-preserving column: `Tr Φ(Z) = Tr Z`. -/
theorem trace_of_channel (M : X → Matrix (Fin n) (Fin n) ℂ) (hM : TracePreserving M)
    (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix.trace (channel M Z) = Matrix.trace Z := by
  have hkey : ∀ c d, (∑ a : Fin n, ∑ x, M x a c * star (M x a d)) = if c = d then 1 else 0 := by
    intro c d
    have h2 : (∑ x, (M x)ᴴ * M x) c d = ∑ x, ∑ a, star (M x a c) * M x a d := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply]
    have h := hM c d
    rw [h2] at h
    have h3 : (∑ a : Fin n, ∑ x, M x a c * star (M x a d)) =
        starRingEnd ℂ (∑ x, ∑ a, star (M x a c) * M x a d) := by
      rw [Finset.sum_comm]
      simp only [map_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by simp
    rw [h3, h]
    split <;> simp
  simp only [Matrix.trace, Matrix.diag_apply, channel_apply]
  -- reorder the sums from `a, x, c, d` to `c, d, x, a`
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm,
    Finset.sum_congr rfl (fun c _ => Finset.sum_comm),
    Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm)),
    Finset.sum_congr rfl (fun c _ => Finset.sum_comm (f := fun a d => ∑ x, M x a c * Z c d * star (M x a d)))]
  have hF : ∀ (a : Fin n) (x : X) (c d : Fin n),
      M x a c * Z c d * star (M x a d) = Z c d * (M x a c * star (M x a d)) := fun _ _ _ _ => by ring
  simp only [hF, ← Finset.mul_sum, hkey]
  simp

/-- Preserving the trace entrywise implies preserving it as a linear functional. -/
theorem tracePreserving_iff_traceId (M : X → Matrix (Fin n) (Fin n) ℂ) (hM : TracePreserving M) :
    TraceId M := trace_of_channel M hM

/-- **The coordinates of the identity are a left eigenvector with eigenvalue one.** -/
theorem left_eigenvector (M : X → Matrix (Fin n) (Fin n) ℂ) (h : TraceId M)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    ∑ p, e1 p * (transfer M *ᵥ vec Z) p = ∑ p, e1 p * vec Z p := by
  rw [sum_e1, sum_e1]
  simp only [transfer_mulVec, vec]
  rw [show (∑ a, channel M Z a a) = Matrix.trace (channel M Z) from rfl, h Z]
  rfl

/-- The matrix unit at `p`. -/
def E (p : Fin n × Fin n) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => if (a, b) = p then 1 else 0

lemma vec_E (p q : Fin n × Fin n) : vec (E p) q = if q = p then 1 else 0 := by
  simp [vec, E]

/-- **`Tᵀ · e1 = e1`**: the transpose of the transfer matrix has the identity as a fixed vector. -/
theorem transpose_mulVec (M : X → Matrix (Fin n) (Fin n) ℂ) (h : TraceId M) :
    (transfer M)ᵀ *ᵥ e1 = e1 := by
  funext p
  have h1 : ∀ q, (transfer M *ᵥ vec (E p)) q = transfer M q p := by
    intro q
    rw [Matrix.mulVec, dotProduct]
    simp_rw [vec_E]
    simp
  have h2 : (∑ q, e1 q * vec (E p) q) = e1 p := by
    simp_rw [vec_E]
    simp
  have hp := left_eigenvector M h (E p)
  simp only [h1] at hp
  have hL : (∑ q, (transfer M)ᵀ p q * e1 q) = ∑ q, e1 q * transfer M q p := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.transpose_apply]
    ring
  show (∑ q, (transfer M)ᵀ p q * e1 q) = e1 p
  rw [hL, hp, h2]

/-- **`1` is an eigenvalue of the transfer matrix**: a root of its characteristic polynomial. -/
theorem one_is_eigenvalue (M : X → Matrix (Fin n) (Fin n) ℂ) (h : TraceId M) (hn : 0 < n) :
    (transfer M).charpoly.eval 1 = 0 := by
  rw [← Matrix.charpoly_transpose (transfer M), Matrix.eval_charpoly]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨e1, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 ((⟨0, hn⟩ : Fin n), (⟨0, hn⟩ : Fin n))
    simp [e1] at h1
  · rw [Matrix.sub_mulVec]
    simp [Matrix.scalar_apply, transpose_mulVec M h]

/-- The Kraus operators of two rows. -/
def comp (M₁ M₀ : X → Matrix (Fin n) (Fin n) ℂ) : X × X → Matrix (Fin n) (Fin n) ℂ :=
  fun q => M₁ q.1 * M₀ q.2

/-- **The channel of two rows is the composition of the row channels.** -/
lemma channel_comp (M₁ M₀ : X → Matrix (Fin n) (Fin n) ℂ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    channel (comp M₁ M₀) Z = channel M₁ (channel M₀ Z) := by
  simp only [channel, comp, Fintype.sum_prod_type, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.sum_mul, Matrix.mul_sum]

/-- **A composition of trace-preserving columns preserves the trace.** -/
theorem comp_traceId (M₁ M₀ : X → Matrix (Fin n) (Fin n) ℂ) (h₁ : TraceId M₁) (h₀ : TraceId M₀) :
    TraceId (comp M₁ M₀) := fun Z => by
  rw [channel_comp, h₁, h₀]

end

end QuantumComplexityTheory.Shallow2DBoundary.TransferPerronOne
