/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.FieldPhaseInvariance
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.109, peel soundness: the Hadamard identity and the exact peel

Source: `VALT-DECIDE2-P30.md` proposition P30-2. Write the state as `ψ = W · D · χ` with `W` product
single-qubit layers, `D = diag(d)` diagonal (CZ/CPhase/Z layers) and `χ` arbitrary. Splitting the
diagonal as `d = d_S · d_{Sᶜ} · d_cross`, the cut matrix factorises entrywise:

`B_S(ψ) = diag(w_S d_S) · (K_cross ∘ B_S(χ)) · diag(w_{Sᶜ} d_{Sᶜ})`, `K_cross[a, b] = d_cross(a, b)`,

where the two diagonals are nonzero, so `rank B_S(ψ) = rank (K_cross ∘ B_S(χ))`.

* If the last `CZ` layer has **no crossing edge** (`K_cross ≡ 1`), then `rank B_S(ψ) = rank B_S(χ)`:
  the layer can be **exactly peeled**;
* If `B_S(χ) = a·bᵀ` is rank one with all entries nonzero, then
  `rank B_S(ψ) = rank K_cross` — the Hadamard product with `K_cross` is the only possible rank
  cancellator (rank one does not force `K_cross ≡ 1`).

**What is formalised.** The algebra: the diagonal scaling leaves the rank of the Hadamard product
invariant (`peel_step_rank`), the trivial cross kernel peels exactly (`peel_trivial_cross`), and a
rank-one inner matrix turns the Hadamard product into a diagonal scaling of `K_cross`, so its rank is
`rank K_cross` (`peel_rank_one`). For the CZ case `rank K_cross = 2^{rk_{F₂} M}` is the (already
formalised) `cutRank_graphState_eq_two_pow_f2Rank` of `FieldPhaseInvariance`; this module does not
re-derive it but the identity shows peel reduces to that rank count.

**Not formalised.** The circuit-level decomposition `ψ = W·D·χ` and the identification of the
crossing kernel entries with the gate phases; this module isolates the matrix algebra.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.PeelSoundness

open QuantumComplexityTheory.Shallow2DBoundary

/-- The Hadamard (entrywise) product of two matrices. -/
def hadamard {m n : Type*} (K B : Matrix m n ℂ) : Matrix m n ℂ := fun i j => K i j * B i j

/-- **The diagonal scaling does not change the rank of the Hadamard product** (the rank identity of
P30-2): `rank (diag d · (K ∘ B) · diag e) = rank (K ∘ B)` for nonzero diagonals. -/
theorem peel_step_rank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (K B : Matrix m n ℂ) (d : m → ℂ) (e : n → ℂ) (hd : ∀ i, d i ≠ 0) (he : ∀ j, e j ≠ 0) :
    Matrix.rank ((fun i j => d i * (K i j * B i j) * e j) : Matrix m n ℂ) =
      Matrix.rank (hadamard K B) :=
  rank_diag_scale (hadamard K B) d e hd he

/-- **A trivial cross kernel peels exactly**: if every crossing kernel entry is `1`, the Hadamard
product is the inner cut matrix itself, so the rank is unchanged. -/
theorem peel_trivial_cross {m n : Type*} [Fintype m] [Fintype n]
    (K B : Matrix m n ℂ) (hK : ∀ i j, K i j = 1) :
    Matrix.rank (hadamard K B) = Matrix.rank B := by
  have h : hadamard K B = B := by
    ext i j
    unfold hadamard
    rw [hK i j, one_mul]
  rw [h]

/-- **A rank-one inner matrix is reduced to the cross kernel**: if `B = a·bᵀ` with all `a`, `b`
entries nonzero, then the Hadamard product with `K` is a diagonal scaling of `K`, so
`rank (K ∘ B) = rank K`. -/
theorem peel_rank_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (K : Matrix m n ℂ) (a : m → ℂ) (b : n → ℂ) (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0) :
    Matrix.rank (hadamard K (fun i j => a i * b j)) = Matrix.rank K := by
  have h : hadamard K (fun i j => a i * b j) = (fun i j => a i * K i j * b j) := by
    ext i j
    unfold hadamard
    ring
  rw [h, rank_diag_scale K a b ha hb]

/-- **Peel soundness, the summary**: (i) if the inner cut matrix is rank one with nonzero entries,
the rank after the crossing layer is `rank K_cross` (`peel_rank_one`) — a rank drop can only come
from the cross kernel itself; (ii) peeling a trivial cross kernel is exact (`peel_trivial_cross`). -/
theorem peel_summary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (K : Matrix m n ℂ) (a : m → ℂ) (b : n → ℂ) (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0) :
    (Matrix.rank (hadamard K (fun i j => a i * b j)) = Matrix.rank K) ∧
      ((∀ i j, K i j = 1) →
        Matrix.rank (hadamard K (fun i j => a i * b j)) =
          Matrix.rank (fun i j => a i * b j)) :=
  ⟨peel_rank_one K a b ha hb,
    fun hK => peel_trivial_cross K (fun i j => a i * b j) hK⟩

end QuantumComplexityTheory.Shallow2DBoundary.PeelSoundness
