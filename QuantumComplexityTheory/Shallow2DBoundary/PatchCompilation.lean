/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ExactCompilation
import QuantumComplexityTheory.Shallow2DBoundary.SingleCrossing

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The classes `F_CZ_SU2(L)` and `F_CP(L)`, and the quench distributions on the hard-family patches

Source: `HARDCLASS-P14.md`, §0.2 (the classes) and §3.1 (proposition P14-1). Inventory: P9.18.
It leans on `P9.15` (`KonigLayers.lean`: the target graph, degrees at most three, `Δ(G)` matching layers
suffice, the table of the seven geometries) and `P9.17` (`ExactCompilation.lean`: the exact compilation of
the quench into `CZ` plus local `RZ`).

**The classes.** For `n` qubits and `L` layers, `F_CZ_SU2(L)` is the set of outcome distributions `q` in the
computational basis, after the fixed readout layer `H^{⊗n}`, of the states

`U^{(L)} CZ_{M_{L-1}} ⋯ U^{(1)} CZ_{M_0} U^{(0)} |0^n⟩`,

where every `M_j` is a matching (a set of edges without common endpoints), every `U^{(j)}` is a product of
single-qubit gates with matrix in `SU(2)` (unitary, determinant one), and the first layer `U^{(0)}` prepares
the initial product state. `F_CP(L)` is the same with `CZ` replaced by `CPhase(θ)` at one free angle per
layer.

**What is proved.**

* `FCZSU2_subset_FCP`: `CZ` is `CPhase(π)`, so `F_CZ_SU2(L) ⊆ F_CP(L)`.
* `quench_mem`: take any set of edges with quench angles `±π/2` (the source's `J = π/4`), any field `h` and
  any normalised product state. If the edges split into pairwise disjoint matchings `M :: Ms`, the quench
  distribution belongs to `F_CZ_SU2(length + 1)` and to `F_CP(length + 1)`. The member is explicit: `U^{(0)}`
  is built from the product state, the layers between the `CZ` layers are the identity, the last layer is one
  `RZ` per qubit with the summed angle. So the compilation uses two non-trivial one-qubit layers, as the
  source says.
* `exists_partition`: for every `W × H` geometry the target graph splits into `Δ(G)` pairwise disjoint
  matchings (from `KonigLayers.konig_layers`, after cutting the layers down to the target graph).
* `p9_18`: for every geometry `W × H`, the quench distribution of both hard families (any normalised product
  state, either sign of `c_ZZ`, any field) belongs to `F_CZ_SU2(Δ(G))` and to `F_CP(Δ(G))`, and `Δ(G) ≤ 3`.
  For the seven geometries of the source `Δ(G)` is `2, 2, 2, 2, 3, 3, 3` (`p9_18_seven`, from
  `KonigLayers.target_table`).

**Boundary.** This is a statement about distributions (membership of the class). The conditional hardness of
the class (conjectures C1 and C1enumi) is not formalised, and neither is the running time needed to evaluate
the member's parameters.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.PatchCompilation

open scoped _root_.Matrix BigOperators ComplexConjugate
open ExactCompilation KonigLayers

noncomputable section

/-! ### `SU(2)` matrices -/

/-- `SU(2)`: a unitary `2 × 2` matrix with determinant one. The repository writes unitarity as `Uᴴ * U = 1`. -/
def IsSU2 (U : Matrix2) : Prop := Uᴴ * U = 1 ∧ U.det = 1

lemma isSU2_one : IsSU2 (1 : Matrix2) := ⟨by simp, by simp⟩

lemma conj_exp_mul_I (r : ℝ) :
    conj (Complex.exp (((r : ℝ) : ℂ) * Complex.I)) * Complex.exp (((r : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, normSq_exp_mul_I]
  rfl

/-- A `2 × 2` matrix whose diagonal entries are `e^{ia}`, `e^{ib}` with `a + b = 0`, and whose off-diagonal
entries are zero, is in `SU(2)`. -/
lemma isSU2_of_diag_exp (M : Matrix2) (a b : ℝ) (hab : a + b = 0)
    (h00 : M 0 0 = Complex.exp (((a : ℝ) : ℂ) * Complex.I))
    (h11 : M 1 1 = Complex.exp (((b : ℝ) : ℂ) * Complex.I)) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) :
    IsSU2 M := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
      show conj (M 0 0) * M 0 0 + conj (M 1 0) * M 1 0 = 1
      rw [h00, h10]
      simp [conj_exp_mul_I]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
      show conj (M 0 0) * M 0 1 + conj (M 1 0) * M 1 1 = 0
      rw [h01, h10, map_zero, zero_mul, mul_zero]
      simp
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
      show conj (M 0 1) * M 0 0 + conj (M 1 1) * M 1 0 = 0
      rw [h01, h10, map_zero, zero_mul, mul_zero]
      simp
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
      show conj (M 0 1) * M 0 1 + conj (M 1 1) * M 1 1 = 1
      rw [h01, h11, map_zero, zero_mul, zero_add, conj_exp_mul_I]
  · rw [Matrix.det_fin_two, h00, h11, h01, h10, ← Complex.exp_add]
    have hz : (((a : ℝ) : ℂ)) * Complex.I + (((b : ℝ) : ℂ)) * Complex.I = 0 := by
      rw [← add_mul, ← Complex.ofReal_add, hab]
      simp
    rw [hz]
    simp

lemma rzMatrix_zero_zero (φ : ℝ) :
    rzMatrix φ 0 0 = Complex.exp ((((φ / 2 : ℝ) : ℝ) : ℂ) * Complex.I) := by
  simp only [rzMatrix]
  rw [Complex.exp_mul_I]
  simp

lemma rzMatrix_one_one (φ : ℝ) :
    rzMatrix φ 1 1 = Complex.exp ((((-(φ / 2 : ℝ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
  simp only [rzMatrix]
  rw [Complex.exp_mul_I]
  simp
  ring

lemma rzMatrix_zero_one (φ : ℝ) : rzMatrix φ 0 1 = 0 := by simp [rzMatrix]

lemma rzMatrix_one_zero (φ : ℝ) : rzMatrix φ 1 0 = 0 := by simp [rzMatrix]

/-- The `RZ` matrix is in `SU(2)`. -/
lemma isSU2_rzMatrix (φ : ℝ) : IsSU2 (rzMatrix φ) :=
  isSU2_of_diag_exp (rzMatrix φ) (φ / 2) (-(φ / 2)) (by ring) (rzMatrix_zero_zero φ) (rzMatrix_one_one φ)
    (rzMatrix_zero_one φ) (rzMatrix_one_zero φ)

/-- The `SU(2)` matrix whose first column is `(a, b)`: it sends `|0⟩` to `a|0⟩ + b|1⟩`. -/
def prepMatrix (a b : ℂ) : Matrix2 :=
  fun i j => if j = 0 then (if i = 0 then a else b) else (if i = 0 then -conj b else conj a)

lemma prepMatrix_zero_zero (a b : ℂ) : prepMatrix a b 0 0 = a := by simp [prepMatrix]

lemma prepMatrix_one_zero (a b : ℂ) : prepMatrix a b 1 0 = b := by simp [prepMatrix]

lemma prepMatrix_zero_one (a b : ℂ) : prepMatrix a b 0 1 = -conj b := by simp [prepMatrix]

lemma prepMatrix_one_one (a b : ℂ) : prepMatrix a b 1 1 = conj a := by simp [prepMatrix]

lemma isSU2_prepMatrix {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1) : IsSU2 (prepMatrix a b) := by
  have key : conj a * a + conj b * b = 1 := by
    have h' : (((Complex.normSq a + Complex.normSq b : ℝ) : ℝ) : ℂ) = 1 := by exact_mod_cast h
    push_cast at h'
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self] at h'
    exact h'
  have key' : a * conj a + b * conj b = 1 := by
    rw [Complex.mul_conj a, Complex.mul_conj b]
    exact_mod_cast h
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
      show conj (prepMatrix a b 0 0) * prepMatrix a b 0 0 + conj (prepMatrix a b 1 0) * prepMatrix a b 1 0 = 1
      rw [prepMatrix_zero_zero, prepMatrix_one_zero]
      exact key
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
      show conj (prepMatrix a b 0 0) * prepMatrix a b 0 1 + conj (prepMatrix a b 1 0) * prepMatrix a b 1 1 = 0
      rw [prepMatrix_zero_zero, prepMatrix_zero_one, prepMatrix_one_zero, prepMatrix_one_one]
      ring
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
      show conj (prepMatrix a b 0 1) * prepMatrix a b 0 0 + conj (prepMatrix a b 1 1) * prepMatrix a b 1 0 = 0
      rw [prepMatrix_zero_one, prepMatrix_zero_zero, prepMatrix_one_one, prepMatrix_one_zero,
        map_neg]
      simp only [Complex.conj_conj]
      ring
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
      show conj (prepMatrix a b 0 1) * prepMatrix a b 0 1 + conj (prepMatrix a b 1 1) * prepMatrix a b 1 1 = 1
      rw [prepMatrix_zero_one, prepMatrix_one_one, map_neg, neg_mul_neg]
      simp only [Complex.conj_conj]
      rw [add_comm]
      exact key'
  · rw [Matrix.det_fin_two, prepMatrix_zero_zero, prepMatrix_one_one, prepMatrix_zero_one,
    prepMatrix_one_zero]
    have hb : conj b * b = (((Complex.normSq b : ℝ) : ℝ) : ℂ) :=
      (Complex.normSq_eq_conj_mul_self (z := b)).symm
    have hnb : -conj b * b = -(((Complex.normSq b : ℝ) : ℝ) : ℂ) := by
      rw [neg_mul, hb]
    rw [Complex.mul_conj a, hnb, sub_neg_eq_add]
    exact_mod_cast h

/-! ### Product states and single-qubit layers -/

/-- The state `|0⋯0⟩`, as a product state. -/
def zeroState (n : ℕ) : State n := localProductState (fun _ b => if b then 0 else 1)

lemma update_eq_self_of {α : Type*} {β : α → Type*} [DecidableEq α] (x : ∀ a, β a) (i : α) (b : β i)
    (h : x i = b) : Function.update x i b = x := by
  funext p
  by_cases hp : p = i
  · subst hp
    simp [h]
  · simp [hp]

/-- A single-qubit gate on a product state replaces that qubit's factor. -/
lemma apply1q_localProductState {n : ℕ} (U : Matrix2) (q : Fin n) (u : Fin n → Bool → ℂ) :
    apply1q U q (localProductState u) =
      localProductState (fun p b => if p = q then ∑ c : Bool, U (bitIdx b) (bitIdx c) * u q c else u p b) := by
  funext x
  unfold apply1q localProductState
  have key : ∀ (f : Fin n → ℂ), (∀ p ≠ q, f p = u p (x p)) →
      ∏ p, f p = (∏ p ∈ Finset.univ \ {q}, u p (x p)) * f q := by
    intro f hf
    rw [Finset.prod_eq_prod_sdiff_singleton_mul (Finset.mem_univ q) f]
    refine congrArg (fun s => s * f q) (Finset.prod_congr rfl fun p hp => hf p fun hpq => ?_)
    exact (Finset.mem_sdiff.mp hp).2 (by rw [hpq]; exact Finset.mem_singleton_self q)
  have hupd : ∀ (b : Bool) (p : Fin n), p ≠ q → u p (Function.update x q b p) = u p (x p) := fun b p hpq => by
    rw [Function.update_of_ne hpq]
  have hRHS : ∏ p, (if p = q then ∑ c : Bool, U (bitIdx (x p)) (bitIdx c) * u q c else u p (x p)) =
      (∏ p ∈ Finset.univ \ {q}, u p (x p)) * ∑ b : Bool, U (bitIdx (x q)) (bitIdx b) * u q b := by
    rw [key _ (fun p hpq => by simp only [hpq, ite_false])]
    simp only [ite_true]
  rw [hRHS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [key (fun p => u p (Function.update x q b p)) (hupd b)]
  rw [show u q (Function.update x q b q) = u q b from by rw [Function.update_self]]
  ring

lemma foldr_apply1q_localProductState {n : ℕ} : ∀ (L : List (Fin n)) (U : Fin n → Matrix2)
    (u : Fin n → Bool → ℂ), L.Nodup →
    (L.foldr (fun q acc => apply1q (U q) q acc) (localProductState u)) =
      localProductState (fun p b => if p ∈ L then ∑ c : Bool, U p (bitIdx b) (bitIdx c) * u p c else u p b)
  | [], _, _, _ => by simp
  | q :: L, U, u, hnd => by
    obtain ⟨hqL, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.foldr_cons, foldr_apply1q_localProductState L U u hnd', apply1q_localProductState]
    have e : (fun p b => if p = q then
          (∑ c : Bool, U q (bitIdx b) (bitIdx c) *
            (if q ∈ L then ∑ c' : Bool, U q (bitIdx c) (bitIdx c') * u q c' else u q c))
        else (if p ∈ L then ∑ c : Bool, U p (bitIdx b) (bitIdx c) * u p c else u p b)) =
      fun p b => if p ∈ q :: L then ∑ c : Bool, U p (bitIdx b) (bitIdx c) * u p c else u p b := by
      funext p b
      by_cases hpq : p = q
      · subst hpq
        simp [hqL]
      · simp [hpq, List.mem_cons]
    exact congrArg localProductState e

lemma apply1qLayer_localProductState {n : ℕ} (U : Fin n → Matrix2) (u : Fin n → Bool → ℂ) :
    apply1qLayer U (localProductState u) =
      localProductState (fun p b => ∑ c : Bool, U p (bitIdx b) (bitIdx c) * u p c) := by
  unfold apply1qLayer
  rw [foldr_apply1q_localProductState (List.finRange n) U u (List.nodup_finRange n)]
  refine congrArg localProductState ?_
  funext p b
  have hmem : p ∈ List.finRange n := List.mem_finRange p
  simp only [hmem, ite_true]

/-- The first column of the preparation matrix is the qubit's vector, so the layer prepares the product
state from `|0⋯0⟩`. -/
lemma apply1qLayer_prepMatrix {n : ℕ} (u : Fin n → Bool → ℂ) :
    apply1qLayer (fun p => prepMatrix (u p false) (u p true)) (zeroState n) = localProductState u := by
  unfold zeroState
  rw [apply1qLayer_localProductState]
  refine congrArg localProductState ?_
  funext p b
  cases b <;> simp [prepMatrix, bitIdx]

/-- A diagonal single-qubit gate multiplies the amplitude by its diagonal entry. -/
lemma apply1q_diag {n : ℕ} (U : Matrix2) (h01 : U 0 1 = 0) (h10 : U 1 0 = 0) (i : Fin n) (ψ : State n)
    (x : BitString n) : apply1q U i ψ x = U (bitIdx (x i)) (bitIdx (x i)) * ψ x := by
  unfold apply1q
  cases hxi : x i
  · simp only [bitIdx_false, Fintype.sum_bool, h01, bitIdx_true, zero_mul, zero_add]
    rw [update_eq_self_of x i false hxi]
  · simp only [bitIdx_true, Fintype.sum_bool, h10, bitIdx_false, zero_mul, add_zero]
    rw [update_eq_self_of x i true hxi]

lemma foldr_apply1q_diag {n : ℕ} : ∀ (L : List (Fin n)) (U : Fin n → Matrix2) (ψ : State n) (x : BitString n),
    (∀ q, U q 0 1 = 0 ∧ U q 1 0 = 0) → L.Nodup →
    (L.foldr (fun q acc => apply1q (U q) q acc) ψ) x =
      (∏ q ∈ L.toFinset, U q (bitIdx (x q)) (bitIdx (x q))) * ψ x
  | [], _, _, _, _, _ => by simp
  | q :: L, U, ψ, x, hd, hnd => by
    obtain ⟨hqL, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨h01, h10⟩ := hd q
    have hmem : q ∉ L.toFinset := fun hq => hqL (List.mem_toFinset.mp hq)
    rw [List.foldr_cons, apply1q_diag (U q) h01 h10, foldr_apply1q_diag L U ψ x hd hnd',
      List.toFinset_cons, Finset.prod_insert hmem, mul_assoc]

lemma finRange_toFinset {n : ℕ} : (List.finRange n).toFinset = Finset.univ := by
  ext x
  simp

lemma apply1qLayer_rzMatrix {n : ℕ} (g : Fin n → ℝ) (ψ : State n) :
    apply1qLayer (fun k => rzMatrix (g k)) ψ = applyLayer (rzLayer g) ψ := by
  funext x
  unfold apply1qLayer
  rw [foldr_apply1q_diag (List.finRange n) _ ψ x (fun k => ⟨rzMatrix_zero_one _, rzMatrix_one_zero _⟩)
    (List.nodup_finRange n), finRange_toFinset]
  have hc : ∀ k : Fin n, rzMatrix (g k) (bitIdx (x k)) (bitIdx (x k)) = rzPhase k (g k) x := by
    intro k
    cases hxk : x k
    · rw [bitIdx_false, rzMatrix_zero_zero]
      simp [rzPhase, sgn, hxk]
    · rw [bitIdx_true, rzMatrix_one_one]
      have hcast : (((-(g k / 2 : ℝ) : ℝ) : ℝ) : ℂ) * Complex.I =
          (((sgn (x k) * (g k / 2) : ℝ) : ℝ) : ℂ) * Complex.I := by
        simp only [sgn, hxk, ite_true]
        push_cast
        ring
      rw [rzPhase, hcast]
  rw [Finset.prod_congr rfl (fun k _ => hc k)]
  exact (applyLayer_rzLayer_mul g ψ x).symm

lemma apply1q_one {n : ℕ} (i : Fin n) (ψ : State n) : apply1q (1 : Matrix2) i ψ = ψ := by
  funext x
  unfold apply1q
  rw [Fintype.sum_eq_single (x i)]
  · simp
  · intro b hb
    have hb' : bitIdx (x i) ≠ bitIdx b := fun h => hb (bitIdx_injective h).symm
    simp [hb']

lemma foldr_apply1q_one {n : ℕ} : ∀ (L : List (Fin n)) (ψ : State n),
    (L.foldr (fun q acc => apply1q (1 : Matrix2) q acc) ψ) = ψ
  | [], _ => rfl
  | q :: L, ψ => by rw [List.foldr_cons, foldr_apply1q_one L, apply1q_one]

lemma apply1qLayer_one {n : ℕ} (ψ : State n) : apply1qLayer (fun _ => (1 : Matrix2)) ψ = ψ :=
  foldr_apply1q_one (List.finRange n) ψ

/-! ### The classes `F_CZ_SU2(L)` and `F_CP(L)` -/

/-- The circuit `U^{(L)} CZ_{M_{L-1}} ⋯ U^{(1)} CZ_{M_0} U^{(0)} |0^n⟩`, read from the state
`ψ₀ = U^{(0)}|0^n⟩`: each `CZ` layer is followed by one single-qubit layer, the last element of `Us` being
the final single-qubit layer. With no `CZ` layer, `Us` is empty and `ψ₀` is the state. -/
def czSu2From {n : ℕ} (ψ₀ : State n) : (Ms : List (Finset (Fin n × Fin n))) → (Us : List (Fin n → Matrix2)) →
    State n
  | [], [] => ψ₀
  | [], [U] => apply1qLayer U ψ₀
  | [], _ => ψ₀
  | M :: Ms, [] => applyCZLayer M (czSu2From ψ₀ Ms [])
  | M :: Ms, U :: Us => czSu2From (apply1qLayer U (applyCZLayer M ψ₀)) Ms Us

/-- `F_CZ_SU2(L)` for `n` qubits: the outcome distributions `q` in the computational basis, after the fixed
readout `H^{⊗n}`, of `U^{(L)} CZ_{M_{L-1}} ⋯ U^{(1)} CZ_{M_0} U^{(0)} |0^n⟩` with `L` matching layers and
`L + 1` product layers of `SU(2)` gates. -/
def FCZSU2 {n : ℕ} (L : ℕ) : Set (BitString n → ℝ) := {q |
  ∃ (U₀ : Fin n → Matrix2) (Us : List (Fin n → Matrix2)) (Ms : List (Finset (Fin n × Fin n))),
    Ms.length = L ∧ Us.length = L ∧ (∀ i, IsSU2 (U₀ i)) ∧ (∀ U ∈ Us, ∀ i, IsSU2 (U i)) ∧
    (∀ M ∈ Ms, matching M) ∧
    ∀ x, q x = prob (applyLayer (hadamardLayer n) (czSu2From (apply1qLayer U₀ (zeroState n)) Ms Us)) x }

/-- The layer of `CPhase(θ)` gates on the edges of `M`. -/
def cpLayerOf {n : ℕ} (M : Finset (Fin n × Fin n)) (θ : ℝ) : Layer n :=
  M.toList.map (fun e => Gate.CPhase e.1 e.2 θ)

/-- The same circuit as `czSu2From`, with `CPhase(θ_j)` in layer `j` instead of `CZ`. -/
def cpFrom {n : ℕ} (ψ₀ : State n) : (Ms : List (Finset (Fin n × Fin n))) → (θs : List ℝ) →
    (Us : List (Fin n → Matrix2)) → State n
  | [], [], [] => ψ₀
  | [], [], [U] => apply1qLayer U ψ₀
  | M :: Ms, θ :: θs, [] => applyLayer (cpLayerOf M θ) (cpFrom ψ₀ Ms θs [])
  | M :: Ms, θ :: θs, U :: Us => cpFrom (apply1qLayer U (applyLayer (cpLayerOf M θ) ψ₀)) Ms θs Us
  | _, _, _ => ψ₀

/-- `F_CP(L)`: as `F_CZ_SU2(L)` with `CZ` replaced by `CPhase(θ)`, one free angle per layer. -/
def FCP {n : ℕ} (L : ℕ) : Set (BitString n → ℝ) := {q |
  ∃ (U₀ : Fin n → Matrix2) (Us : List (Fin n → Matrix2)) (Ms : List (Finset (Fin n × Fin n))) (θs : List ℝ),
    Ms.length = L ∧ Us.length = L ∧ θs.length = L ∧ (∀ i, IsSU2 (U₀ i)) ∧ (∀ U ∈ Us, ∀ i, IsSU2 (U i)) ∧
    (∀ M ∈ Ms, matching M) ∧
    ∀ x, q x = prob (applyLayer (hadamardLayer n) (cpFrom (apply1qLayer U₀ (zeroState n)) Ms θs Us)) x }

lemma applyLayer_map_CPhase_mul {n : ℕ} : ∀ (L : List (Fin n × Fin n)) (θ : ℝ) (ψ : State n)
    (x : BitString n), L.Nodup →
    applyLayer (L.map (fun e => Gate.CPhase e.1 e.2 θ)) ψ x = (∏ e ∈ L.toFinset, cpFactor e.1 e.2 θ x) * ψ x
  | [], _, _, _, _ => by simp [applyLayer]
  | e :: L, θ, ψ, x, hnd => by
    obtain ⟨heL, hnd'⟩ := List.nodup_cons.mp hnd
    show applyCPhase e.1 e.2 θ (applyLayer (L.map (fun e => Gate.CPhase e.1 e.2 θ)) ψ) x = _
    rw [applyCPhase_mul, applyLayer_map_CPhase_mul L θ ψ x hnd', List.toFinset_cons, Finset.prod_insert]
    · show cpFactor e.1 e.2 θ x * ((∏ f ∈ L.toFinset, cpFactor f.1 f.2 θ x) * ψ x) = _
      ring
    · exact fun h => heL (List.mem_toFinset.mp h)

lemma applyLayer_cpLayerOf {n : ℕ} (M : Finset (Fin n × Fin n)) (θ : ℝ) (ψ : State n) :
    applyLayer (cpLayerOf M θ) ψ = fun x => (∏ e ∈ M, cpFactor e.1 e.2 θ x) * ψ x := by
  funext x
  unfold cpLayerOf
  rw [applyLayer_map_CPhase_mul _ θ ψ x (Finset.nodup_toList M), Finset.toList_toFinset]

/-- `CPhase(π)` is `CZ`, layer by layer. -/
lemma applyLayer_cpLayerOf_pi {n : ℕ} (M : Finset (Fin n × Fin n)) (ψ : State n) :
    applyLayer (cpLayerOf M Real.pi) ψ = applyCZLayer M ψ := by
  rw [applyLayer_cpLayerOf]
  funext x
  unfold applyCZLayer czPhase
  exact congrArg (fun s => s * ψ x) (Finset.prod_congr rfl
    (fun (e : Fin n × Fin n) (_ : e ∈ M) =>
      cpFactor_eq_czFactor_of_exp e.1 e.2 Real.pi x Complex.exp_pi_mul_I))

lemma cpFrom_pi_eq_czSu2From {n : ℕ} : ∀ (Ms : List (Finset (Fin n × Fin n))) (ψ₀ : State n)
    (Us : List (Fin n → Matrix2)),
    cpFrom ψ₀ Ms (List.replicate Ms.length Real.pi) Us = czSu2From ψ₀ Ms Us
  | [], _, [] => rfl
  | [], _, [_] => rfl
  | [], _, _ :: _ :: _ => rfl
  | M :: Ms, ψ₀, [] => by
    simp only [cpFrom, czSu2From, List.length_cons, List.replicate_succ]
    rw [applyLayer_cpLayerOf_pi, cpFrom_pi_eq_czSu2From Ms ψ₀ []]
  | M :: Ms, ψ₀, U :: Us => by
    simp only [cpFrom, czSu2From, List.length_cons, List.replicate_succ]
    rw [applyLayer_cpLayerOf_pi, cpFrom_pi_eq_czSu2From Ms _ Us]

theorem FCZSU2_subset_FCP {n L : ℕ} {q : BitString n → ℝ} (h : FCZSU2 L q) : FCP L q := by
  obtain ⟨U₀, Us, Ms, hL, hU, h0, h1, h2, hq⟩ := h
  refine ⟨U₀, Us, Ms, List.replicate Ms.length Real.pi, hL, hU, List.length_replicate.trans hL, h0, h1, h2,
    ?_⟩
  intro x
  rw [cpFrom_pi_eq_czSu2From]
  exact hq x

lemma czSu2From_replicate_one {n : ℕ} : ∀ (M : Finset (Fin n × Fin n))
    (Ms : List (Finset (Fin n × Fin n))) (ψ₀ : State n) (R : Fin n → Matrix2),
    czSu2From ψ₀ (M :: Ms) (List.replicate Ms.length (fun _ : Fin n => (1 : Matrix2)) ++ [R]) =
      apply1qLayer R (applyCZLayers (M :: Ms) ψ₀)
  | _, [], _, _ => rfl
  | M, M' :: Ms, ψ₀, R => by
    show czSu2From (apply1qLayer (fun _ : Fin n => (1 : Matrix2)) (applyCZLayer M ψ₀)) (M' :: Ms)
        (List.replicate Ms.length (fun _ : Fin n => (1 : Matrix2)) ++ [R]) = _
    rw [apply1qLayer_one, czSu2From_replicate_one M' Ms _ R]
    rfl

/-! ### The quench distribution is in the classes -/

/-- The quench distribution of the source: product state, the `ZZ` rotations on the edges of `E`, the field
`RZ` gates `h`, readout in the `X` basis (`H^{⊗n}`, then the computational basis). -/
def quenchDist {n : ℕ} (E : Finset (Fin n × Fin n × ℝ)) (h : Fin n → ℝ) (u : Fin n → Bool → ℂ) :
    BitString n → ℝ :=
  fun x => prob (applyLayer (hadamardLayer n) (applyLayer (rzLayer h) (applyZZLayer E (localProductState u)))) x

/-- **Membership.** If the quench edges split into pairwise disjoint matchings `M :: Ms`, the quench
distribution is in `F_CZ_SU2(length + 1)` and in `F_CP(length + 1)`. The member is explicit: the first layer
prepares the product state, the layers between the `CZ` layers are the identity, the last layer is one `RZ`
per qubit with the summed angle. -/
theorem quench_mem {n : ℕ} (E : Finset (Fin n × Fin n × ℝ))
    (hE : ∀ e ∈ E, e.2.2 = Real.pi / 2 ∨ e.2.2 = -(Real.pi / 2))
    (hInj : Set.InjOn (fun e : Fin n × Fin n × ℝ => (e.1, e.2.1)) E)
    (h : Fin n → ℝ) (u : Fin n → Bool → ℂ) (hu : ∀ i, Complex.normSq (u i false) + Complex.normSq (u i true) = 1)
    (M : Finset (Fin n × Fin n)) (Ms : List (Finset (Fin n × Fin n))) (hm : ∀ T ∈ M :: Ms, matching T)
    (hd : List.Pairwise (fun a b => Disjoint a b) (M :: Ms))
    (hU : E.image (fun e => (e.1, e.2.1)) = (M :: Ms).foldr (fun S acc => S ∪ acc) ∅) :
    quenchDist E h u ∈ FCZSU2 (Ms.length + 1) ∧ quenchDist E h u ∈ FCP (Ms.length + 1) := by
  have hq : ∀ x, quenchDist E h u x =
      prob (applyLayer (hadamardLayer n)
        (apply1qLayer (fun k => rzMatrix (rzAngle E k + h k)) (applyCZLayers (M :: Ms) (localProductState u)))) x := by
    have hprep : localProductState u =
        apply1qLayer (fun p => prepMatrix (u p false) (u p true)) (zeroState n) :=
      (apply1qLayer_prepMatrix u).symm
    intro x
    unfold quenchDist
    rw [hprep, apply1qLayer_rzMatrix]
    exact (p9_17 E hE hInj h _ (M :: Ms) hU hd).2.1 x
  have hc : czSu2From (apply1qLayer (fun p => prepMatrix (u p false) (u p true)) (zeroState n)) (M :: Ms)
        (List.replicate Ms.length (fun _ : Fin n => (1 : Matrix2)) ++
          [fun k => rzMatrix (rzAngle E k + h k)]) =
      apply1qLayer (fun k => rzMatrix (rzAngle E k + h k)) (applyCZLayers (M :: Ms) (localProductState u)) := by
    rw [czSu2From_replicate_one, apply1qLayer_prepMatrix]
  have hmid : ∀ U ∈ List.replicate Ms.length (fun _ : Fin n => (1 : Matrix2)) ++
      [fun k => rzMatrix (rzAngle E k + h k)], ∀ i, IsSU2 (U i) := by
    intro U hUin
    rcases List.mem_append.mp hUin with h1 | h2
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h1
      exact fun i => isSU2_one
    · rw [List.mem_singleton.mp h2]
      exact fun i => isSU2_rzMatrix _
  refine ⟨⟨fun p => prepMatrix (u p false) (u p true),
      (List.replicate Ms.length (fun _ : Fin n => (1 : Matrix2)) ++
        [fun k => rzMatrix (rzAngle E k + h k)]), M :: Ms, List.length_cons, by simp,
      fun p => isSU2_prepMatrix (hu p), hmid, hm, ?_⟩,
    ⟨fun p => prepMatrix (u p false) (u p true),
      (List.replicate Ms.length (fun _ : Fin n => (1 : Matrix2)) ++
        [fun k => rzMatrix (rzAngle E k + h k)]), M :: Ms, List.replicate (M :: Ms).length Real.pi,
      List.length_cons, by simp, List.length_replicate.trans List.length_cons,
      fun p => isSU2_prepMatrix (hu p), hmid, hm, ?_⟩⟩
  · intro x
    rw [hq x]
    exact congrArg (fun s => prob (applyLayer (hadamardLayer n) s) x) hc.symm
  · intro x
    rw [hq x, cpFrom_pi_eq_czSu2From]
    exact congrArg (fun s => prob (applyLayer (hadamardLayer n) s) x) hc.symm

lemma quench_mem_zero {n : ℕ} (E : Finset (Fin n × Fin n × ℝ)) (hE : E = ∅) (h : Fin n → ℝ)
    (u : Fin n → Bool → ℂ) (hu : ∀ i, Complex.normSq (u i false) + Complex.normSq (u i true) = 1) :
    quenchDist E h u ∈ FCZSU2 0 ∧ quenchDist E h u ∈ FCP 0 := by
  have hv0 : ∀ p, (∑ c : Bool, rzMatrix (h p) (bitIdx false) (bitIdx c) * u p c) =
      rzMatrix (h p) 0 0 * u p false := by
    intro p
    rw [Fintype.sum_bool, bitIdx_false, bitIdx_true, rzMatrix_zero_one, zero_mul, zero_add]
  have hv1 : ∀ p, (∑ c : Bool, rzMatrix (h p) (bitIdx true) (bitIdx c) * u p c) =
      rzMatrix (h p) 1 1 * u p true := by
    intro p
    rw [Fintype.sum_bool, bitIdx_false, bitIdx_true, rzMatrix_one_zero, zero_mul, add_zero]
  have hvn : ∀ p, Complex.normSq (∑ c : Bool, rzMatrix (h p) (bitIdx false) (bitIdx c) * u p c) +
      Complex.normSq (∑ c : Bool, rzMatrix (h p) (bitIdx true) (bitIdx c) * u p c) = 1 := by
    intro p
    rw [hv0, hv1, Complex.normSq_mul, Complex.normSq_mul, rzMatrix_zero_zero, rzMatrix_one_one,
      normSq_exp_mul_I, normSq_exp_mul_I, one_mul, one_mul]
    exact hu p
  have hstate : applyLayer (rzLayer h) (applyZZLayer E (localProductState u)) =
      apply1qLayer (fun p => prepMatrix (∑ c : Bool, rzMatrix (h p) (bitIdx false) (bitIdx c) * u p c)
        (∑ c : Bool, rzMatrix (h p) (bitIdx true) (bitIdx c) * u p c)) (zeroState n) := by
    rw [apply1qLayer_prepMatrix (u := fun p b => ∑ c : Bool, rzMatrix (h p) (bitIdx b) (bitIdx c) * u p c)]
    have hE' : applyZZLayer E (localProductState u) = localProductState u := by
      rw [hE]
      funext y
      simp [applyZZLayer]
    rw [hE', ← apply1qLayer_rzMatrix]
    exact apply1qLayer_localProductState (fun k => rzMatrix (h k)) u
  have hprob : ∀ x, quenchDist E h u x =
      prob (applyLayer (hadamardLayer n)
        (apply1qLayer (fun p => prepMatrix (∑ c : Bool, rzMatrix (h p) (bitIdx false) (bitIdx c) * u p c)
          (∑ c : Bool, rzMatrix (h p) (bitIdx true) (bitIdx c) * u p c)) (zeroState n))) x := by
    intro x
    unfold quenchDist
    rw [hstate]
  exact ⟨⟨fun p => prepMatrix (∑ c : Bool, rzMatrix (h p) (bitIdx false) (bitIdx c) * u p c)
      (∑ c : Bool, rzMatrix (h p) (bitIdx true) (bitIdx c) * u p c), [], [], rfl, rfl,
      fun p => isSU2_prepMatrix (hvn p), by simp, by simp,
      fun x => by simp only [czSu2From]; exact hprob x⟩,
    ⟨fun p => prepMatrix (∑ c : Bool, rzMatrix (h p) (bitIdx false) (bitIdx c) * u p c)
      (∑ c : Bool, rzMatrix (h p) (bitIdx true) (bitIdx c) * u p c), [], [], [], rfl, rfl, rfl,
      fun p => isSU2_prepMatrix (hvn p), by simp, by simp,
      fun x => by simp only [cpFrom]; exact hprob x⟩⟩

/-! ### From a cover by matchings to a partition -/

section Partition

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
lemma matching_of_subset {M N : Finset (V × V)} (hM : matching M) (h : N ⊆ M) : matching N :=
  fun e he f hf hsh => hM e (h he) f (h hf) hsh

/-- Turns a list of edge sets into a list of the same length and with the same union that is pairwise
disjoint: each set gives up the edges already taken by the sets after it. -/
def dedup : List (Finset (V × V)) → List (Finset (V × V))
  | [] => []
  | L :: Ls => (L \ (dedup Ls).foldr (fun S acc => S ∪ acc) ∅) :: dedup Ls

lemma dedup_length : ∀ Ls : List (Finset (V × V)), (dedup Ls).length = Ls.length
  | [] => rfl
  | _ :: Ls => by simp [dedup, dedup_length Ls]

lemma dedup_foldr : ∀ Ls : List (Finset (V × V)),
    (dedup Ls).foldr (fun S acc => S ∪ acc) ∅ = Ls.foldr (fun S acc => S ∪ acc) ∅
  | [] => rfl
  | L :: Ls => by
    simp only [dedup, List.foldr_cons, dedup_foldr Ls]
    ext a
    simp

lemma dedup_sub : ∀ (Ls : List (Finset (V × V))) (M : Finset (V × V)), M ∈ dedup Ls → ∃ L ∈ Ls, M ⊆ L
  | [], _, h => absurd h (by simp [dedup])
  | L :: Ls, M, h => by
    rcases List.mem_cons.mp h with h | h
    · refine ⟨L, List.mem_cons_self, ?_⟩
      rw [h]
      exact Finset.sdiff_subset
    · obtain ⟨L', hL', hsub⟩ := dedup_sub Ls M h
      exact ⟨L', by simp [hL'], hsub⟩

lemma dedup_subset_foldr : ∀ (Ls : List (Finset (V × V))) (M : Finset (V × V)), M ∈ dedup Ls →
    M ⊆ Ls.foldr (fun S acc => S ∪ acc) ∅
  | [], _, h => absurd h (by simp [dedup])
  | L :: Ls, M, h => by
    rcases List.mem_cons.mp h with h | h
    · rw [List.foldr_cons, h]
      exact Finset.sdiff_subset.trans (by simp)
    · exact (dedup_subset_foldr Ls M h).trans (by simp)

lemma dedup_pairwise : ∀ Ls : List (Finset (V × V)),
    List.Pairwise (fun a b => Disjoint a b) (dedup Ls)
  | [] => List.Pairwise.nil
  | L :: Ls => by
    simp only [dedup]
    rw [List.pairwise_cons]
    refine ⟨?_, dedup_pairwise Ls⟩
    intro M hM
    refine (Finset.disjoint_left).2 ?_
    intro a haL haM
    have hsub := dedup_subset_foldr Ls M hM haM
    rw [← dedup_foldr Ls] at hsub
    exact (Finset.mem_sdiff.mp haL).2 hsub

/-- The union of a list of edge sets, written as the union of the corresponding finite set. -/
lemma foldr_union_eq_sup_toFinset (Ls : List (Finset (V × V))) :
    Ls.foldr (fun S acc => S ∪ acc) ∅ = Ls.toFinset.sup id := List.foldr_sup_eq_sup_toFinset Ls

omit [DecidableEq V] in
lemma toFinset_map_eq_image {W : Type*} [DecidableEq W] (S : Finset (Finset (V × V)))
    (g : Finset (V × V) → W) : (S.toList.map g).toFinset = S.image g := by
  ext x
  simp

lemma toFinset_map_eq_image_list {W : Type*} [DecidableEq W] (Ls : List (Finset (V × V)))
    (g : Finset (V × V) → W) : (Ls.map g).toFinset = Ls.toFinset.image g := by
  ext x
  simp

omit [DecidableEq V] in
lemma sup_image_eq {V' : Type*} [DecidableEq V'] (S : Finset (Finset (V × V)))
    (g : Finset (V × V) → Finset (V' × V')) : (S.image g).sup id = S.sup g := by
  rw [Finset.sup_image]
  rfl

lemma sup_inter_eq (S : Finset (Finset (V × V))) (T : Finset (V × V)) :
    S.sup (fun L => L ∩ T) = S.sup id ∩ T := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert L S _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih]
    show L ∩ T ∪ S.sup id ∩ T = (L ∪ S.sup id) ∩ T
    ext a
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto

lemma sup_image {V' : Type*} [DecidableEq V'] (S : Finset (Finset (V × V))) (f : V × V → V' × V') :
    S.sup (fun L => L.image f) = (S.sup id).image f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert L S _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    show Finset.image f L ∪ S.sup (fun L => Finset.image f L) = Finset.image f (L ∪ S.sup id)
    rw [Finset.image_union, ih]

omit [DecidableEq V] in
lemma matching_image {V' : Type*} [DecidableEq V'] {r : V → V'} (hr : Function.Injective r)
    {M : Finset (V × V)} (hm : matching M) : matching (M.image (fun e => (r e.1, r e.2))) := by
  intro e he f hf hsh
  obtain ⟨e', he'M, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨f', hf'M, rfl⟩ := Finset.mem_image.mp hf
  have hef : e' = f' :=
    hm e' he'M f' hf'M (by
      dsimp only at hsh
      rcases hsh with h | h | h | h
      · exact Or.inl (hr h)
      · exact Or.inr (Or.inl (hr h))
      · exact Or.inr (Or.inr (Or.inl (hr h)))
      · exact Or.inr (Or.inr (Or.inr (hr h))))
  subst hef
  rfl

omit [DecidableEq V] in
lemma disjoint_image {V' : Type*} [DecidableEq V'] {r : V → V'} (hr : Function.Injective r)
    {M N : Finset (V × V)} (h : Disjoint M N) :
    Disjoint (M.image (fun e => (r e.1, r e.2))) (N.image (fun e => (r e.1, r e.2))) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b', hb', hab⟩ := Finset.mem_image.mp hb
  have hab' : b' = a' := Prod.ext (hr (congrArg Prod.fst hab)) (hr (congrArg Prod.snd hab))
  rw [hab'] at hb'
  exact Finset.disjoint_left.mp h ha' hb'

end Partition

/-- **Partition of the target graph.** For every geometry the target graph splits into `Δ(G)` pairwise
disjoint matchings, each inside the target graph, whose union is the target graph. -/
theorem exists_partition (W H : ℕ) :
    ∃ Ms : List (Finset (GridV W H × GridV W H)),
      Ms.length = maxDegree (target W H) ∧ (∀ M ∈ Ms, matching M) ∧
      List.Pairwise (fun a b => Disjoint a b) Ms ∧ (∀ M ∈ Ms, M ⊆ target W H) ∧
      target W H = Ms.foldr (fun S acc => S ∪ acc) ∅ := by
  obtain ⟨S, hS, hm, hcov⟩ := konig_layers W H
  refine ⟨dedup (S.toList.map (fun L => L ∩ target W H)), ?_, ?_, dedup_pairwise _, ?_, ?_⟩
  · rw [dedup_length, List.length_map, Finset.length_toList, hS]
  · intro M hM
    obtain ⟨L', hL', hsub⟩ := dedup_sub _ M hM
    obtain ⟨L, hL, hEq⟩ := List.mem_map.mp hL'
    subst hEq
    exact matching_of_subset (hm L (Finset.mem_toList.mp hL)) (hsub.trans Finset.inter_subset_left)
  · intro M hM
    obtain ⟨L', hL', hsub⟩ := dedup_sub _ M hM
    obtain ⟨L, hL, hEq⟩ := List.mem_map.mp hL'
    subst hEq
    exact hsub.trans Finset.inter_subset_right
  · have e1 := dedup_foldr (S.toList.map (fun L => L ∩ target W H))
    have e2 := foldr_union_eq_sup_toFinset (S.toList.map (fun L => L ∩ target W H))
    have e3 := toFinset_map_eq_image (W := Finset (GridV W H × GridV W H)) S (fun L => L ∩ target W H)
    have e4 := sup_image_eq S (fun L => L ∩ target W H)
    have e5 := sup_inter_eq S (target W H)
    rw [e1, e2, e3, e4, e5]
    exact ((Finset.inter_eq_right).2 hcov).symm

/-- The register: the grid vertices numbered `0, …, W * H - 1`. -/
def gridEnc (W H : ℕ) : GridV W H ≃ Fin (W * H) :=
  Fintype.equivFinOfCardEq (by simp [GridV, Fintype.card_prod])

/-- **Partition on the register.** The same partition after numbering the vertices. -/
theorem exists_partition_fin (W H : ℕ) :
    ∃ Ms : List (Finset (Fin (W * H) × Fin (W * H))),
      Ms.length = maxDegree (target W H) ∧ (∀ M ∈ Ms, matching M) ∧
      List.Pairwise (fun a b => Disjoint a b) Ms ∧
      (target W H).image (fun e => (gridEnc W H e.1, gridEnc W H e.2)) =
        Ms.foldr (fun S acc => S ∪ acc) ∅ := by
  obtain ⟨Ms, hlen, hm, hd, _hsub, hunion⟩ := exists_partition W H
  refine ⟨Ms.map (fun L => L.image (fun e => (gridEnc W H e.1, gridEnc W H e.2))), ?_, ?_, ?_, ?_⟩
  · rw [List.length_map, hlen]
  · intro M hM
    obtain ⟨L, hL, hEq⟩ := List.mem_map.mp hM
    subst hEq
    show matching (L.image (fun e : GridV W H × GridV W H => (gridEnc W H e.1, gridEnc W H e.2)))
    exact matching_image (gridEnc W H).injective (hm L hL)
  · have hp : ∀ (Ls : List (Finset (GridV W H × GridV W H))), List.Pairwise (fun a b => Disjoint a b) Ls →
        List.Pairwise (fun a b => Disjoint a b)
          (Ls.map (fun L => L.image (fun e => (gridEnc W H e.1, gridEnc W H e.2)))) := by
      intro Ls h
      induction h with
      | nil => exact List.Pairwise.nil
      | @cons L Ls hdL _ ih =>
        refine List.Pairwise.cons (fun N' hN' => ?_) ih
        obtain ⟨N, hN, hEq⟩ := List.mem_map.mp hN'
        subst hEq
        exact disjoint_image (gridEnc W H).injective (hdL N hN)
    exact hp Ms hd
  · have e1 := foldr_union_eq_sup_toFinset (Ms.map (fun L : Finset (GridV W H × GridV W H) =>
      L.image (fun e => (gridEnc W H e.1, gridEnc W H e.2))))
    have e2 := toFinset_map_eq_image_list Ms (fun L : Finset (GridV W H × GridV W H) =>
      L.image (fun e : GridV W H × GridV W H => (gridEnc W H e.1, gridEnc W H e.2)))
    have e3 := sup_image_eq Ms.toFinset (fun L : Finset (GridV W H × GridV W H) =>
      L.image (fun e : GridV W H × GridV W H => (gridEnc W H e.1, gridEnc W H e.2)))
    have e4 := sup_image Ms.toFinset (fun e : GridV W H × GridV W H =>
      (gridEnc W H e.1, gridEnc W H e.2))
    have e5 := (foldr_union_eq_sup_toFinset Ms).symm
    rw [e1, e2, e3, e4, e5, hunion]

/-! ### The quench distribution of a geometry -/

/-- The quench edges of the geometry `W × H`: every target edge, with the angle `α`, on the register. -/
def quenchEdges (W H : ℕ) (α : ℝ) : Finset (Fin (W * H) × Fin (W * H) × ℝ) :=
  (target W H).image (fun e => (gridEnc W H e.1, gridEnc W H e.2, α))

lemma quenchEdges_angle (W H : ℕ) (α : ℝ) : ∀ e ∈ quenchEdges W H α, e.2.2 = α := by
  intro e he
  obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
  rfl

lemma quenchEdges_injOn (W H : ℕ) (α : ℝ) :
    Set.InjOn (fun e : Fin (W * H) × Fin (W * H) × ℝ => (e.1, e.2.1)) (quenchEdges W H α) := by
  intro e he f hf h
  obtain ⟨e', he', hEq⟩ := Finset.mem_image.mp he
  obtain ⟨f', hf', hff⟩ := Finset.mem_image.mp hf
  have h' : ((gridEnc W H) e'.1, (gridEnc W H) e'.2) = ((gridEnc W H) f'.1, (gridEnc W H) f'.2) := by
    rw [← hEq, ← hff] at h
    exact h
  have hef : e' = f' :=
    Prod.ext ((gridEnc W H).injective (congrArg Prod.fst h'))
      ((gridEnc W H).injective (congrArg Prod.snd h'))
  rw [← hEq, ← hff, hef]

lemma quenchEdges_image (W H : ℕ) (α : ℝ) :
    (quenchEdges W H α).image (fun e => (e.1, e.2.1)) =
      (target W H).image (fun e => (gridEnc W H e.1, gridEnc W H e.2)) := by
  unfold quenchEdges
  rw [Finset.image_image]
  rfl

/-- **`P9.18` (proposition P14-1).** For every geometry `W × H`: the quench distribution of either hard family
(any normalised product state, either sign of `c_ZZ` through `α = ±π/2`, any field) belongs to
`F_CZ_SU2(Δ(G))` and to `F_CP(Δ(G))`, and `Δ(G) ≤ 3`. -/
theorem p9_18 (W H : ℕ) (α : ℝ) (hα : α = Real.pi / 2 ∨ α = -(Real.pi / 2)) (h : Fin (W * H) → ℝ)
    (u : Fin (W * H) → Bool → ℂ) (hu : ∀ i, Complex.normSq (u i false) + Complex.normSq (u i true) = 1) :
    quenchDist (quenchEdges W H α) h u ∈ FCZSU2 (maxDegree (target W H)) ∧
      quenchDist (quenchEdges W H α) h u ∈ FCP (maxDegree (target W H)) ∧
      maxDegree (target W H) ≤ 3 := by
  obtain ⟨Ms, hlen, hm, hd, hunion⟩ := exists_partition_fin W H
  have hmem : quenchDist (quenchEdges W H α) h u ∈ FCZSU2 (maxDegree (target W H)) ∧
      quenchDist (quenchEdges W H α) h u ∈ FCP (maxDegree (target W H)) := by
    cases Ms with
    | nil =>
      have h0 : target W H = ∅ := by
        have h1 : (target W H).image (fun e : GridV W H × GridV W H =>
            (gridEnc W H e.1, gridEnc W H e.2)) = ∅ := by
          rw [hunion]
          simp
        exact (Finset.image_eq_empty (f := fun e : GridV W H × GridV W H =>
          (gridEnc W H e.1, gridEnc W H e.2)) (s := target W H)).mp h1
      have hdeg : maxDegree (target W H) = 0 := by
        rw [← hlen]
        rfl
      have hE : quenchEdges W H α = ∅ := by
        unfold quenchEdges
        rw [h0]
        simp
      rw [hdeg]
      exact quench_mem_zero (quenchEdges W H α) hE h u hu
    | cons M Ms =>
      have hl : Ms.length + 1 = maxDegree (target W H) := by rw [← hlen]; simp
      rw [← hl]
      exact quench_mem _ (fun e he => by rw [quenchEdges_angle W H α e he]; exact hα)
        (quenchEdges_injOn W H α) h u hu M Ms hm hd
        (by rw [quenchEdges_image, hunion])
  exact ⟨hmem.1, hmem.2, maxDegree_le _ _ (fun v => degree_le_three v)⟩

/-- The seven geometries of the source, as geometry `H × W` in the repository's notation: `Δ(G)` is `2` for
`2×3`, `3×2`, `1×6`, `4×2` and `3` for `3×3`, `4×3`, `4×4` (from `KonigLayers.target_table`); `p9_18` gives
the membership of the quench distribution for each of them. -/
theorem p9_18_seven :
    maxDegree (target 3 2) = 2 ∧ maxDegree (target 2 3) = 2 ∧ maxDegree (target 6 1) = 2 ∧
      maxDegree (target 2 4) = 2 ∧ maxDegree (target 3 3) = 3 ∧ maxDegree (target 3 4) = 3 ∧
      maxDegree (target 4 4) = 3 :=
  ⟨target_table.1.2, target_table.2.1.2, target_table.2.2.1.2, target_table.2.2.2.1.2,
    target_table.2.2.2.2.1.2, target_table.2.2.2.2.2.1.2, target_table.2.2.2.2.2.2.2⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.PatchCompilation
