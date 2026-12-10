/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CrossPairCriterion
import QuantumComplexityTheory.Shallow2DBoundary.OperatorSupport

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The copy-state correction

The source (v19 correction U1) records that the copy state `2^{-k/2} ∑_x |x⟩_A |x⟩_B` is **not** a
counterexample to the completeness of the crossing-pair criterion (`P9.110`):

* an aligned pair `(A i, B i)` is a pure Bell state: its two-site marginal is the rank-one projector
  `|Φ⁺⟩⟨Φ⁺|` (entry `1 / 2` when both assignments are aligned, `0` otherwise), which differs from
  `I / 4`, so the pair does not factorise and the criterion reports `no`;
* a mismatched pair `(A i, B j)`, `i ≠ j`, has marginal `I / 4`;
* the criterion is right: the cut rank across `A | B` is not one.

The copy state is written as a circuit: the graph state of the `k` pairs `(A i, B i)` (a `CZ` on each pair
on top of `|+⟩` on every site), then a Hadamard on every `A` site. Each pair is then `(H ⊗ I) CZ |++⟩`,
which is `(|00⟩ + |11⟩)/√2`.

* `pairEquiv`, `sum_pairEquiv`, `rowOp_pair_apply`, `conjugate_pair`: assignments on a two-site set are
  pairs of bits; conjugation by a gate at one of the two sites, entry by entry.
* `rho_graphState_pair_of_noCrossing`: a two-site set with no crossing edge has marginal
  `(1 / 4) · phaseInside a · phaseInside b`.
* `rho_copyState_aligned_apply`: the aligned pair is the Bell projector, entry by entry.
* `rho_copyState_mismatched`: every mismatched pair has marginal `I / 4`.
* `copiedState_correction`: the facts together with normalisation and `cutRank ≠ 1`.

The rank of the aligned marginal is not stated as a separate theorem; the entry formula shows it is a
rank-one projector.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped _root_.Matrix BigOperators

noncomputable section

/-! ### Two-site sets -/

section Pair

variable {n : ℕ} {u v : Fin n}

/-- The assignments on `{u, v}` are pairs of bits. -/
def pairEquiv (huv : u ≠ v) : (Bool × Bool) ≃ (↥({u, v} : Finset (Fin n)) → Bool) where
  toFun pq := pairAssign u v pq.1 pq.2
  invFun x := (x ⟨u, Finset.mem_insert_self u {v}⟩,
    x ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩)
  left_inv := by
    intro ⟨p, q⟩
    simp [pairAssign_left, pairAssign_right huv]
  right_inv := by
    intro x
    funext y
    show (if (y : Fin n) = u then x ⟨u, Finset.mem_insert_self u {v}⟩
      else x ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩) = x y
    by_cases hy : (y : Fin n) = u
    · rw [ite_eq_left hy]
      exact (congrArg x (Subtype.ext hy)).symm
    · have hv : (y : Fin n) = v := by
        rcases Finset.mem_insert.mp y.2 with h | h
        · exact absurd h hy
        · exact Finset.mem_singleton.mp h
      rw [ite_eq_right hy]
      exact (congrArg x (Subtype.ext hv)).symm

/-- `pairEquiv` in applied form. -/
lemma pairEquiv_apply (huv : u ≠ v) (p q : Bool) :
    pairEquiv huv (p, q) = pairAssign u v p q := rfl

/-- Sums over assignments on `{u, v}` are sums over pairs of bits. -/
lemma sum_pairEquiv (huv : u ≠ v) (f : (↥({u, v} : Finset (Fin n)) → Bool) → ℂ) :
    (∑ x : ↥({u, v} : Finset (Fin n)) → Bool, f x) =
      ∑ pq : Bool × Bool, f (pairAssign u v pq.1 pq.2) :=
  Fintype.sum_equiv (pairEquiv huv).symm f (fun pq => f (pairAssign u v pq.1 pq.2))
    (fun x => (congrArg f ((pairEquiv huv).symm.symm_apply_apply x).symm))

/-- The row operator at `u`, in the `pairAssign` basis. -/
lemma rowOp_pair_apply (huv : u ≠ v) (U : Matrix2) (p q r s : Bool)
    (hu : u ∈ ({u, v} : Finset (Fin n))) :
    rowOp {u, v} ⟨u, hu⟩ U (pairAssign u v p q) (pairAssign u v r s) =
      if s = q then U (bitIdx p) (bitIdx r) else 0 := by
  have hv : v ∈ ({u, v} : Finset (Fin n)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  unfold rowOp
  rw [pairAssign_left, pairAssign_left]
  by_cases hsq : s = q
  · rw [ite_eq_left (fun j hj => by
        have hjv : (j : Fin n) = v := by
          rcases Finset.mem_insert.mp j.2 with h | h
          · exact absurd (Subtype.ext h : j = ⟨u, hu⟩) hj
          · exact Finset.mem_singleton.mp h
        have hj' : j = ⟨v, hv⟩ := Subtype.ext hjv
        subst hj'
        rw [pairAssign_right huv, pairAssign_right huv, hsq]), hsq, ite_eq_left rfl]
  · rw [ite_eq_right (fun hall => hsq (by
        have h := hall ⟨v, hv⟩ (fun hc => huv (congrArg Subtype.val hc).symm)
        rw [pairAssign_right huv, pairAssign_right huv] at h
        exact h)), ite_eq_right hsq]

/-- **Conjugation by a gate at `u`, entry by entry.** For a matrix on `{u, v}` whose entry
`(r s, r' s')` is `c · ph r s · ph r' s'`, the conjugate by a gate at `u` has entry
`∑ r r', U p r · c · ph r q · ph r' q' · star (U p' r')` at `(p q, p' q')`. -/
lemma conjugate_pair (huv : u ≠ v) (U : Matrix2)
    (M : Matrix (↥({u, v} : Finset (Fin n)) → Bool) (↥({u, v} : Finset (Fin n)) → Bool) ℂ)
    (c : ℂ) (ph : Bool → Bool → ℂ)
    (hM : ∀ r s r' s', M (pairAssign u v r s) (pairAssign u v r' s') = c * ph r s * ph r' s')
    (p q p' q' : Bool) (hu : u ∈ ({u, v} : Finset (Fin n))) :
    (rowOp {u, v} ⟨u, hu⟩ U * M * (rowOp {u, v} ⟨u, hu⟩ U)ᴴ)
        (pairAssign u v p q) (pairAssign u v p' q') =
      ∑ r : Bool, ∑ r' : Bool,
        U (bitIdx p) (bitIdx r) * (c * ph r q * ph r' q') * star (U (bitIdx p') (bitIdx r')) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_pairEquiv huv, Fintype.sum_prod_type]
  have stepA : ∀ r' s' : Bool,
      (∑ r : Bool, ∑ s : Bool,
          rowOp {u, v} ⟨u, hu⟩ U (pairAssign u v p q) (pairAssign u v r s) *
            M (pairAssign u v r s) (pairAssign u v r' s')) =
        ∑ r : Bool, U (bitIdx p) (bitIdx r) * (c * ph r q * ph r' s') := by
    intro r' s'
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sum_Bool, rowOp_pair_apply huv U p q r false hu, rowOp_pair_apply huv U p q r true hu,
      hM r false r' s', hM r true r' s']
    cases q <;> simp
  have stepB : ∀ r r' : Bool,
      (∑ s' : Bool, U (bitIdx p) (bitIdx r) * (c * ph r q * ph r' s') *
        star (rowOp {u, v} ⟨u, hu⟩ U (pairAssign u v p' q') (pairAssign u v r' s'))) =
        U (bitIdx p) (bitIdx r) * (c * ph r q * ph r' q') * star (U (bitIdx p') (bitIdx r')) := by
    intro r r'
    rw [sum_Bool, rowOp_pair_apply huv U p' q' r' false hu, rowOp_pair_apply huv U p' q' r' true hu]
    cases q' <;> simp
  have lift1 : ∀ r' s' : Bool,
      (∑ r : Bool, ∑ s : Bool,
          rowOp {u, v} ⟨u, hu⟩ U (pairAssign u v p q) (pairAssign u v r s) *
            M (pairAssign u v r s) (pairAssign u v r' s')) *
        star (rowOp {u, v} ⟨u, hu⟩ U (pairAssign u v p' q') (pairAssign u v r' s')) =
        (∑ r : Bool, U (bitIdx p) (bitIdx r) * (c * ph r q * ph r' s')) *
          star (rowOp {u, v} ⟨u, hu⟩ U (pairAssign u v p' q') (pairAssign u v r' s')) :=
    fun r' s' => congrArg (fun Z : ℂ => Z *
      star (rowOp {u, v} ⟨u, hu⟩ U (pairAssign u v p' q') (pairAssign u v r' s'))) (stepA r' s')
  have lift2 : ∀ r' s' : Bool,
      (∑ r : Bool, U (bitIdx p) (bitIdx r) * (c * ph r q * ph r' s')) *
          star (rowOp {u, v} ⟨u, hu⟩ U (pairAssign u v p' q') (pairAssign u v r' s')) =
        ∑ r : Bool, (U (bitIdx p) (bitIdx r) * (c * ph r q * ph r' s')) *
          star (rowOp {u, v} ⟨u, hu⟩ U (pairAssign u v p' q') (pairAssign u v r' s')) :=
    fun _ _ => Finset.sum_mul _ _ _
  rw [Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ => lift1 r' s',
    Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ => lift2 r' s',
    Finset.sum_congr rfl fun r' _ => Finset.sum_comm,
    Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun r _ => stepB r r']
  exact Finset.sum_comm

/-- **A two-site set with no crossing edge.** The marginal is `(1 / 4) · phaseInside a · phaseInside b`. -/
lemma rho_graphState_pair_of_noCrossing {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    (hcard : S.card = 2) (hempty : crossingEdgeSet G S = ∅) (a b : ↥S → Bool) :
    rho (graphState G) S a b = (1 / 4 : ℂ) * phaseInside G S a * phaseInside G S b := by
  classical
  rw [rho_graphState_core]
  have hv : ∀ (j : Fin n) (β : Bool), vertFactor G S a b j β = 1 := by
    intro j β
    apply vertFactor_eq_one
    intro e he
    rw [hempty] at he
    exact absurd he (Finset.notMem_empty _)
  have hsum : ∀ j : ComplIndex S, (∑ β : Bool, vertFactor G S a b (j : Fin n) β) = 2 := by
    intro j
    rw [sum_Bool, hv, hv]
    norm_num
  rw [Finset.prod_congr rfl (fun j _ => hsum j), Finset.prod_const, Finset.card_univ]
  have hcardc : Fintype.card (ComplIndex S) = Fintype.card (Fin n) - 2 := by
    show Fintype.card ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) = _
    rw [Fintype.card_coe, ← Finset.card_univ]
    have h : Finset.univ.filter (fun q : Fin n => q ∉ S) = Finset.univ \ S := by
      ext q
      simp
    rw [h, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard]
  rw [hcardc, Fintype.card_fin]
  have hn : 2 ≤ n := by
    have hc : S.card ≤ Fintype.card (Fin n) := by
      rw [← Finset.card_univ]
      exact Finset.card_le_univ S
    rw [hcard, Fintype.card_fin] at hc
    exact hc
  have hpow : (2 : ℂ) ^ (n - 2) * 4 = (2 : ℂ) ^ n := by
    have h4 : (4 : ℂ) = (2 : ℂ) ^ 2 := by ring
    have he : n - 2 + 2 = n := by omega
    rw [h4, ← pow_add, he]
  have hnz : (2 : ℂ) ^ (n - 2) ≠ 0 := pow_ne_zero (a := (2 : ℂ)) (n := n - 2) (by norm_num)
  have hinv : ((2 : ℂ) ^ n)⁻¹ = ((2 : ℂ) ^ (n - 2))⁻¹ * (1 / 4) := by
    rw [← hpow, mul_inv_rev]
    ring
  push_cast
  rw [hinv]
  field_simp [hnz]

/-- Gates at sites outside `S` do not change the reduced state on `S`. -/
lemma rho_apply1qList_filter {n : ℕ} (L : List (Fin n × Matrix2)) (ψ : State n) (S : Finset (Fin n))
    (hL : ∀ p ∈ L, IsUnitary2 p.2) :
    rho (apply1qList L ψ) S = rho (apply1qList (L.filter fun p => p.1 ∈ S) ψ) S := by
  induction L with
  | nil => rfl
  | cons p t ih =>
      have hLt : ∀ q ∈ t, IsUnitary2 q.2 := fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have hpU : IsUnitary2 p.2 := hL p List.mem_cons_self
      show rho (apply1q p.2 p.1 (apply1qList t ψ)) S =
        rho (apply1qList ((p :: t).filter fun p => p.1 ∈ S) ψ) S
      rw [List.filter_cons]
      by_cases hp : p.1 ∈ S
      · simp only [hp, decide_true, ite_true]
        show rho (apply1q p.2 p.1 (apply1qList t ψ)) S =
          rho (apply1q p.2 p.1 (apply1qList (List.filter (fun p => p.1 ∈ S) t) ψ)) S
        rw [rho_apply1q_of_mem p.2 p.1 _ S hp, rho_apply1q_of_mem p.2 p.1 _ S hp, ih hLt]
      · simp only [hp, decide_false]
        show rho (apply1q p.2 p.1 (apply1qList t ψ)) S =
          rho (apply1qList (List.filter (fun p => p.1 ∈ S) t) ψ) S
        rw [rho_apply1q_of_not_mem p.2 p.1 _ S hp hpU.1, ih hLt]

/-- A one-qubit layer of unitaries preserves normalisation. -/
lemma isNormalized_apply1qList {n : ℕ} (L : List (Fin n × Matrix2)) (ψ : State n)
    (hL : ∀ p ∈ L, IsUnitary2 p.2) (h : IsNormalized ψ) : IsNormalized (apply1qList L ψ) := by
  induction L with
  | nil => exact h
  | cons p t ih =>
      have h1 : IsNormalized (apply1qList t ψ) :=
        ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
      show (∑ x : BitString n, Complex.normSq (apply1q p.2 p.1 (apply1qList t ψ) x)) = 1
      rw [show (∑ x : BitString n, Complex.normSq (apply1q p.2 p.1 (apply1qList t ψ) x)) =
        ∑ x : BitString n, Complex.normSq (apply1qList t ψ x) from
        normSq_apply1q_of_unitary p.2 (hL p List.mem_cons_self).1 p.1 _]
      exact h1

/-- A pair whose two- and one-site marginals are multiples of the identity factorises. -/
lemma pairFactorizes_of_smul_one {n : ℕ} {ψ : State n} {u v : Fin n} (huv : u ≠ v) {c d e : ℂ}
    (h : d * e = c) (huv' : rho ψ {u, v} = c • 1) (hu : rho ψ {u} = d • 1)
    (hv : rho ψ {v} = e • 1) : PairFactorizes ψ u v := by
  intro au av bu bv
  have hne1 : ((fun _ : ↥({u} : Finset (Fin n)) => au) = (fun _ => bu)) ↔ au = bu := by
    simp only [funext_iff]
    exact ⟨fun hf => hf ⟨u, Finset.mem_singleton_self u⟩, fun h _ => h⟩
  have hne2 : ((fun _ : ↥({v} : Finset (Fin n)) => av) = (fun _ => bv)) ↔ av = bv := by
    simp only [funext_iff]
    exact ⟨fun hf => hf ⟨v, Finset.mem_singleton_self v⟩, fun h _ => h⟩
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, pairAssign_eq_iff huv, huv', hu, hv,
    hne1, hne2]
  by_cases h1 : au = bu <;> by_cases h2 : av = bv <;> simp [h1, h2, h]

end Pair

/-! ### The copy state -/

/-- The `A` site of pair `i`: site `i` of the first half. -/
def copyA (k : ℕ) (i : Fin k) : Fin (k + k) := Fin.castAdd k i

/-- The `B` site of pair `i`: site `k + i` of the second half. -/
def copyB (k : ℕ) (i : Fin k) : Fin (k + k) := Fin.natAdd k i

lemma copyA_val (k : ℕ) (i : Fin k) : (copyA k i).val = i.val := rfl

lemma copyB_val (k : ℕ) (i : Fin k) : (copyB k i).val = k + i.val := rfl

lemma copyA_injective (k : ℕ) : Function.Injective (copyA k) := by
  intro i j h
  have hh := congrArg Fin.val h
  rw [copyA_val, copyA_val] at hh
  exact Fin.ext hh

lemma copyB_injective (k : ℕ) : Function.Injective (copyB k) := by
  intro i j h
  have hh := congrArg Fin.val h
  rw [copyB_val, copyB_val] at hh
  exact Fin.ext (by omega)

lemma copyA_ne_copyB (k : ℕ) (i j : Fin k) : copyA k i ≠ copyB k j := by
  intro h
  have hh := congrArg Fin.val h
  rw [copyA_val, copyB_val] at hh
  omega

/-- The `k` pairs `(A i, B i)`. -/
def copyEdges (k : ℕ) : Finset (Fin (k + k) × Fin (k + k)) :=
  Finset.univ.image fun i : Fin k => (copyA k i, copyB k i)

lemma pair_mem_copyEdges (k : ℕ) (i : Fin k) : (copyA k i, copyB k i) ∈ copyEdges k :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- The first half of the sites. -/
def copySet (k : ℕ) : Finset (Fin (k + k)) := Finset.univ.filter fun q : Fin (k + k) => q.val < k

/-- A Hadamard gate on every `A` site. -/
def copyLayer (k : ℕ) : List (Fin (k + k) × Matrix2) :=
  (List.finRange k).map fun i => (copyA k i, hadamard)

/-- **The copy state** `2^{-k/2} ∑_x |x⟩_A |x⟩_B`: the graph state of the `k` pairs, then a Hadamard on
every `A` site. -/
def copyState (k : ℕ) : State (k + k) := apply1qList (copyLayer k) (graphState (copyEdges k))

lemma hadamard_mul_conjTranspose : hadamard * hadamardᴴ = 1 := by
  have hself : hadamardᴴ = hadamard := by
    ext a b
    simp only [Matrix.conjTranspose_apply, hadamard]
    by_cases hb : b = 1 <;> by_cases ha : a = 1 <;> simp [ha, hb, hadamardScale_star]
  have h := hadamard_unitary
  rw [hself] at h
  rw [hself]
  exact h

lemma isUnitary2_hadamard : IsUnitary2 hadamard := ⟨hadamard_unitary, hadamard_mul_conjTranspose⟩

lemma isUnitary2_copyLayer (k : ℕ) : ∀ p ∈ copyLayer k, IsUnitary2 p.2 := by
  intro p hp
  simp only [copyLayer, List.mem_map] at hp
  obtain ⟨_, _, rfl⟩ := hp
  exact isUnitary2_hadamard

lemma isNormalized_copyState (k : ℕ) : IsNormalized (copyState k) :=
  isNormalized_apply1qList _ _ (isUnitary2_copyLayer k) (sum_normSq_graphState _)

/-- Every crossing edge of the pair `{A i, B j}`, `i ≠ j`, is one of the two pair edges. -/
lemma mem_crossingEdgeSet_copy_pair {k : ℕ} {i j : Fin k} (hij : i ≠ j)
    {e : Fin (k + k) × Fin (k + k)}
    (he : e ∈ crossingEdgeSet (copyEdges k) ({copyA k i, copyB k j} : Finset (Fin (k + k)))) :
    e = (copyA k i, copyB k i) ∨ e = (copyA k j, copyB k j) := by
  obtain ⟨heG, hside⟩ := mem_crossingEdgeSet.mp he
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp heG

  dsimp only at hside
  rcases hside with ⟨h1, _⟩ | ⟨_, h2⟩
  · have hit : copyA k t = copyA k i := by
      rcases Finset.mem_insert.mp h1 with h | h
      · exact h
      · exact absurd (Finset.mem_singleton.mp h) (copyA_ne_copyB k t j)
    have : t = i := copyA_injective k hit
    subst this
    exact Or.inl rfl
  · have hit : copyB k t = copyB k j := by
      rcases Finset.mem_insert.mp h2 with h | h
      · exact absurd h (fun hc => copyA_ne_copyB k i t hc.symm)
      · exact Finset.mem_singleton.mp h
    have : t = j := copyB_injective k hit
    subst this
    exact Or.inr rfl

/-- The graph state of the pairs on the mismatched pair `{A i, B j}`: `I / 4`. -/
lemma rho_copyGraphState_mismatched {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    rho (graphState (copyEdges k)) ({copyA k i, copyB k j} : Finset (Fin (k + k))) =
      ((1 / 4 : ℝ) : ℂ) • 1 := by
  classical
  have hcard : ({copyA k i, copyB k j} : Finset (Fin (k + k))).card = 2 := by
    rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr (copyA_ne_copyB k i j)),
      Finset.card_singleton]
  have hBi : copyB k i ∉ ({copyA k i, copyB k j} : Finset (Fin (k + k))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun hc => copyA_ne_copyB k i i hc.symm, ?_⟩
    intro hc
    exact hij (copyB_injective k hc)
  have hAj : copyA k j ∉ ({copyA k i, copyB k j} : Finset (Fin (k + k))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, copyA_ne_copyB k j j⟩
    intro hc
    exact hij (copyA_injective k hc).symm
  have hAi : copyA k i ∈ ({copyA k i, copyB k j} : Finset (Fin (k + k))) := Finset.mem_insert_self _ _
  have hBj : copyB k j ∈ ({copyA k i, copyB k j} : Finset (Fin (k + k))) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hinj : ∀ ⦃t : Fin (k + k)⦄, t ∉ ({copyA k i, copyB k j} : Finset (Fin (k + k))) →
      ∀ e ∈ crossingEdgeSet (copyEdges k) {copyA k i, copyB k j},
      ∀ e' ∈ crossingEdgeSet (copyEdges k) {copyA k i, copyB k j},
      outOf {copyA k i, copyB k j} e = t → outOf {copyA k i, copyB k j} e' = t → e = e' := by
    intro t ht e he e' he' h1 h2
    rcases mem_crossingEdgeSet_copy_pair hij he with rfl | rfl <;>
      rcases mem_crossingEdgeSet_copy_pair hij he' with rfl | rfl
    · exact rfl
    · rw [outOf_left hAi] at h1
      rw [outOf_right hAj] at h2
      exact absurd (h1.trans h2.symm) (fun hc => copyA_ne_copyB k j i hc.symm)
    · rw [outOf_right hAj] at h1
      rw [outOf_left hAi] at h2
      exact absurd (h1.trans h2.symm) (copyA_ne_copyB k j i)
    · exact rfl
  have hneigh : ∀ w ∈ ({copyA k i, copyB k j} : Finset (Fin (k + k))), ∃ t,
      (t ∉ ({copyA k i, copyB k j} : Finset (Fin (k + k))) ∧
        ((w, t) ∈ copyEdges k ∨ (t, w) ∈ copyEdges k)) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hm
    · exact ⟨copyB k i, hBi, Or.inl (pair_mem_copyEdges k i)⟩
    · rw [Finset.mem_singleton.mp hm]
      exact ⟨copyA k j, hAj, Or.inr (pair_mem_copyEdges k j)⟩
  ext a b
  rw [rho_graphState_pair _ _ hcard hinj hneigh]
  split
  · rename_i hab
    subst hab
    simp [Matrix.smul_apply]
  · rename_i hab
    simp [Matrix.smul_apply, hab]

/-- The Hadamard layer restricted to sites of a set `T` that contains `A i` and no other `A` site. -/
lemma copyLayer_filter (k : ℕ) (T : Finset (Fin (k + k))) (i : Fin k)
    (h : ∀ j : Fin k, (copyA k j ∈ T ↔ j = i)) :
    (copyLayer k).filter (fun p => p.1 ∈ T) = [(copyA k i, hadamard)] := by
  simp only [copyLayer, List.filter_map, Function.comp_def]
  have hi : i ∈ (List.finRange k).filter (fun j => copyA k j ∈ T) :=
    List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true ((h i).mpr rfl)⟩
  have hsub1 : List.Sublist [i] ((List.finRange k).filter (fun j => copyA k j ∈ T)) := List.singleton_sublist.mpr hi
  have hsub2 : ((List.finRange k).filter (fun j => copyA k j ∈ T)).Subset [i] := by
    intro a ha
    have hmem := List.mem_filter.mp ha
    exact List.mem_singleton.mpr ((h a).mp (of_decide_eq_true hmem.2))
  have hlen : ((List.finRange k).filter (fun j => copyA k j ∈ T)).length = 1 :=
    Nat.le_antisymm (List.Nodup.length_le_of_subset (List.Nodup.filter _ (List.nodup_finRange k)) hsub2)
      (List.Sublist.length_le hsub1)
  rw [← List.Sublist.eq_of_length hsub1 (by simpa using hlen.symm), List.map_singleton]

/-- The Hadamard layer restricted to a set `T` that contains no `A` site is empty. -/
lemma copyLayer_filter_nil (k : ℕ) (T : Finset (Fin (k + k))) (h : ∀ j : Fin k, copyA k j ∉ T) :
    (copyLayer k).filter (fun p => p.1 ∈ T) = [] := by
  simp only [copyLayer, List.filter_map, Function.comp_def]
  have hnil : (List.finRange k).filter (fun j => copyA k j ∈ T) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp only [decide_eq_true_eq]
    exact h a
  rw [hnil, List.map_nil]

lemma copyA_mem_pair_iff {k : ℕ} {i j : Fin k} {t : Fin k} (hij : i ≠ j) :
    copyA k t ∈ ({copyA k i, copyB k j} : Finset (Fin (k + k))) ↔ t = i := by
  constructor
  · intro hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact copyA_injective k h
    · exact absurd (Finset.mem_singleton.mp h) (copyA_ne_copyB k t j)
  · rintro rfl
    exact Finset.mem_insert_self _ _

lemma copyA_mem_pair_aligned_iff {k : ℕ} {i t : Fin k} :
    copyA k t ∈ ({copyA k i, copyB k i} : Finset (Fin (k + k))) ↔ t = i := by
  constructor
  · intro hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact copyA_injective k h
    · exact absurd (Finset.mem_singleton.mp h) (copyA_ne_copyB k t i)
  · rintro rfl
    exact Finset.mem_insert_self _ _

lemma copyA_mem_singleton_iff {k : ℕ} {i t : Fin k} :
    copyA k t ∈ ({copyA k i} : Finset (Fin (k + k))) ↔ t = i :=
  ⟨fun hm => copyA_injective k (Finset.mem_singleton.mp hm), fun h => Finset.mem_singleton.mpr (by rw [h])⟩

/-- **A mismatched pair has marginal `I / 4`.** -/
theorem rho_copyState_mismatched {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    rho (copyState k) ({copyA k i, copyB k j} : Finset (Fin (k + k))) = ((1 / 4 : ℝ) : ℂ) • 1 := by
  simp only [copyState]
  rw [rho_apply1qList_filter _ _ _ (isUnitary2_copyLayer k),
    copyLayer_filter _ _ i (fun j => copyA_mem_pair_iff hij), apply1qList, List.foldr_cons]
  exact rho_apply1q_smul_one hadamard isUnitary2_hadamard _ _ _ _ (rho_copyGraphState_mismatched hij)

/-- The pair `{A i, B i}` has no crossing edge. -/
lemma crossingEdgeSet_copy_aligned (k : ℕ) (i : Fin k) :
    crossingEdgeSet (copyEdges k) ({copyA k i, copyB k i} : Finset (Fin (k + k))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x, y⟩ he
  obtain ⟨heG, hside⟩ := mem_crossingEdgeSet.mp he
  obtain ⟨t, _, hte⟩ := Finset.mem_image.mp heG
  obtain ⟨rfl, rfl⟩ := hte

  dsimp only at hside
  rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine h2 ?_
    have : t = i := by
      rcases Finset.mem_insert.mp h1 with h | h
      · exact copyA_injective k h
      · exact absurd (Finset.mem_singleton.mp h) (copyA_ne_copyB k t i)
    subst this
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · refine h1 ?_
    have : t = i := by
      rcases Finset.mem_insert.mp h2 with h | h
      · exact absurd h.symm (copyA_ne_copyB k i t)
      · exact copyB_injective k (Finset.mem_singleton.mp h)
    subst this
    exact Finset.mem_insert_self _ _

/-- The only edge inside the pair `{A i, B i}` is the pair edge. -/
lemma insideEdgeSet_copy_aligned (k : ℕ) (i : Fin k) :
    insideEdgeSet (copyEdges k) ({copyA k i, copyB k i} : Finset (Fin (k + k))) =
      {(copyA k i, copyB k i)} := by
  ext e
  constructor
  · intro he
    have he' := mem_insideEdgeSet.mp he
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he'.1
    have : t = i := by
      rcases Finset.mem_insert.mp he'.2.1 with h | h
      · exact copyA_injective k h
      · exact absurd (Finset.mem_singleton.mp h) (copyA_ne_copyB k t i)
    subst this
    simp
  · intro he
    rw [Finset.mem_singleton.mp he]
    exact mem_insideEdgeSet.mpr ⟨pair_mem_copyEdges k i, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

/-- The phase inside the pair `{A i, B i}`. -/
lemma phaseInside_copy_aligned (k : ℕ) (i : Fin k) (r s : Bool) :
    phaseInside (copyEdges k) ({copyA k i, copyB k i} : Finset (Fin (k + k)))
        (pairAssign (copyA k i) (copyB k i) r s) =
      if r = true ∧ s = true then (-1 : ℂ) else 1 := by
  unfold phaseInside
  have hfac : ∀ e : ↥(insideEdgeSet (copyEdges k) ({copyA k i, copyB k i} : Finset (Fin (k + k)))),
      (if pairAssign (copyA k i) (copyB k i) r s ⟨e.1.1, (mem_insideEdgeSet.mp e.2).2.1⟩ = true ∧
          pairAssign (copyA k i) (copyB k i) r s ⟨e.1.2, (mem_insideEdgeSet.mp e.2).2.2⟩ = true
        then (-1 : ℂ) else 1) = if r = true ∧ s = true then (-1 : ℂ) else 1 := by
    intro e
    have he : (e : Fin (k + k) × Fin (k + k)) = (copyA k i, copyB k i) :=
      Finset.mem_singleton.mp (insideEdgeSet_copy_aligned k i ▸ e.2)
    have he1 : e.1.1 = copyA k i := by rw [he]
    have he2 : e.1.2 = copyB k i := by rw [he]
    simp only [he1, he2, pairAssign_left, pairAssign_right (copyA_ne_copyB k i i)]
  by_cases hrs : r = true ∧ s = true
  · rw [Finset.prod_congr rfl (fun e _ => hfac e), Finset.prod_const, ite_eq_left hrs,
      Finset.card_univ, Fintype.card_coe, insideEdgeSet_copy_aligned k i, Finset.card_singleton,
      pow_one]
  · rw [Finset.prod_eq_one (fun e _ => (hfac e).trans (ite_eq_right hrs)), ite_eq_right hrs]

/-- **An aligned pair is a pure Bell state**, entry by entry: the marginal is `1 / 2` when both
assignments are aligned (`p = q`, `p' = q'`) and `0` otherwise. -/
theorem rho_copyState_aligned_pair (k : ℕ) (i : Fin k) (p q p' q' : Bool) :
    rho (copyState k) ({copyA k i, copyB k i} : Finset (Fin (k + k)))
        (pairAssign (copyA k i) (copyB k i) p q) (pairAssign (copyA k i) (copyB k i) p' q') =
      if p = q ∧ p' = q' then (1 / 2 : ℂ) else 0 := by
  have hu : copyA k i ∈ ({copyA k i, copyB k i} : Finset (Fin (k + k))) := Finset.mem_insert_self _ _
  have hcard : ({copyA k i, copyB k i} : Finset (Fin (k + k))).card = 2 := by
    rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr (copyA_ne_copyB k i i)),
      Finset.card_singleton]
  simp only [copyState]
  rw [rho_apply1qList_filter _ _ _ (isUnitary2_copyLayer k),
    copyLayer_filter _ _ i (fun j => copyA_mem_pair_aligned_iff), apply1qList, List.foldr_cons,
    List.foldr_nil, rho_apply1q_of_mem hadamard (copyA k i) _ _ hu,
    conjugate_pair (copyA_ne_copyB k i i) hadamard _ (1 / 4 : ℂ)
      (fun r s => if r = true ∧ s = true then (-1 : ℂ) else 1)
      (fun r s r' s' => by
        rw [rho_graphState_pair_of_noCrossing hcard (crossingEdgeSet_copy_aligned k i),
          phaseInside_copy_aligned, phaseInside_copy_aligned])
      p q p' q' hu]
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h11 : ((1 : Fin 2) = 1) = True := by decide
  simp only [sum_Bool]
  cases p <;> cases q <;> cases p' <;> cases q' <;>
    simp only [hadamard, bitIdx, h01, ite_false, ite_true, star_neg,
      hadamardScale_star, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, and_self] <;>
    (try rw [show (1 / 2 : ℂ) = hadamardScale * hadamardScale from hadamardScale_sq.symm]) <;>
    ring

/-- **An aligned pair is a pure Bell state**, for arbitrary assignments. -/
theorem rho_copyState_aligned_apply (k : ℕ) (i : Fin k)
    (a b : ↥({copyA k i, copyB k i} : Finset (Fin (k + k))) → Bool) :
    rho (copyState k) {copyA k i, copyB k i} a b =
      (if a ⟨copyA k i, Finset.mem_insert_self _ _⟩ =
            a ⟨copyB k i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ ∧
          b ⟨copyA k i, Finset.mem_insert_self _ _⟩ =
            b ⟨copyB k i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        then (1 / 2 : ℂ) else 0) := by
  obtain ⟨⟨p, q⟩, rfl⟩ := (pairEquiv (copyA_ne_copyB k i i)).surjective a
  obtain ⟨⟨p', q'⟩, rfl⟩ := (pairEquiv (copyA_ne_copyB k i i)).surjective b
  simp only [pairEquiv_apply, pairAssign_left, pairAssign_right (copyA_ne_copyB k i i)]
  exact rho_copyState_aligned_pair k i p q p' q'

/-- Every crossing edge of `{A i}` or of `{B i}` is the pair edge. -/
lemma mem_crossingEdgeSet_copy_single {k : ℕ} {i : Fin k} {w : Fin (k + k)}
    (hw : w = copyA k i ∨ w = copyB k i) {e : Fin (k + k) × Fin (k + k)}
    (he : e ∈ crossingEdgeSet (copyEdges k) ({w} : Finset (Fin (k + k)))) :
    e = (copyA k i, copyB k i) := by
  obtain ⟨heG, hside⟩ := mem_crossingEdgeSet.mp he
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp heG

  dsimp only at hside
  have hit : t = i := by
    rcases hside with ⟨h1, _⟩ | ⟨_, h2⟩
    · have hw' : copyA k t = w := Finset.mem_singleton.mp h1
      rcases hw with rfl | rfl
      · exact copyA_injective k hw'
      · exact absurd hw' (copyA_ne_copyB k t i)
    · have hw' : copyB k t = w := Finset.mem_singleton.mp h2
      rcases hw with rfl | rfl
      · exact absurd hw'.symm (copyA_ne_copyB k i t)
      · exact copyB_injective k hw'
  subst hit
  rfl

/-- The single-site marginal of the graph state at `A i` or at `B i` is `I / 2`. -/
lemma rho_copyGraphState_single (k : ℕ) (i : Fin k) {w t : Fin (k + k)}
    (hw : w = copyA k i ∨ w = copyB k i) (ht : t ∉ ({w} : Finset (Fin (k + k))))
    (hadj : (w, t) ∈ copyEdges k ∨ (t, w) ∈ copyEdges k) (a b : ↥({w} : Finset (Fin (k + k))) → Bool) :
    rho (graphState (copyEdges k)) {w} a b = if a = b then ((1 / 2 : ℝ) : ℂ) else 0 :=
  rho_graphState_single _ w ⟨t, ht, hadj⟩ (fun _ _ e he e' he' _ _ => by
    rw [mem_crossingEdgeSet_copy_single hw he, mem_crossingEdgeSet_copy_single hw he']) a b

/-- **The single-site marginal of the copy state at `A i` is `I / 2`.** -/
theorem rho_copyState_single_A (k : ℕ) (i : Fin k) :
    rho (copyState k) ({copyA k i} : Finset (Fin (k + k))) = ((1 / 2 : ℝ) : ℂ) • 1 := by
  simp only [copyState]
  rw [rho_apply1qList_filter _ _ _ (isUnitary2_copyLayer k),
    copyLayer_filter _ _ i (fun j => copyA_mem_singleton_iff), apply1qList, List.foldr_cons]
  refine rho_apply1q_smul_one hadamard isUnitary2_hadamard _ _ _ _ ?_
  ext a b
  show rho (graphState (copyEdges k)) ({copyA k i} : Finset (Fin (k + k))) a b = _
  rw [rho_copyGraphState_single k i (Or.inl rfl)
    (Finset.notMem_singleton.mpr (copyA_ne_copyB k i i).symm) (Or.inl (pair_mem_copyEdges k i))]
  split
  · rename_i hab
    subst hab
    simp [Matrix.smul_apply]
  · rename_i hab
    simp [Matrix.smul_apply, hab]

/-- **The single-site marginal of the copy state at `B i` is `I / 2`.** -/
theorem rho_copyState_single_B (k : ℕ) (i : Fin k) :
    rho (copyState k) ({copyB k i} : Finset (Fin (k + k))) = ((1 / 2 : ℝ) : ℂ) • 1 := by
  simp only [copyState]
  rw [rho_apply1qList_filter _ _ _ (isUnitary2_copyLayer k),
    copyLayer_filter_nil _ _ (fun j hj => copyA_ne_copyB k j i (Finset.mem_singleton.mp hj)),
    apply1qList]
  ext a b
  show rho (graphState (copyEdges k)) ({copyB k i} : Finset (Fin (k + k))) a b = _
  rw [rho_copyGraphState_single k i (Or.inr rfl)
    (Finset.notMem_singleton.mpr (copyA_ne_copyB k i i) :
      copyA k i ∉ ({copyB k i} : Finset (Fin (k + k))))
    (Or.inr (pair_mem_copyEdges k i))]
  split
  · rename_i hab
    subst hab
    simp [Matrix.smul_apply]
  · rename_i hab
    simp [Matrix.smul_apply, hab]

/-- **A mismatched pair factorises.** -/
theorem pairFactorizes_copyState_mismatched {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    PairFactorizes (copyState k) (copyA k i) (copyB k j) :=
  pairFactorizes_of_smul_one (fun hc => copyA_ne_copyB k i j hc) (by norm_num)
    (rho_copyState_mismatched hij) (rho_copyState_single_A k i) (rho_copyState_single_B k j)

/-- **The criterion catches the copy state**: no aligned pair factorises. -/
theorem not_pairFactorizes_copyState_aligned (k : ℕ) (i : Fin k) :
    ¬ PairFactorizes (copyState k) (copyA k i) (copyB k i) := by
  intro h
  have hpair := h false false true true
  rw [rho_copyState_aligned_apply k i, pairAssign_left, pairAssign_left,
    pairAssign_right (copyA_ne_copyB k i i), pairAssign_right (copyA_ne_copyB k i i),
    rho_copyState_single_A k i, rho_copyState_single_B k i] at hpair
  simp [Matrix.smul_apply, funext_iff] at hpair
lemma copyA_mem_copySet (k : ℕ) (i : Fin k) : copyA k i ∈ copySet k := by
  simp [copySet, copyA_val]

lemma copyB_not_mem_copySet (k : ℕ) (i : Fin k) : copyB k i ∉ copySet k := by
  simp only [copySet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [copyB_val]
  omega

/-- **`P9.137b`: the copy-state correction.** For the copy state of `k ≥ 1` pairs:
(1) an aligned pair is a pure Bell state: its marginal is `1 / 2` on aligned assignments and `0`
otherwise, so it is not `I / 4` and does not factorise -- the crossing-pair criterion catches it;
(2) every mismatched pair has marginal `I / 4` and factorises;
(3) the state is normalised and its cut rank across `A | B` is not one, so the criterion is right. -/
theorem copiedState_correction (k : ℕ) (hk : 0 < k) :
    (∀ i : Fin k, ∀ a b : ↥({copyA k i, copyB k i} : Finset (Fin (k + k))) → Bool,
        rho (copyState k) {copyA k i, copyB k i} a b =
          (if a ⟨copyA k i, Finset.mem_insert_self _ _⟩ =
                a ⟨copyB k i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ ∧
              b ⟨copyA k i, Finset.mem_insert_self _ _⟩ =
                b ⟨copyB k i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            then (1 / 2 : ℂ) else 0)) ∧
    (∀ i : Fin k, ¬ PairFactorizes (copyState k) (copyA k i) (copyB k i)) ∧
    (∀ i j : Fin k, i ≠ j → PairFactorizes (copyState k) (copyA k i) (copyB k j)) ∧
    IsNormalized (copyState k) ∧
    cutRank (copyState k) (copySet k) ≠ 1 :=
  ⟨fun i => rho_copyState_aligned_apply k i, fun i => not_pairFactorizes_copyState_aligned k i,
   fun _i _j hij => pairFactorizes_copyState_mismatched hij, isNormalized_copyState k,
   cutRank_ne_one_of_not_pairFactorizes (isNormalized_copyState k)
     (copyA_mem_copySet k ⟨0, hk⟩) (copyB_not_mem_copySet k ⟨0, hk⟩)
     (not_pairFactorizes_copyState_aligned k ⟨0, hk⟩)⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
