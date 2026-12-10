/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ConnectedCorrelationZero
import QuantumComplexityTheory.Shallow2DBoundary.ProductRhoExpectation
import QuantumComplexityTheory.Shallow2DBoundary.RankOnePureMarginal

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P9.150, the obstruction to an explicit non-primitive family, and the 2D TVD recheck

Source: `DELTA2D4-P36.md` §4–§5. The inventory row quotes the source as `P36-5`; in the document itself
the labels `P36-5` and `P36-5b` are the subclass results formalised under `P9.149`
(`SubclassBlockSpectrum.lean`), and the content described by this row is `P36-6` (the obstruction to
an explicit non-primitive construction) and `P36-7` (the 2D TVD recheck).

**The obstruction, as the source states it.** A non-primitive column transfer (`|λ₂| = 1`) needs a
cat or periodic structure, the typical example being GHZ. The depth-3 light cone (`P40-2`, formalised
in `ConnectedCorrelationZero.lean`) makes the reduced state of the columns `≤ c−1` and of the columns
`≥ c+3` factorise. So no GHZ-type state can be produced in the class.

**A correction.** The source marks the cat structure by `⟨X_iX_j⟩ − ⟨X_i⟩⟨X_j⟩ ≠ 0`. For GHZ on three
or more qubits this quantity is `0` (the two flips turn a basis string into a string with exactly
two ones). The single-site connected correlation of GHZ that is nonzero at every distance is the one
in the `Z` basis: `⟨Z_iZ_j⟩ − ⟨Z_i⟩⟨Z_j⟩ = 1`. The obstruction is proved with it.

**What is proved.**
* `pauliExpectation_ghz_of_zset`: the expectation in the GHZ state of a Pauli string without `X`
  factors is `|c|² · (1 + (−1)^|S|)`; so `⟨Z_i⟩ = 0` (`ghz_single_zero`) and `⟨Z_iZ_j⟩ = 1` for
  `i ≠ j` (`ghz_pair_one`), while `⟨X_iX_j⟩ = 0` on three or more qubits (`ghz_xx_zero`).
* `pauliExpectation_mul_p40`: in the depth-3 class the expectation of a product of Pauli strings
  supported on the two sides of the gap factorises.
* `ghz_not_in_p40`: on a strip of at least five columns no gate list of the depth-3 class maps the
  all-zero state to a multiple of the GHZ state.

**Not formalised.** The general facts quoted in §4 (a peripheral eigenvalue of a CP map corresponds to
a periodic decomposition; spectator padding produces a non-minimal representation with `|λ| = 1`), the
open string-order case (§4, point 4), and the 2D TVD recheck of §5, which is numeric: a probe script
recomputes the strip TVDs for `W = 6, 8` and seeds 921–923 with the archived script and compares them
with the stored verification values, and recomputes the summary table of the source from the archived
rows.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.NonprimitiveObstruction

open scoped BigOperators _root_.Matrix
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.ConeSeparation

noncomputable section

/-- The all-false and the all-true strings are distinct. -/
lemma zero_ne_one {n : ℕ} (hn : 0 < n) : (fun _ => false : Fin n → Bool) ≠ fun _ => true := by
  intro h
  have := congrFun h ⟨0, hn⟩
  simp at this

/-- **The GHZ state** on `n` qubits: `(|0…0⟩ + |1…1⟩) / √2`. -/
def ghzState (n : ℕ) : State n :=
  fun x => if x = fun _ => false then hadamardScale
    else if x = fun _ => true then hadamardScale else 0

lemma star_hadamardScale' : star hadamardScale = hadamardScale := Complex.conj_ofReal _

lemma ghzState_zero (n : ℕ) : ghzState n (fun _ => false) = hadamardScale := by
  simp [ghzState]

lemma ghzState_one {n : ℕ} (hn : 0 < n) : ghzState n (fun _ => true) = hadamardScale := by
  simp [ghzState]

lemma ghzState_other {n : ℕ} {x : Fin n → Bool} (h0 : x ≠ fun _ => false)
    (h1 : x ≠ fun _ => true) : ghzState n x = 0 := by
  unfold ghzState
  rw [ite_eq_right h0, ite_eq_right h1]

/-- A Pauli string without `X` factors flips nothing. -/
lemma pauliFlip_empty {n : ℕ} (Z : Finset (Fin n)) (x : Fin n → Bool) :
    pauliFlip ⟨∅, Z⟩ x = x := by
  funext i
  simp [pauliFlip]

/-- The symmetric difference of two different singletons. -/
lemma symmDiff_singleton_ne {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) :
    symmDiff {a} ({b} : Finset α) = {a, b} := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, Ne.symm h⟩

/-- A sum that lives on two points. -/
lemma sum_two {α β : Type*} [Fintype α] [AddCommMonoid β] (f : α → β) (z o : α) (hne : o ≠ z)
    (h : ∀ x, x ≠ z → x ≠ o → f x = 0) : ∑ x, f x = f z + f o := by
  classical
  have h1 : ∑ x ∈ ({z, o} : Finset α), f x = f z + f o := by
    rw [Finset.sum_insert (by simpa using Ne.symm hne), Finset.sum_singleton]
  rw [← h1]
  exact (Finset.sum_subset (Finset.subset_univ _) fun x _ hx =>
    h x (fun hx' => hx (by simp [hx'])) (fun hx' => hx (by simp [hx']))).symm

/-- **A Pauli string without `X` factors in the GHZ state.** -/
lemma pauliExpectation_ghz_of_zset {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) :
    pauliExpectation (ghzState n) ⟨∅, S⟩
      = hadamardScale * hadamardScale * (1 + (-1 : ℂ) ^ S.card) := by
  classical
  unfold pauliExpectation
  have e : ∀ x : Fin n → Bool, star (ghzState n x) * pauliApply ⟨∅, S⟩ (ghzState n) x
      = if x = fun _ => false then hadamardScale * hadamardScale
        else if x = fun _ => true then hadamardScale * (-1 : ℂ) ^ S.card * hadamardScale else 0 := by
    intro x
    rw [pauliApply_apply, pauliFlip_empty]
    by_cases h0 : x = fun _ => false
    · rw [h0, ghzState_zero, show S.filter (fun i => (fun _ => false : Fin n → Bool) i = true) = ∅ from
        Finset.filter_eq_empty_iff.mpr (by simp), Finset.card_empty, pow_zero, one_mul,
      star_hadamardScale', ite_eq_left rfl]
    · by_cases h1 : x = fun _ => true
      · have h0' := h0
        rw [h1] at h0'
        rw [h1, ghzState_one hn,
          show S.filter (fun i => (fun _ => true : Fin n → Bool) i = true) = S from
            Finset.filter_eq_self.mpr (by simp), star_hadamardScale', ite_eq_right h0', ite_eq_left rfl]
        ring
      · rw [ghzState_other h0 h1]
        simp only [mul_zero, star_zero, ite_eq_right h0, ite_eq_right h1]
  simp only [e]
  refine Eq.trans (sum_two (fun x => if x = fun _ => false then hadamardScale * hadamardScale
      else if x = fun _ => true then hadamardScale * (-1 : ℂ) ^ S.card * hadamardScale else 0)
    (fun _ => false) (fun _ => true) (Ne.symm (zero_ne_one hn)) ?_) ?_
  · intro x hx0 hx1
    rw [ite_eq_right hx0, ite_eq_right hx1]
  · rw [ite_eq_left rfl, ite_eq_right (Ne.symm (zero_ne_one hn)), ite_eq_left rfl]
    ring

/-- In the GHZ state `⟨Z_i⟩ = 0`. -/
lemma ghz_single_zero {n : ℕ} (hn : 0 < n) (i : Fin n) :
    pauliExpectation (ghzState n) ⟨∅, {i}⟩ = 0 := by
  rw [pauliExpectation_ghz_of_zset hn]
  simp

/-- In the GHZ state `⟨Z_iZ_j⟩ = 1` for `i ≠ j`. -/
lemma ghz_pair_one {n : ℕ} (hn : 0 < n) {i j : Fin n} (hij : i ≠ j) :
    pauliExpectation (ghzState n) ⟨∅, {i, j}⟩ = 1 := by
  have h := hadamardScale_sq
  rw [pauliExpectation_ghz_of_zset hn, Finset.card_insert_of_notMem (by simpa using hij),
    Finset.card_singleton, pow_two]
  linear_combination 2 * h

/-- **The correction**: in the GHZ state on three or more qubits `⟨X_iX_j⟩ = 0` for distinct `i, j`. -/
lemma ghz_xx_zero {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    pauliExpectation (ghzState n) ⟨{i, j}, ∅⟩ = 0 := by
  classical
  have hns : ¬ ((Finset.univ : Finset (Fin n)) ⊆ {i, j}) := by
    intro hsub
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simpa using hij), Finset.card_singleton, Finset.card_univ,
      Fintype.card_fin] at hc
    omega
  obtain ⟨k, -, hk⟩ := Finset.not_subset.mp hns
  have hi' : pauliFlip ⟨{i, j}, ∅⟩ (fun _ => false : Fin n → Bool) i = true := by
    rw [pauliFlip_of_mem ⟨{i, j}, ∅⟩ (fun _ => false) (Finset.mem_insert_self i {j})]
    rfl
  have hk' : pauliFlip ⟨{i, j}, ∅⟩ (fun _ => false : Fin n → Bool) k = false := by
    show (if k ∈ {i, j} then !(fun _ => false : Fin n → Bool) k else (fun _ => false : Fin n → Bool) k) = false
    rw [ite_eq_right hk]
  have hi'' : pauliFlip ⟨{i, j}, ∅⟩ (fun _ => true : Fin n → Bool) i = false := by
    rw [pauliFlip_of_mem ⟨{i, j}, ∅⟩ (fun _ => true) (Finset.mem_insert_self i {j})]
    rfl
  have hk'' : pauliFlip ⟨{i, j}, ∅⟩ (fun _ => true : Fin n → Bool) k = true := by
    show (if k ∈ {i, j} then !(fun _ => true : Fin n → Bool) k else (fun _ => true : Fin n → Bool) k) = true
    rw [ite_eq_right hk]
  apply Finset.sum_eq_zero
  intro x _
  rw [pauliApply_apply]
  have hp : (-1 : ℂ) ^ ((∅ : Finset (Fin n)).filter fun i => x i = true).card = 1 := by
    rw [Finset.filter_empty]
    simp
  rw [hp, one_mul]
  by_cases h0 : x = fun _ => false
  · rw [h0, ghzState_zero]
    have hy0 : pauliFlip ⟨{i, j}, ∅⟩ (fun _ => false : Fin n → Bool) ≠ fun _ => false := by
      intro he
      rw [congrFun he i] at hi'
      simp at hi'
    have hy1 : pauliFlip ⟨{i, j}, ∅⟩ (fun _ => false : Fin n → Bool) ≠ fun _ => true := by
      intro he
      rw [congrFun he k] at hk'
      exact Bool.noConfusion hk'
    rw [ghzState_other hy0 hy1]
    ring
  · by_cases h1 : x = fun _ => true
    · rw [h1, ghzState_one (by omega)]
      have hy0 : pauliFlip ⟨{i, j}, ∅⟩ (fun _ => true : Fin n → Bool) ≠ fun _ => false := by
        intro he
        rw [congrFun he k] at hk''
        exact Bool.noConfusion (hk'').symm
      have hy1 : pauliFlip ⟨{i, j}, ∅⟩ (fun _ => true : Fin n → Bool) ≠ fun _ => true := by
        intro he
        rw [congrFun he i] at hi''
        simp at hi''
      rw [ghzState_other hy0 hy1]
      ring
    · rw [ghzState_other h0 h1]
      simp

/-- **Scaling a state scales every Pauli expectation by `|a|²`.** -/
lemma pauliExpectation_smul {n : ℕ} (a : ℂ) (ψ : State n) (P : PauliString n) :
    pauliExpectation (a • ψ) P = star a * a * pauliExpectation ψ P := by
  unfold pauliExpectation
  simp only [Pi.smul_apply, smul_eq_mul, star_mul, pauliApply_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- **In the depth-3 class the expectation of a product of Pauli strings on the two sides of the gap
factorises.** -/
theorem pauliExpectation_mul_p40 {W c : ℕ} (gs : List (Gate (W * 2))) (hgs : IsP40Gates gs)
    (P Q : PauliString (W * 2)) (hP : pauliSupport P ⊆ leftRegion W c)
    (hQ : pauliSupport Q ⊆ rightRegion W c) :
    pauliExpectation (applyGates gs (allZeroState (W * 2))) (pauliMul P Q)
      = pauliExpectation (applyGates gs (allZeroState (W * 2))) P
        * pauliExpectation (applyGates gs (allZeroState (W * 2))) Q := by
  have hd : Disjoint (leftRegion W c) (rightRegion W c) :=
    disjoint_of_subset_bcone (cone_separation W c gs hgs)
  have hB : rightRegion W c ⊆ complFinset (leftRegion W c) :=
    subset_complFinset_of_disjoint_right hd
  have hk : rhoUnionSplit (applyGates gs (allZeroState (W * 2))) (leftRegion W c)
        (leftRegion W c) (rightRegion W c) (subset_refl _) hB hd
      = kron (rho (applyGates gs (allZeroState (W * 2))) (leftRegion W c))
          (rho (applyGates gs (allZeroState (W * 2))) (rightRegion W c)) :=
    (ConnectedCorrelationZero.connected_correlation_zero_p40 gs hgs).1.symm
  have hnorm : normSq (applyGates gs (allZeroState (W * 2))) = 1 :=
    (normSq_applyGates gs _).trans (normSq_allZeroState _)
  exact pauliExpectation_pauliMul_of_rhoUnionSplit_eq_kron (subset_refl _) hB hd P Q hP hQ _ _ hk
    (trace_rho_eq_one_of_normalized _ hnorm)

/-- The first qubit of column 0 lies in the columns at most 0, the first qubit of column 4 in the
columns at least 4. -/
lemma ghz_sites_mem {W : ℕ} (w0 w4 : Fin W) (hw0 : w0.val = 0) (hw4 : w4.val = 4) :
    site W w0 0 ∈ leftRegion W 1 ∧ site W w4 0 ∈ rightRegion W 1 := by
  constructor <;> simp [leftRegion, rightRegion, col_site, hw0, hw4]

/-- **P36-6, the obstruction.** On a strip of at least five columns, no gate list of the depth-3 class
maps the all-zero state to a multiple of the GHZ state: the class has `⟨Z_iZ_j⟩ = ⟨Z_i⟩⟨Z_j⟩` across
the gap, while GHZ has `⟨Z_iZ_j⟩ = 1` and `⟨Z_i⟩ = 0`. -/
theorem ghz_not_in_p40 {W : ℕ} (hW : 5 ≤ W) (gs : List (Gate (W * 2))) (hgs : IsP40Gates gs)
    (a : ℂ) :
    applyGates gs (allZeroState (W * 2)) ≠ a • ghzState (W * 2) := by
  intro h
  obtain ⟨w0, hw0⟩ : ∃ w0 : Fin W, w0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨w4, hw4⟩ : ∃ w4 : Fin W, w4.val = 4 := ⟨⟨4, by omega⟩, rfl⟩
  obtain ⟨hi, hj⟩ := ghz_sites_mem w0 w4 hw0 hw4
  have hne : site W w4 0 ≠ site W w0 0 := by
    intro he
    have he' : w4 = w0 := by
      simpa [site] using congrArg (fun v : Fin (W * 2) => (finProdFinEquiv.symm v).1) he
    have hv := congrArg Fin.val he'
    rw [hw0, hw4] at hv
    omega
  have h0' : symmDiff (∅ : Finset (Fin (W * 2))) ∅ = ∅ := by
    ext x
    simp
  have hmul : pauliMul ⟨∅, {site W w0 0}⟩ ⟨∅, {site W w4 0}⟩
      = ⟨∅, {site W w0 0, site W w4 0}⟩ := by
    show (⟨symmDiff (∅ : Finset (Fin (W * 2))) ∅, symmDiff {site W w0 0} {site W w4 0}⟩ :
      PauliString (W * 2)) = _
    rw [h0', symmDiff_singleton_ne (Ne.symm hne)]
  have h3 := pauliExpectation_mul_p40 (W := W) (c := 1) gs hgs
    (⟨∅, {site W w0 0}⟩ : PauliString (W * 2)) (⟨∅, {site W w4 0}⟩ : PauliString (W * 2))
    (by simp [pauliSupport, hi]) (by simp [pauliSupport, hj])
  rw [h, hmul, pauliExpectation_smul, pauliExpectation_smul, pauliExpectation_smul,
    ghz_pair_one (by omega) (Ne.symm hne), ghz_single_zero (by omega), ghz_single_zero (by omega)] at h3
  have ha : a = 0 := by
    norm_num at h3
    exact h3
  have hz : normSq (applyGates gs (allZeroState (W * 2))) = 0 := by
    rw [h, ha]
    simp [normSq]
  rw [normSq_applyGates, normSq_allZeroState] at hz
  exact one_ne_zero hz

end
