/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CausalCone
import QuantumComplexityTheory.Shallow2DBoundary.BackwardConeIndependence

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P27-9, the causal cone of a control structure is constant-size

Source: `RANK1-VERIFY-P27.md` §3.2, proposition P27-9 (inventory `P27-9`). The inventory's one-line
description of this row ("把子句结构映成 1q 角度会破坏支撑") does not match the source proposition; what is
formalised here is the source proposition.

**Minimal model.** Two models of a circuit, both already in the repository. (1) The layered gate graph
of `CausalCone.lean`: a circuit is a list of edge sets (one set of two-qubit gates per layer), and the
cone of a set of qubits is `coneFrom`: going through the list, a layer adds the partner of every edge that
touches the current set. The list can be read in either time direction. The hypothesis is a bound `Δ` on
the degree of every layer (`MaxDegree`: at most `Δ` edges of the layer touch a given qubit; for a graph
without repeated edges this is the usual maximum degree). (2) The gate list of `OperatorSupport.lean`
(`bcone`, `circuitMatrix`) with the reduced state `rho` of `Density.lean`, the input being the all-zero
state. A layer is a matching (`IsMatchingLayer`: its gates are pairwise distinct and act on disjoint
qubits), as in the shallow classes.

**What is proved (P27-9).** Through `L` layers of maximum degree `Δ`:
* `card_coneFrom_le_of_maxDegree`: the cone of a set `S` has at most `(1 + Δ) ^ L * |S|` qubits;
* `card_coneAt_le_of_maxDegree`, `card_coneAt_le_two_mul`: the cone of one control qubit has at most
  `(1 + Δ) ^ L` qubits, in particular `(1 + Δ) ^ (2 * d)` through `2 * d` layers;
* `coneGates_le_of_maxDegree`, `coneGates_le_two_mul`: the gates inside the cone of one qubit are at
  most `(1 + Δ) ^ L - 1`;
* `gates_touching_le`: at most `Δ` gates of a layer are controlled by a given qubit (reading (i)).
In the gate-list model, for a circuit `C` of matching layers:
* `pullback_eq_pullback_gatesInCone`: pulling an operator supported on `A` back through the gates uses
  only the gates inside the backward cone of `A` (`gatesInCone`: those touching the cone when met);
* `rho_applyGates_eq_rho_gatesInCone`, `rho_determined_by_cone` (reading (ii)): the reduced state on `R`
  is that of the gates inside the cone alone; the cone has at most `2 ^ |C| * |R|` qubits, at most
  `|C| * |cone|` gates inside it, and the state produced by those gates is carried by the `2 ^ |cone|`
  strings that are zero off the cone (`ZeroOff`, `card_zeroOffStrings`). For a fixed depth all three
  numbers are `2 ^ O(|R|)` and do not depend on `n`.
* `card_bcone_le_two_mul`: a matching layer at most doubles a set. (A layer that is not a matching can
  chain `(a,b)`, `(b,c)`, `(c,d)` and grow the cone by more than a factor two: the bound needs the
  layers to be matchings.)

**How.** A layer of maximum degree `Δ` has at most `Δ * |S|` edges touching `S`, so it multiplies the
size of the cone by at most `1 + Δ`; the geometric sum of the cone sizes gives `(1 + Δ) ^ L - 1`. A
matching layer adds at most one new qubit per qubit of the set: each gate entering the cone touches the
starting set, and distinct gates have disjoint supports. The determination is the Heisenberg picture
(`heisenberg_support` of `OperatorSupport.lean`, `rho_eq_pullback` of `BackwardConeIndependence.lean`):
a gate whose support misses the cone commutes with the pulled-back operator (`IsOp.conj_of_disjoint`),
so dropping it changes nothing.

**Not formalised.** A runtime model: the cost `2 ^ O(|R|)` is read as the number of amplitudes that
carry the state, not as a count of arithmetic operations. The numbers of E5 (`4 × 3` grid, cones of 2–8
qubits, recomputation error at most `1.2e-15`, 0 of 24 local changes seen by the local cut) are checked
numerically by a probe script.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.GadgetObstructionPhase

open scoped BigOperators Matrix
open QuantumComplexityTheory.Shallow2DBoundary

/-- The edges of `E` with at least one endpoint in `S`: the gates of the layer that act on `S`. -/
def touching {N : ℕ} (E : Finset (Fin N × Fin N)) (S : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  E.filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)

/-- **Maximum degree at most `Δ`**: at most `Δ` edges of `E` touch any given qubit. -/
def MaxDegree {N : ℕ} (E : Finset (Fin N × Fin N)) (Δ : ℕ) : Prop :=
  ∀ v : Fin N, (touching E {v}).card ≤ Δ

/-- **At most `Δ` edges per qubit of `S` touch `S`.** -/
lemma card_touching_le {N : ℕ} (E : Finset (Fin N × Fin N)) (S : Finset (Fin N)) {Δ : ℕ}
    (hΔ : MaxDegree E Δ) :
    (touching E S).card ≤ Δ * S.card := by
  classical
  have hsub : touching E S ⊆ S.biUnion (fun u => touching E {u}) := by
    intro e he
    simp only [touching, Finset.mem_filter] at he
    simp only [Finset.mem_biUnion]
    rcases he.2 with h | h
    · exact ⟨e.1, h, Finset.mem_filter.mpr ⟨he.1, Or.inl (Finset.mem_singleton.mpr rfl)⟩⟩
    · exact ⟨e.2, h, Finset.mem_filter.mpr ⟨he.1, Or.inr (Finset.mem_singleton.mpr rfl)⟩⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans Finset.card_biUnion_le ?_
  calc ∑ u ∈ S, (touching E {u}).card
      ≤ ∑ _u ∈ S, Δ := Finset.sum_le_sum fun u _ => hΔ u
    _ = Δ * S.card := by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_comm _ _

/-- **One layer of maximum degree `Δ` multiplies the size of a set by at most `1 + Δ`.** -/
lemma card_neighborsOf_le_of_maxDegree {N : ℕ} (E : Finset (Fin N × Fin N)) (S : Finset (Fin N))
    {Δ : ℕ} (hΔ : MaxDegree E Δ) :
    (neighborsOf E S).card ≤ (1 + Δ) * S.card := by
  have h1 : (neighborsOf E S).card ≤ S.card + (touching E S).card := by
    unfold neighborsOf touching
    refine (Finset.card_union_le _ _).trans ?_
    refine Nat.add_le_add_left ?_ _
    exact Finset.card_image_le
  have h2 := card_touching_le E S hΔ
  calc (neighborsOf E S).card ≤ S.card + (touching E S).card := h1
    _ ≤ S.card + Δ * S.card := Nat.add_le_add_left h2 _
    _ = (1 + Δ) * S.card := by ring

/-- **The cone through `L` layers of maximum degree `Δ` has at most `(1 + Δ) ^ L * |S|` qubits.** -/
theorem card_coneFrom_le_of_maxDegree {N : ℕ} (S : Finset (Fin N)) (ls : List (Finset (Fin N × Fin N)))
    {Δ : ℕ} (hΔ : ∀ E ∈ ls, MaxDegree E Δ) :
    (coneFrom S ls).card ≤ (1 + Δ) ^ ls.length * S.card := by
  induction ls generalizing S with
  | nil => simp [coneFrom]
  | cons E rest ih =>
      have h1 : (neighborsOf E S).card ≤ (1 + Δ) * S.card :=
        card_neighborsOf_le_of_maxDegree E S (hΔ E (List.mem_cons_self ..))
      have h2 := ih (neighborsOf E S) (fun E' hE' => hΔ E' (List.mem_cons_of_mem _ hE'))
      rw [coneFrom, List.length_cons, pow_succ (1 + Δ) rest.length]
      refine le_trans h2 ?_
      refine le_trans (Nat.mul_le_mul_left _ h1) ?_
      ring_nf
      exact le_refl _

/-- **P27-9, the size of the cone of one control qubit.** -/
theorem card_coneAt_le_of_maxDegree {N : ℕ} (v : Fin N) (ls : List (Finset (Fin N × Fin N)))
    {Δ : ℕ} (hΔ : ∀ E ∈ ls, MaxDegree E Δ) :
    (coneAt v ls).card ≤ (1 + Δ) ^ ls.length := by
  have h := card_coneFrom_le_of_maxDegree ({v} : Finset (Fin N)) ls hΔ
  simpa [coneAt] using h

/-- Through `2 * d` layers the bound is `(1 + Δ) ^ (2 * d)`. -/
theorem card_coneAt_le_two_mul {N : ℕ} (v : Fin N) (d : ℕ) (ls : List (Finset (Fin N × Fin N)))
    (hlen : ls.length = 2 * d) {Δ : ℕ} (hΔ : ∀ E ∈ ls, MaxDegree E Δ) :
    (coneAt v ls).card ≤ (1 + Δ) ^ (2 * d) := by
  have h := card_coneAt_le_of_maxDegree v ls hΔ
  rw [hlen] at h
  exact h

/-- **The gates inside the cone**: in each layer, the gates touching the cone at that layer. -/
def coneGates {N : ℕ} : Finset (Fin N) → List (Finset (Fin N × Fin N)) → ℕ
  | _, [] => 0
  | S, E :: rest => (touching E S).card + coneGates (neighborsOf E S) rest

/-- **The gates inside the cone, plus the size of the set, are at most `(1 + Δ) ^ L * |S|`.** -/
theorem coneGates_add_card_le {N : ℕ} (S : Finset (Fin N)) (ls : List (Finset (Fin N × Fin N)))
    {Δ : ℕ} (hΔ : ∀ E ∈ ls, MaxDegree E Δ) :
    coneGates S ls + S.card ≤ (1 + Δ) ^ ls.length * S.card := by
  induction ls generalizing S with
  | nil => simp [coneGates]
  | cons E rest ih =>
      have h1 : (touching E S).card ≤ Δ * S.card :=
        card_touching_le E S (hΔ E (List.mem_cons_self ..))
      have h2 : (neighborsOf E S).card ≤ (1 + Δ) * S.card :=
        card_neighborsOf_le_of_maxDegree E S (hΔ E (List.mem_cons_self ..))
      have h3 := ih (neighborsOf E S) (fun E' hE' => hΔ E' (List.mem_cons_of_mem _ hE'))
      have hge : 1 ≤ (1 + Δ) ^ rest.length := Nat.one_le_pow _ _ (by omega)
      obtain ⟨A, hA⟩ : ∃ A, (1 + Δ) ^ rest.length = A + 1 :=
        ⟨_, (Nat.sub_add_cancel hge).symm⟩
      rw [hA] at h3
      rw [add_mul, one_mul] at h3
      have h5 : A * (neighborsOf E S).card ≤ A * ((1 + Δ) * S.card) :=
        Nat.mul_le_mul_left _ h2
      have hid : Δ * S.card + A * ((1 + Δ) * S.card) + S.card
          = (A + 1) * (1 + Δ) * S.card := by ring
      simp only [coneGates]
      rw [List.length_cons, pow_succ (1 + Δ) rest.length, hA]
      calc (touching E S).card + coneGates (neighborsOf E S) rest + S.card
          ≤ Δ * S.card + A * (neighborsOf E S).card + S.card := by omega
        _ ≤ Δ * S.card + A * ((1 + Δ) * S.card) + S.card :=
            Nat.add_le_add (Nat.add_le_add_left h5 _) (le_refl _)
        _ = (A + 1) * (1 + Δ) * S.card := hid

/-- **P27-9, the number of gates inside the cone of one control qubit: at most `(1 + Δ) ^ L - 1`.** -/
theorem coneGates_le_of_maxDegree {N : ℕ} (v : Fin N) (ls : List (Finset (Fin N × Fin N)))
    {Δ : ℕ} (hΔ : ∀ E ∈ ls, MaxDegree E Δ) :
    coneGates {v} ls ≤ (1 + Δ) ^ ls.length - 1 := by
  have h := coneGates_add_card_le ({v} : Finset (Fin N)) ls hΔ
  simp only [Finset.card_singleton] at h
  omega

/-- Through `2 * d` layers the bound is `(1 + Δ) ^ (2 * d) - 1`. -/
theorem coneGates_le_two_mul {N : ℕ} (v : Fin N) (d : ℕ) (ls : List (Finset (Fin N × Fin N)))
    (hlen : ls.length = 2 * d) {Δ : ℕ} (hΔ : ∀ E ∈ ls, MaxDegree E Δ) :
    coneGates {v} ls ≤ (1 + Δ) ^ (2 * d) - 1 := by
  have h := coneGates_le_of_maxDegree v ls hΔ
  rw [hlen] at h
  exact h

/-- **(i) of P27-9: at most `Δ` gates of a layer are controlled by a given qubit.** -/
theorem gates_touching_le {N : ℕ} (E : Finset (Fin N × Fin N)) (c : Fin N) {Δ : ℕ}
    (hΔ : MaxDegree E Δ) :
    (touching E {c}).card ≤ Δ := hΔ c


/-! ### 4. The gate-list model: the reduced state is determined by the gates inside the cone -/

/-- **The gates inside the backward cone of `A`**: read in the order of `applyGates` (last applied
first), the gates that touch the cone at the moment they are met. -/
def gatesInCone {n : ℕ} : Finset (Fin n) → List (Gate n) → List (Gate n)
  | _, [] => []
  | A, g :: gs =>
      if (A ∩ gateSupport g).Nonempty then g :: gatesInCone (A ∪ gateSupport g) gs
      else gatesInCone A gs

lemma gatesInCone_cons_of_touch {n : ℕ} {A : Finset (Fin n)} {g : Gate n} {gs : List (Gate n)}
    (h : (A ∩ gateSupport g).Nonempty) :
    gatesInCone A (g :: gs) = g :: gatesInCone (A ∪ gateSupport g) gs := by
  rw [gatesInCone, ite_eq_left h]

lemma gatesInCone_cons_of_notTouch {n : ℕ} {A : Finset (Fin n)} {g : Gate n} {gs : List (Gate n)}
    (h : ¬ (A ∩ gateSupport g).Nonempty) :
    gatesInCone A (g :: gs) = gatesInCone A gs := by
  rw [gatesInCone, ite_eq_right h]

/-- The gates inside the cone are a sublist of the gates. -/
lemma gatesInCone_sublist {n : ℕ} (A : Finset (Fin n)) (gs : List (Gate n)) :
    List.Sublist (gatesInCone A gs) gs := by
  induction gs generalizing A with
  | nil => exact List.Sublist.refl _
  | cons g gs ih =>
      by_cases h : (A ∩ gateSupport g).Nonempty
      · rw [gatesInCone_cons_of_touch h]
        exact List.Sublist.cons_cons g (ih (A ∪ gateSupport g))
      · rw [gatesInCone_cons_of_notTouch h]
        exact List.Sublist.cons g (ih A)

/-- **Every gate inside the cone acts inside the cone.** -/
lemma gateSupport_subset_bcone_of_mem_gatesInCone {n : ℕ} (A : Finset (Fin n)) :
    ∀ (gs : List (Gate n)) (g : Gate n), g ∈ gatesInCone A gs → gateSupport g ⊆ bcone A gs := by
  intro gs
  induction gs generalizing A with
  | nil =>
      intro g hg
      simp [gatesInCone] at hg
  | cons g₀ gs ih =>
      intro g hg
      by_cases h : (A ∩ gateSupport g₀).Nonempty
      · rw [gatesInCone_cons_of_touch h] at hg
        rw [bcone_cons, ite_eq_left h]
        rcases List.mem_cons.mp hg with rfl | hg
        · exact subset_trans (Finset.subset_union_right) (subset_bcone gs _)
        · exact ih _ g hg
      · rw [gatesInCone_cons_of_notTouch h] at hg
        rw [bcone_cons, ite_eq_right h]
        exact ih _ g hg

/-- Pulling back through one more gate. -/
lemma pullback_cons {n : ℕ} (g : Gate n) (gs : List (Gate n)) (P : Matrix (BitString n) (BitString n) ℂ) :
    (circuitMatrix (g :: gs))ᴴ * P * circuitMatrix (g :: gs)
      = (circuitMatrix gs)ᴴ * ((gateMatrix g)ᴴ * P * gateMatrix g) * circuitMatrix gs := by
  rw [circuitMatrix_cons, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **Pulling an operator on `A` back through the gates uses only the gates inside the cone.** -/
theorem pullback_eq_pullback_gatesInCone {n : ℕ} (gs : List (Gate n)) :
    ∀ (A : Finset (Fin n)) (F : Matrix (BitString n) (BitString n) ℂ), IsOp A F →
      (circuitMatrix gs)ᴴ * F * circuitMatrix gs
        = (circuitMatrix (gatesInCone A gs))ᴴ * F * circuitMatrix (gatesInCone A gs) := by
  induction gs with
  | nil =>
      intro A F _
      simp [circuitMatrix, gatesInCone]
  | cons g gs ih =>
      intro A F hF
      by_cases h : (A ∩ gateSupport g).Nonempty
      · rw [gatesInCone_cons_of_touch h, pullback_cons, pullback_cons]
        exact ih (A ∪ gateSupport g) _ (IsOp.conj hF (isOp_gateMatrix g))
      · have hd : Disjoint A (gateSupport g) :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
        have hconj : (gateMatrix g)ᴴ * F * gateMatrix g = F :=
          IsOp.conj_of_disjoint hF (isOp_gateMatrix g) hd (gateMatrix_unitary g).1
        rw [gatesInCone_cons_of_notTouch h, pullback_cons, hconj]
        exact ih A F hF

/-- **P27-9 (ii), the determination.** An entry of the reduced state on `S` after the gates is the
same entry after the gates inside the backward cone of `S` only. -/
theorem rho_applyGates_eq_rho_gatesInCone {n : ℕ} (gs : List (Gate n)) (S : Finset (Fin n))
    (a b : ↥S → Bool) :
    rho (applyGates gs (allZeroState n)) S a b
      = rho (applyGates (gatesInCone S gs) (allZeroState n)) S a b := by
  rw [rho_eq_pullback gs S a b, rho_eq_pullback (gatesInCone S gs) S a b,
    pullback_eq_pullback_gatesInCone gs S (rhoOp S b a) (isOp_rhoOp S b a)]

/-- **Layer by layer**: the cone through a concatenation is the cone through the first list, then
through the rest. -/
lemma bcone_append {n : ℕ} (A : Finset (Fin n)) (L gs : List (Gate n)) :
    bcone A (L ++ gs) = bcone (bcone A L) gs := by
  induction L generalizing A with
  | nil => rfl
  | cons g L ih => rw [List.cons_append, bcone_cons, bcone_cons, ih]

/-- **Layer by layer**: the gates inside the cone split along the concatenation. -/
lemma gatesInCone_append {n : ℕ} (A : Finset (Fin n)) (L gs : List (Gate n)) :
    gatesInCone A (L ++ gs) = gatesInCone A L ++ gatesInCone (bcone A L) gs := by
  induction L generalizing A with
  | nil => rfl
  | cons g L ih =>
      by_cases h : (A ∩ gateSupport g).Nonempty
      · have h4 : bcone A (g :: L) = bcone (A ∪ gateSupport g) L := by
          rw [bcone_cons, ite_eq_left h]
        rw [List.cons_append, gatesInCone_cons_of_touch h, gatesInCone_cons_of_touch h, ih
          (A ∪ gateSupport g), h4, List.cons_append]
      · have h4 : bcone A (g :: L) = bcone A L := by rw [bcone_cons, ite_eq_right h]
        rw [List.cons_append, gatesInCone_cons_of_notTouch h, gatesInCone_cons_of_notTouch h, ih A, h4]

/-- The union of the supports of a list of gates. -/
def supportUnion {n : ℕ} (l : List (Gate n)) : Finset (Fin n) :=
  l.foldr (fun g U => gateSupport g ∪ U) ∅

/-- **The cone is the starting set plus the supports of the gates inside it.** -/
lemma bcone_eq_union {n : ℕ} (A : Finset (Fin n)) (gs : List (Gate n)) :
    bcone A gs = A ∪ supportUnion (gatesInCone A gs) := by
  induction gs generalizing A with
  | nil => simp [bcone, gatesInCone, supportUnion]
  | cons g gs ih =>
      by_cases h : (A ∩ gateSupport g).Nonempty
      · rw [bcone_cons, ite_eq_left h, gatesInCone_cons_of_touch h, ih (A ∪ gateSupport g), supportUnion]
        exact Finset.union_assoc A (gateSupport g) _
      · rw [bcone_cons, ite_eq_right h, gatesInCone_cons_of_notTouch h, ih]


/-! ### 5. Matching layers: a layer at most doubles the cone -/

/-- **A layer is a matching**: its gates are pairwise distinct and act on disjoint qubits. -/
def IsMatchingLayer {n : ℕ} (L : List (Gate n)) : Prop :=
  L.Nodup ∧ ∀ g₁ ∈ L, ∀ g₂ ∈ L, g₁ ≠ g₂ → Disjoint (gateSupport g₁) (gateSupport g₂)

lemma card_gateSupport_le_two {n : ℕ} (g : Gate n) : (gateSupport g).card ≤ 2 := by
  cases g with
  | H i => simp [gateSupport]
  | RY i _ => simp [gateSupport]
  | RZ i _ => simp [gateSupport]
  | CZ i j =>
      simp only [gateSupport]
      have h := Finset.card_insert_le (i : Fin n) ({j} : Finset (Fin n))
      simp only [Finset.card_singleton] at h
      omega
  | CPhase i j _ =>
      simp only [gateSupport]
      have h := Finset.card_insert_le (i : Fin n) ({j} : Finset (Fin n))
      simp only [Finset.card_singleton] at h
      omega

lemma supportUnion_nil {n : ℕ} : supportUnion ([] : List (Gate n)) = ∅ := rfl

lemma supportUnion_cons {n : ℕ} (g : Gate n) (l : List (Gate n)) :
    supportUnion (g :: l) = gateSupport g ∪ supportUnion l := rfl

/-- The sum of ones over a finite set is its size. -/
lemma sum_ones {α : Type*} [DecidableEq α] (s : Finset α) : ∑ _g ∈ s, (1 : ℕ) = s.card := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]

/-- Membership in the union of the supports. -/
lemma mem_supportUnion {n : ℕ} (l : List (Gate n)) (x : Fin n) :
    x ∈ supportUnion l ↔ ∃ g ∈ l, x ∈ gateSupport g := by
  induction l with
  | nil => simp [supportUnion_nil]
  | cons g l ih =>
      rw [supportUnion_cons]
      simp only [Finset.mem_union, ih]
      constructor
      · rintro (h | ⟨g', hg', hx⟩)
        · exact ⟨g, List.mem_cons_self .., h⟩
        · exact ⟨g', List.mem_cons_of_mem _ hg', hx⟩
      · rintro ⟨g', hg', hx⟩
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact Or.inl hx
        · exact Or.inr ⟨g', hg', hx⟩

/-- The matching property of the tail of a matching layer. -/
lemma IsMatchingLayer.tail {n : ℕ} {g : Gate n} {L : List (Gate n)} (hL : IsMatchingLayer (g :: L)) :
    IsMatchingLayer L :=
  ⟨(List.nodup_cons.mp hL.1).2, fun g₁ hg₁ g₂ hg₂ hne =>
    hL.2 g₁ (List.mem_cons_of_mem _ hg₁) g₂ (List.mem_cons_of_mem _ hg₂) hne⟩

/-- **Inside a matching layer, every gate that enters the cone touches the starting set.** -/
lemma gatesInCone_touch {n : ℕ} (L : List (Gate n)) (hL : IsMatchingLayer L) :
    ∀ (A : Finset (Fin n)) (g : Gate n), g ∈ gatesInCone A L → (A ∩ gateSupport g).Nonempty := by
  induction L with
  | nil =>
      intro A g hg
      simp [gatesInCone] at hg
  | cons g₀ L ih =>
      intro A g hg
      by_cases h : (A ∩ gateSupport g₀).Nonempty
      · rw [gatesInCone_cons_of_touch h] at hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact h
        · have hmemL : g ∈ L := (gatesInCone_sublist _ L).mem hg
          have hne : g ≠ g₀ := fun he => (List.nodup_cons.mp hL.1).1 (he ▸ hmemL)
          obtain ⟨v, hv⟩ := ih hL.tail (A ∪ gateSupport g₀) g hg
          simp only [Finset.mem_inter, Finset.mem_union] at hv
          rcases hv.1 with hA | hsup
          · exact ⟨v, Finset.mem_inter.mpr ⟨hA, hv.2⟩⟩
          · exact (Finset.disjoint_left.mp
              (hL.2 g (List.mem_cons_of_mem _ hmemL) g₀ (List.mem_cons_self ..) hne) hv.2 hsup).elim
      · rw [gatesInCone_cons_of_notTouch h] at hg
        exact ih hL.tail A g hg

open scoped Classical in
/-- For a matching layer, the gates inside the cone of `A` are distinct with disjoint supports, and
their intersections with `A` are disjoint nonempty subsets of `A`. -/
lemma card_sum_inter_le {n : ℕ} (L : List (Gate n)) (hL : IsMatchingLayer L) (A : Finset (Fin n)) :
    ((gatesInCone A L).toFinset.biUnion (fun g => gateSupport g ∩ A)).card
        = ∑ g ∈ (gatesInCone A L).toFinset, (gateSupport g ∩ A).card
      ∧ ∑ g ∈ (gatesInCone A L).toFinset, (gateSupport g ∩ A).card ≤ A.card
      ∧ (gatesInCone A L).Nodup
      ∧ ∀ g₁ ∈ gatesInCone A L, ∀ g₂ ∈ gatesInCone A L, g₁ ≠ g₂ →
          Disjoint (gateSupport g₁) (gateSupport g₂) := by
  classical
  have hsub := gatesInCone_sublist A L
  have hTnd : (gatesInCone A L).Nodup := hL.1.sublist hsub
  have hTmem : ∀ g ∈ gatesInCone A L, g ∈ L := fun g hg => hsub.mem hg
  have hTdisj : ∀ g₁ ∈ gatesInCone A L, ∀ g₂ ∈ gatesInCone A L, g₁ ≠ g₂ →
      Disjoint (gateSupport g₁) (gateSupport g₂) :=
    fun g₁ hg₁ g₂ hg₂ hne => hL.2 g₁ (hTmem g₁ hg₁) g₂ (hTmem g₂ hg₂) hne
  have hpd : Set.PairwiseDisjoint ((gatesInCone A L).toFinset) (fun g => gateSupport g ∩ A) := by
    intro g₁ hg₁ g₂ hg₂ hne
    have hd := hTdisj g₁ (List.mem_toFinset.mp hg₁) g₂ (List.mem_toFinset.mp hg₂) hne
    exact Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left hd)
  refine ⟨Finset.card_biUnion hpd, ?_, hTnd, hTdisj⟩
  refine le_trans (le_of_eq (Finset.card_biUnion hpd).symm) (Finset.card_le_card ?_)
  exact Finset.biUnion_subset.mpr fun g _ => Finset.inter_subset_right

/-- **Inside a matching layer, at most `|A|` gates enter the cone of `A`.** -/
lemma length_gatesInCone_le_of_isMatchingLayer {n : ℕ} (L : List (Gate n))
    (hL : IsMatchingLayer L) (A : Finset (Fin n)) :
    (gatesInCone A L).length ≤ A.card := by
  classical
  obtain ⟨-, hintle, hTnd, -⟩ := card_sum_inter_le L hL A
  have hone : ∀ g ∈ (gatesInCone A L).toFinset, 1 ≤ (gateSupport g ∩ A).card := by
    intro g hg
    have hne := gatesInCone_touch L hL A g (List.mem_toFinset.mp hg)
    rw [Finset.inter_comm] at hne
    exact Finset.Nonempty.card_pos hne
  calc (gatesInCone A L).length = ((gatesInCone A L).toFinset).card := (List.toFinset_card_of_nodup hTnd).symm
    _ = ∑ _g ∈ (gatesInCone A L).toFinset, (1 : ℕ) := (sum_ones _).symm
    _ ≤ ∑ g ∈ (gatesInCone A L).toFinset, (gateSupport g ∩ A).card := Finset.sum_le_sum hone
    _ ≤ A.card := hintle

/-- **A matching layer at most doubles a set.** -/
theorem card_bcone_le_two_mul {n : ℕ} (L : List (Gate n)) (hL : IsMatchingLayer L) (A : Finset (Fin n)) :
    (bcone A L).card ≤ 2 * A.card := by
  classical
  obtain ⟨hbi, hintle, hTnd, hTdisj⟩ := card_sum_inter_le L hL A
  have hone : ∀ g ∈ (gatesInCone A L).toFinset, 1 ≤ (gateSupport g ∩ A).card := by
    intro g hg
    have hne := gatesInCone_touch L hL A g (List.mem_toFinset.mp hg)
    rw [Finset.inter_comm] at hne
    exact Finset.Nonempty.card_pos hne
  have hsd : ∀ g ∈ (gatesInCone A L).toFinset, ((gateSupport g) \ A).card ≤ 1 := by
    intro g hg
    have h1 := Finset.card_sdiff_add_card_inter (gateSupport g) A
    have h2 := card_gateSupport_le_two g
    have h3 := hone g hg
    omega
  have hsdsum : ∑ g ∈ (gatesInCone A L).toFinset, ((gateSupport g) \ A).card
      ≤ ((gatesInCone A L).toFinset).card := by
    calc ∑ g ∈ (gatesInCone A L).toFinset, ((gateSupport g) \ A).card
        ≤ ∑ _g ∈ (gatesInCone A L).toFinset, (1 : ℕ) :=
          Finset.sum_le_sum fun g hg => hsd g hg
      _ = ((gatesInCone A L).toFinset).card := sum_ones _
  have hTcard : ((gatesInCone A L).toFinset).card ≤ A.card := by
    calc ((gatesInCone A L).toFinset).card = ∑ _g ∈ (gatesInCone A L).toFinset, (1 : ℕ) :=
          (sum_ones _).symm
      _ ≤ ∑ g ∈ (gatesInCone A L).toFinset, (gateSupport g ∩ A).card := Finset.sum_le_sum hone
      _ ≤ A.card := hintle
  -- the part of the union outside `A`: at most one new qubit per gate
  have hU : (supportUnion (gatesInCone A L) \ A)
      ⊆ ((gatesInCone A L).toFinset).biUnion (fun g => (gateSupport g) \ A) := by
    intro x hx
    obtain ⟨hxU, hxA⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨g, hg, hxg⟩ := (mem_supportUnion _ x).mp hxU
    exact Finset.mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr hg, Finset.mem_sdiff.mpr ⟨hxg, hxA⟩⟩
  have hUle : ((supportUnion (gatesInCone A L)) \ A).card ≤ ((gatesInCone A L).toFinset).card := by
    refine le_trans (Finset.card_le_card hU) ?_
    refine le_trans Finset.card_biUnion_le ?_
    calc ∑ g ∈ (gatesInCone A L).toFinset, ((gateSupport g) \ A).card
        ≤ ∑ _g ∈ (gatesInCone A L).toFinset, (1 : ℕ) := Finset.sum_le_sum fun g hg => hsd g hg
      _ = ((gatesInCone A L).toFinset).card := sum_ones _
  have hsplit : A ∪ supportUnion (gatesInCone A L)
      = A ∪ (supportUnion (gatesInCone A L) \ A) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [bcone_eq_union, hsplit, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  calc A.card + ((supportUnion (gatesInCone A L)) \ A).card
      ≤ A.card + ((gatesInCone A L).toFinset).card := Nat.add_le_add_left hUle _
    _ ≤ 2 * A.card := by omega


/-! ### 6. Circuits of matching layers: P27-9 (ii) -/

open scoped Classical in
/-- **Through a circuit of matching layers the cone has at most `2 ^ |C| * |A|` qubits.** -/
theorem card_bcone_flatten_le {n : ℕ} :
    ∀ (C : List (List (Gate n))), (∀ L ∈ C, IsMatchingLayer L) →
      ∀ (A : Finset (Fin n)), (bcone A C.flatten).card ≤ 2 ^ C.length * A.card := by
  intro C
  induction C with
  | nil =>
      intro _ A
      show (bcone A ([] : List (Gate n))).card ≤ _
      simp [bcone]
  | cons L C ih =>
      intro hC A
      have hL := card_bcone_le_two_mul L (hC L (List.mem_cons_self ..)) A
      have hih := ih (fun L' hL' => hC L' (List.mem_cons_of_mem _ hL')) (bcone A L)
      rw [List.flatten_cons, bcone_append, List.length_cons]
      calc (bcone (bcone A L) C.flatten).card ≤ 2 ^ C.length * (bcone A L).card := hih
        _ ≤ 2 ^ C.length * (2 * A.card) := Nat.mul_le_mul_left _ hL
        _ = 2 ^ (C.length + 1) * A.card := by rw [pow_succ]; ring

open scoped Classical in
/-- **The gates inside the cone of a circuit of matching layers are at most `|C| * |cone|`.** -/
theorem length_gatesInCone_flatten_le {n : ℕ} :
    ∀ (C : List (List (Gate n))), (∀ L ∈ C, IsMatchingLayer L) →
      ∀ (A : Finset (Fin n)),
        (gatesInCone A C.flatten).length ≤ C.length * (bcone A C.flatten).card := by
  intro C
  induction C with
  | nil =>
      intro _ A
      show (gatesInCone A ([] : List (Gate n))).length ≤ _
      simp [gatesInCone]
  | cons L C ih =>
      intro hC A
      have hL : (gatesInCone A L).length ≤ (bcone A L).card :=
        le_trans (length_gatesInCone_le_of_isMatchingLayer L (hC L (List.mem_cons_self ..)) A)
          (Finset.card_le_card (subset_bcone L A))
      have hih := ih (fun L' hL' => hC L' (List.mem_cons_of_mem _ hL')) (bcone A L)
      have hsub : (bcone A L).card ≤ (bcone (bcone A L) C.flatten).card :=
        Finset.card_le_card (subset_bcone C.flatten _)
      rw [List.flatten_cons, gatesInCone_append, List.length_append, List.length_cons, bcone_append]
      calc (gatesInCone A L).length + (gatesInCone (bcone A L) C.flatten).length
          ≤ (bcone A L).card + C.length * (bcone (bcone A L) C.flatten).card :=
            Nat.add_le_add hL hih
        _ ≤ (bcone (bcone A L) C.flatten).card + C.length * (bcone (bcone A L) C.flatten).card :=
            Nat.add_le_add_right hsub _
        _ = (C.length + 1) * (bcone (bcone A L) C.flatten).card := by ring

/-- **A state carried by the strings that are zero off `S`.** -/
def ZeroOff {n : ℕ} (S : Finset (Fin n)) (ψ : State n) : Prop :=
  ∀ x : BitString n, (∃ q ∉ S, x q = true) → ψ x = 0

lemma zeroOff_allZeroState {n : ℕ} (S : Finset (Fin n)) : ZeroOff S (allZeroState n) := by
  intro x hx
  obtain ⟨q, hqS, hqx⟩ := hx
  have h : ¬ (∀ q' : Fin n, x q' = false) := by
    intro hall
    rw [hall q] at hqx
    exact Bool.noConfusion hqx
  simp [allZeroState, h]

lemma zeroOff_apply1q {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) {U : Matrix2} {ψ : State n}
    (hψ : ZeroOff S ψ) : ZeroOff S (apply1q U i ψ) := by
  intro x hx
  obtain ⟨q, hqS, hqx⟩ := hx
  have hqi : q ≠ i := fun h => hqS (by rw [h]; exact hi)
  show ∑ b : Bool, U _ _ * ψ (Function.update x i b) = 0
  apply Finset.sum_eq_zero
  intro b _
  have h0 : ψ (Function.update x i b) = 0 := by
    refine hψ (Function.update x i b) ⟨q, hqS, ?_⟩
    rw [Function.update_of_ne hqi]
    exact hqx
  rw [h0, mul_zero]

/-- A gate acting inside `S` keeps the state carried by the strings zero off `S`. -/
lemma zeroOff_applyGate {n : ℕ} {S : Finset (Fin n)} {g : Gate n} {ψ : State n}
    (hg : gateSupport g ⊆ S) (hψ : ZeroOff S ψ) : ZeroOff S (applyGate g ψ) := by
  intro x hx
  cases g with
  | H i =>
      have hi : i ∈ S := hg (by simp [gateSupport])
      exact zeroOff_apply1q hi hψ x hx
  | RY i _ =>
      have hi : i ∈ S := hg (by simp [gateSupport])
      exact zeroOff_apply1q hi hψ x hx
  | RZ i _ =>
      have hi : i ∈ S := hg (by simp [gateSupport])
      exact zeroOff_apply1q hi hψ x hx
  | CZ i j =>
      show (if x i = true ∧ x j = true then -ψ x else ψ x) = 0
      split
      · rw [hψ x hx]; ring
      · exact hψ x hx
  | CPhase i j _ =>
      show (if x i = true ∧ x j = true then Complex.exp _ * ψ x else ψ x) = 0
      split
      · rw [hψ x hx]; ring
      · exact hψ x hx

lemma zeroOff_applyGates {n : ℕ} {S : Finset (Fin n)} {gs : List (Gate n)} {ψ : State n}
    (h : ∀ g ∈ gs, gateSupport g ⊆ S) (hψ : ZeroOff S ψ) : ZeroOff S (applyGates gs ψ) := by
  induction gs with
  | nil => exact hψ
  | cons g gs ih =>
      rw [applyGates_cons]
      exact zeroOff_applyGate (h g (List.mem_cons_self ..))
        (ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))

/-- **The state produced by the gates inside the cone is carried by the strings zero off the cone.** -/
theorem zeroOff_applyGates_gatesInCone {n : ℕ} (S : Finset (Fin n)) (gs : List (Gate n)) :
    ZeroOff (bcone S gs) (applyGates (gatesInCone S gs) (allZeroState n)) :=
  zeroOff_applyGates (fun g hg => gateSupport_subset_bcone_of_mem_gatesInCone S gs g hg)
    (zeroOff_allZeroState _)

/-- The strings that are zero off `S` are the assignments on `S`. -/
def zeroOffStringsEquiv {n : ℕ} (S : Finset (Fin n)) :
    {x : BitString n // ∀ q ∉ S, x q = false} ≃ (↥S → Bool) where
  toFun x q := x.1 q.1
  invFun a := ⟨fun q => if h : q ∈ S then a ⟨q, h⟩ else false, by intro q hq; simp [hq]⟩
  left_inv := by
    intro x
    have h : (fun q => if h : q ∈ S then x.1 q else false) = x.1 := by
      funext q
      by_cases hq : q ∈ S
      · simp [hq]
      · simp [hq, x.2 q hq]
    exact Subtype.ext h
  right_inv := by
    intro a
    funext q
    show (if h : (q : Fin n) ∈ S then a ⟨q, h⟩ else false) = a q
    rw [dite_eq_left q.2]

/-- **There are `2 ^ |S|` strings zero off `S`.** -/
theorem card_zeroOffStrings {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card {x : BitString n // ∀ q ∉ S, x q = false} = 2 ^ S.card := by
  rw [← Fintype.card_congr (zeroOffStringsEquiv S).symm, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_bool]

open scoped Classical in
/-- **P27-9 (ii).** For a circuit whose layers are matchings and the all-zero input, the reduced
state on `R` is the reduced state of the gates inside the backward cone of `R` alone; the cone has
at most `2 ^ |C| * |R|` qubits and at most `|C| * |cone|` gates inside it; the state produced by
those gates is carried by the `2 ^ |cone|` strings that are zero off the cone. None of these numbers
depends on `n`. -/
theorem rho_determined_by_cone {n : ℕ} (C : Circuit n)
    (hC : ∀ L ∈ (show List (List (Gate n)) from C), IsMatchingLayer L)
    (R : Finset (Fin n)) (a b : ↥R → Bool) :
    rho (applyCircuit C (allZeroState n)) R a b
        = rho (applyGates (gatesInCone R C.flatten) (allZeroState n)) R a b
      ∧ (bcone R C.flatten).card ≤ 2 ^ C.length * R.card
      ∧ (gatesInCone R C.flatten).length ≤ C.length * (bcone R C.flatten).card
      ∧ ZeroOff (bcone R C.flatten) (applyGates (gatesInCone R C.flatten) (allZeroState n))
      ∧ Fintype.card {x : BitString n // ∀ q ∉ bcone R C.flatten, x q = false}
          = 2 ^ (bcone R C.flatten).card := by
  refine ⟨?_, card_bcone_flatten_le (show List (List (Gate n)) from C) hC R,
    length_gatesInCone_flatten_le (show List (List (Gate n)) from C) hC R,
    zeroOff_applyGates_gatesInCone R C.flatten, card_zeroOffStrings _⟩
  rw [applyCircuit_eq_applyGates_flatten]
  exact rho_applyGates_eq_rho_gatesInCone _ R a b
end QuantumComplexityTheory.Shallow2DBoundary.GadgetObstructionPhase
