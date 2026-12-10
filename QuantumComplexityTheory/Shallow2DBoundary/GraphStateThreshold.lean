/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.TensorWitness
import QuantumComplexityTheory.Shallow2DBoundary.GraphPauliAnticommute
import QuantumComplexityTheory.Shallow2DBoundary.RankOnePureMarginal
import QuantumComplexityTheory.Shallow2DBoundary.CutRankGeneratorBound
import QuantumComplexityTheory.Shallow2DBoundary.PiSplit
import QuantumComplexityTheory.Shallow2DBoundary.LightconeIndependence

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# Graph states: the witness size on a cut with a crossing edge

Source: `PAPER-STRUCTURED-v19.md`, proposition P9.91 (source doc P27-6), part (ii). This file does not
contain parts (i) and (iii) of the proposition.

**Theorem (`tx_le_one_add_deg_of_cutRank_ge_two`).** Let `G` be a simple graph (stored once per edge) and
`S` a cut whose cut matrix of the graph state has rank at least two. Let `Δ` be any bound on the degrees,
`|N(v)| ≤ Δ` for all `v`. Then `t_×(S) ≤ 1 + Δ`: some correlated pair `(A, B)`, `A ⊆ S`, `B ⊆ Sᶜ`, has
total size at most `1 + Δ`.

**Proof.** A rank of at least two means that some edge `(u, v)` crosses the cut. Take

* `A = {u} ∪ (N(u) ∩ S)`, `B = N(u) ∩ Sᶜ` (so `B ∋ v`), of total size `1 + |N(u)|`;
* the generator `g_u = X_u ∏_{w ∈ N(u)} Z_w = P_A · P_B` with `P_A = X_u ∏_{N(u) ∩ S} Z`,
  `P_B = ∏_{N(u) ∖ S} Z`.

On the graph state, `⟨g_u⟩ = 1` (it stabilises), while `⟨P_A⟩ = ⟨P_B⟩ = 0`: each anticommutes with the
generator `g_v` (for `P_A`: at the site `u` only; for `P_B`: at the site `v` only).

If `ρ_{A ∪ B}` were the Kronecker product `X ⊗ Y`, then the three expectations, written on the entries of
`ρ_{A ∪ B}`, would read

`1 = c_A · c_B`, `0 = c_A · tr Y`, `0 = tr X · c_B`, `tr X · tr Y = 1`,

and `1 = (c_A · tr Y) · (tr X · c_B) = 0`. So the pair is correlated.

The rewriting of a Pauli expectation as a weighted sum of entries of a reduced state is `pauliExpectation_eq_sum_rho`
(the "bridge"); the factorisation under a Kronecker product is `sum_rho_eq_mul_of_eq_kron`; the conclusion is
the generic `corrPair_of_pauliExpectation`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped _root_.Matrix BigOperators

noncomputable section

section Generic

variable {n : ℕ}

/-- The sign `(-1)^{|Z ∩ {x = 1}|}` of a bit string. -/
def zsign (Z : Finset (Fin n)) (x : BitString n) : ℂ :=
  ∏ w ∈ Z, (if x w = true then (-1 : ℂ) else 1)

/-- Flip the coordinates in `F`. -/
def flipOn (F : Finset (Fin n)) (x : BitString n) : BitString n :=
  fun i => if i ∈ F then !(x i) else x i

/-- Flip the coordinates in `F` of an assignment given on a set of sites. -/
def flipOnT (F : Finset (Fin n)) {T : Finset (Fin n)} (p : ↥T → Bool) : ↥T → Bool :=
  fun i => if (i : Fin n) ∈ F then !(p i) else p i

/-- The sign of an assignment given on a set of sites: `-1` for every site of `Z` on which the
assignment reads `true`. -/
def zsignT (Z : Finset (Fin n)) (T : Finset (Fin n)) (p : ↥T → Bool) : ℂ :=
  ∏ w ∈ Z, (if h : w ∈ T then (if p ⟨w, h⟩ = true then (-1 : ℂ) else 1) else 1)

/-- Flipping twice is the identity. -/
lemma flipOn_flipOn (F : Finset (Fin n)) (x : BitString n) : flipOn F (flipOn F x) = x := by
  funext i
  by_cases h : i ∈ F <;> simp [flipOn, h]

/-- The flipping equivalence, for reindexing sums. -/
def flipOnEquiv (F : Finset (Fin n)) : BitString n ≃ BitString n where
  toFun := flipOn F
  invFun := flipOn F
  left_inv := flipOn_flipOn F
  right_inv := flipOn_flipOn F

/-- Flipping coordinates outside `Z` does not change the sign. -/
lemma zsign_flipOn {F Z : Finset (Fin n)} (h : Disjoint F Z) (x : BitString n) :
    zsign Z (flipOn F x) = zsign Z x := by
  unfold zsign flipOn
  exact Finset.prod_congr rfl fun w hw => by
    rw [ite_eq_right (fun hfw => Finset.disjoint_left.mp h hfw hw)]

/-- The sign as a power of `-1`. -/
lemma zsign_eq_pow {Z : Finset (Fin n)} (x : BitString n) :
    zsign Z x = (-1 : ℂ) ^ (Z.filter (fun i => x i = true)).card := by
  classical
  induction Z using Finset.induction with
  | empty => simp [zsign]
  | insert a s ha ih =>
      have hna : a ∉ s.filter (fun i => x i = true) := fun hc => ha (Finset.mem_filter.mp hc).1
      by_cases hxa : x a = true
      · rw [Finset.filter_insert, ite_eq_left hxa, Finset.card_insert_of_notMem hna, pow_succ, ← ih]
        unfold zsign
        rw [Finset.prod_insert ha, ite_eq_left hxa]
        ring
      · rw [Finset.filter_insert, ite_eq_right hxa]
        unfold zsign
        rw [Finset.prod_insert ha, ite_eq_right hxa, one_mul]
        exact ih

/-- The sign of an assignment on `T ⊇ Z` is the sign of every bit string glued from it. -/
lemma zsignT_glue {Z T : Finset (Fin n)} (hZ : Z ⊆ T) (p : ↥T → Bool) (c : ComplAssign T) :
    zsignT Z T p = zsign Z (glueBits T p c) := by
  unfold zsignT zsign
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [dite_eq_left (hZ hw), glueBits_of_mem (hZ hw)]

/-- Summing over the pairs (assignment on `T`, assignment off `T`) is summing over all bit strings. -/
lemma sum_cutSplit (T : Finset (Fin n)) (f : BitString n → ℂ) :
    (∑ p : ↥T → Bool, ∑ c : ComplAssign T, f (glueBits T p c)) = ∑ x : BitString n, f x := by
  classical
  rw [← Fintype.sum_prod_type (fun pc : (↥T → Bool) × ComplAssign T => f (glueBits T pc.1 pc.2)),
    ← Fintype.sum_equiv (cutSplitEquiv T) (fun pc => f (glueBits T pc.1 pc.2)) f (fun _ => rfl)]

/-- **The bridge.** The expectation of a Pauli string in a state is a weighted sum of the entries of the
reduced state on any set of sites that carries the string: the weight of the entry `(p, q)` is the sign
of `p` when `q` is `p` with the `X` part flipped, and zero otherwise. -/
private lemma pauliExpectation_eq_sum_rho (ψ : State n) (F Z : Finset (Fin n)) (hFZ : Disjoint F Z)
    {T : Finset (Fin n)} (hF : F ⊆ T) (hZ : Z ⊆ T) :
    pauliExpectation ψ ⟨F, Z⟩ =
      ∑ p : ↥T → Bool, ∑ q : ↥T → Bool,
        (if q = flipOnT F p then zsignT Z T p else 0) * rho ψ T p q := by
  classical
  have hRHS : (∑ p : ↥T → Bool, ∑ q : ↥T → Bool,
      (if q = flipOnT F p then zsignT Z T p else 0) * rho ψ T p q) =
      ∑ x : BitString n, zsign Z x * (ψ x * star (ψ (flipOn F x))) := by
    have hstep : ∀ p : ↥T → Bool,
        (∑ q : ↥T → Bool, (if q = flipOnT F p then zsignT Z T p else 0) * rho ψ T p q) =
          ∑ c : ComplAssign T,
            zsign Z (glueBits T p c) * (ψ (glueBits T p c) * star (ψ (flipOn F (glueBits T p c)))) := by
      intro p
      rw [Finset.sum_congr rfl (fun q _ => by rw [rho_apply ψ T p q, Finset.mul_sum]), Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single_of_mem (flipOnT F p) (Finset.mem_univ _)
        (fun b _ hb => by rw [ite_eq_right hb, zero_mul]), ite_eq_left rfl]
      have hglue : glueBits T (flipOnT F p) c = flipOn F (glueBits T p c) := by
        funext i
        by_cases hi : i ∈ T
        · unfold flipOnT flipOn
          rw [glueBits_of_mem hi, glueBits_of_mem hi]
        · rw [glueBits_of_not_mem hi, flipOn, glueBits_of_not_mem hi,
            ite_eq_right (fun hiF => hi (hF hiF))]
      rw [hglue, zsignT_glue hZ p c]
    rw [Finset.sum_congr rfl (fun p _ => hstep p),
      sum_cutSplit T (fun x => zsign Z x * (ψ x * star (ψ (flipOn F x))))]
  rw [hRHS, ← Equiv.sum_comp (flipOnEquiv F)
    (fun x => zsign Z x * (ψ x * star (ψ (flipOn F x))))]
  unfold pauliExpectation
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show (flipOnEquiv F) x = flipOn F x from rfl, zsign_flipOn hFZ, flipOn_flipOn, zsign_eq_pow,
    pauliApply_apply,
    show pauliFlip ⟨F, Z⟩ x = flipOn F x from rfl]
  ring

/-- A product of two twofold sums is a fourfold sum of products. -/
lemma sum_four_mul {ι κ : Type*} [Fintype ι] [Fintype κ] (P : ι → ι → ℂ) (Q : κ → κ → ℂ) :
    (∑ a : ι, ∑ a' : ι, P a a') * (∑ b : κ, ∑ b' : κ, Q b b') =
      ∑ a : ι, ∑ b : κ, ∑ a' : ι, ∑ b' : κ, P a a' * Q b b' := by
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_mul_sum _ _ _ _

/-- The entries of a Kronecker product, read on the assignments of `A ∪ B`. -/
lemma rho_eq_mul_of_eq_kron {ψ : State n} {S A B : Finset (Fin n)} (hA : A ⊆ S)
    (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    {X : Matrix (↥A → Bool) (↥A → Bool) ℂ} {Y : Matrix (↥B → Bool) (↥B → Bool) ℂ}
    (hM : rhoUnionSplit ψ S A B hA hB hdisj = kron X Y) (p q : ↥(A ∪ B) → Bool) :
    rho ψ (A ∪ B) p q =
      X (restrictT A B p) (restrictT A B q) * Y (restrictU A B p) (restrictU A B q) := by
  classical
  have hp : combine A B (restrictT A B p) (restrictU A B p) = p := combine_restrict hdisj p
  have hq : combine A B (restrictT A B q) (restrictU A B q) = q := combine_restrict hdisj q
  have h := congrFun (congrFun hM (restrictT A B p, restrictU A B p)) (restrictT A B q, restrictU A B q)
  rw [kron_apply] at h
  have hsub : rhoUnionSplit ψ S A B hA hB hdisj (restrictT A B p, restrictU A B p)
      (restrictT A B q, restrictU A B q) =
      rho ψ (A ∪ B) (combine A B (restrictT A B p) (restrictU A B p))
        (combine A B (restrictT A B q) (restrictU A B q)) := by
    simp only [rhoUnionSplit, Matrix.submatrix_apply, unionRhoRowEquiv_symm_eq_combine]
  rw [hsub, hp, hq] at h
  exact h

/-- Flipping and combining commute. -/
lemma flipOnT_combine (F : Finset (Fin n)) {A B : Finset (Fin n)} (a : ↥A → Bool) (b : ↥B → Bool) :
    flipOnT F (combine A B a b) = combine A B (flipOnT F a) (flipOnT F b) := by
  funext q
  simp only [flipOnT, combine]
  split_ifs <;> simp

/-- Restriction and flipping commute. -/
lemma restrictT_flipOnT (F : Finset (Fin n)) {A B : Finset (Fin n)} (p : ↥(A ∪ B) → Bool) :
    restrictT A B (flipOnT F p) = flipOnT F (restrictT A B p) := rfl

/-- Restriction and flipping commute. -/
lemma restrictU_flipOnT (F : Finset (Fin n)) {A B : Finset (Fin n)} (p : ↥(A ∪ B) → Bool) :
    restrictU A B (flipOnT F p) = flipOnT F (restrictU A B p) := rfl

/-- **Under a Kronecker product the bridge sum factorises** into a sum over the assignments on `A`
and one over the assignments on `B`. -/
lemma sum_rho_eq_mul_of_eq_kron {ψ : State n} {S A B : Finset (Fin n)} (hA : A ⊆ S)
    (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    {X : Matrix (↥A → Bool) (↥A → Bool) ℂ} {Y : Matrix (↥B → Bool) (↥B → Bool) ℂ}
    (hM : rhoUnionSplit ψ S A B hA hB hdisj = kron X Y)
    (F Z : Finset (Fin n)) (hZ : Z ⊆ A ∪ B) :
    (∑ p : ↥(A ∪ B) → Bool, ∑ q : ↥(A ∪ B) → Bool,
        (if q = flipOnT F p then zsignT Z (A ∪ B) p else 0) * rho ψ (A ∪ B) p q) =
      (∑ a : ↥A → Bool, ∑ a' : ↥A → Bool,
          (if a' = flipOnT F a then zsignT (Z ∩ A) A a else 0) * X a a') *
      (∑ b : ↥B → Bool, ∑ b' : ↥B → Bool,
          (if b' = flipOnT F b then zsignT (Z ∩ B) B b else 0) * Y b b') := by
  classical
  -- the weight of one entry, read on the restrictions
  have hterm : ∀ p q : ↥(A ∪ B) → Bool,
      (if q = flipOnT F p then zsignT Z (A ∪ B) p else 0) * rho ψ (A ∪ B) p q =
        ((if restrictT A B q = flipOnT F (restrictT A B p)
            then zsignT (Z ∩ A) A (restrictT A B p) else 0) *
          (if restrictU A B q = flipOnT F (restrictU A B p)
            then zsignT (Z ∩ B) B (restrictU A B p) else 0)) *
        (X (restrictT A B p) (restrictT A B q) * Y (restrictU A B p) (restrictU A B q)) := by
    intro p q
    have hiff : (q = flipOnT F p) ↔
        (restrictT A B q = flipOnT F (restrictT A B p) ∧
          restrictU A B q = flipOnT F (restrictU A B p)) := by
      constructor
      · intro h
        rw [h]
        exact ⟨(restrictT_flipOnT F p).symm, (restrictU_flipOnT F p).symm⟩
      · rintro ⟨h1, h2⟩
        rw [← combine_restrict hdisj q, h1, h2, ← flipOnT_combine, combine_restrict hdisj p]
    have hsign : zsignT Z (A ∪ B) p =
        zsignT (Z ∩ A) A (restrictT A B p) * zsignT (Z ∩ B) B (restrictU A B p) := by
      have hunion : (Z ∩ A) ∪ (Z ∩ B) = Z := by
        ext w
        by_cases hw : w ∈ Z
        · by_cases hwA : w ∈ A
          · simp [hw, hwA]
          · have hwB : w ∈ B := (Finset.mem_union.mp (hZ hw)).resolve_left hwA
            simp [hw, hwA, hwB]
        · simp [hw]
      have hdZ : Disjoint (Z ∩ A) (Z ∩ B) :=
        Finset.disjoint_of_subset_left (Finset.inter_subset_right)
          (Finset.disjoint_of_subset_right (Finset.inter_subset_right) hdisj)
      unfold zsignT
      rw [Finset.prod_congr hunion.symm (fun w _ => rfl), Finset.prod_union hdZ]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl ?_
        intro w hw
        rw [dite_eq_left (Finset.mem_union_left B (Finset.mem_inter.mp hw).2), dite_eq_left (Finset.mem_inter.mp hw).2]
        rfl
      · refine Finset.prod_congr rfl ?_
        intro w hw
        rw [dite_eq_left (Finset.mem_union_right A (Finset.mem_inter.mp hw).2), dite_eq_left (Finset.mem_inter.mp hw).2]
        rfl
    simp only [hsign, hiff]
    by_cases hc1 : restrictT A B q = flipOnT F (restrictT A B p)
    · rw [ite_eq_left hc1]
      by_cases hc2 : restrictU A B q = flipOnT F (restrictU A B p)
      · rw [ite_eq_left hc2, ite_eq_left ⟨hc1, hc2⟩, rho_eq_mul_of_eq_kron hA hB hdisj hM p q]
      · rw [ite_eq_right hc2, ite_eq_right (fun hc => hc2 hc.2)]
        simp only [zero_mul, mul_zero]
    · rw [ite_eq_right hc1, ite_eq_right (fun hc => hc1 hc.1)]
      by_cases hc2 : restrictU A B q = flipOnT F (restrictU A B p) <;> simp [hc2]
  -- reindex over the assignments on `A` and on `B`
  rw [Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => hterm p q)),
    sum_pi_union hdisj (fun a b => ∑ q : ↥(A ∪ B) → Bool,
      (if restrictT A B q = flipOnT F a then zsignT (Z ∩ A) A a else 0) *
      (if restrictU A B q = flipOnT F b then zsignT (Z ∩ B) B b else 0) *
      (X a (restrictT A B q) * Y b (restrictU A B q)))]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    sum_pi_union hdisj (fun a' b' =>
      (if a' = flipOnT F a then zsignT (Z ∩ A) A a else 0) *
      (if b' = flipOnT F b then zsignT (Z ∩ B) B b else 0) * (X a a' * Y b b'))) ?_
  refine Eq.trans ?_ (sum_four_mul (fun a a' => (if a' = flipOnT F a then zsignT (Z ∩ A) A a else 0) * X a a')
    (fun b b' => (if b' = flipOnT F b then zsignT (Z ∩ B) B b else 0) * Y b b')).symm
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => (by ring)

/-- Restricting a combined assignment to its first half gives that half. -/

lemma restrictT_of_combine {A B : Finset (Fin n)} (hdisj : Disjoint A B) (a : ↥A → Bool) (b : ↥B → Bool) :
    restrictT A B (combine A B a b) = a :=
  congrArg Prod.fst (restrict_combine hdisj a b)

/-- Restricting a combined assignment to its second half gives that half. -/
lemma restrictU_of_combine {A B : Finset (Fin n)} (hdisj : Disjoint A B) (a : ↥A → Bool) (b : ↥B → Bool) :
    restrictU A B (combine A B a b) = b :=
  congrArg Prod.snd (restrict_combine hdisj a b)

/-- The traces of the two factors of a Kronecker product multiply to one (normalised state). -/
lemma trace_mul_trace_of_eq_kron {ψ : State n}
    (hnorm : ∑ x : BitString n, Complex.normSq (ψ x) = 1)
    {S A B : Finset (Fin n)} (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    {X : Matrix (↥A → Bool) (↥A → Bool) ℂ} {Y : Matrix (↥B → Bool) (↥B → Bool) ℂ}
    (hM : rhoUnionSplit ψ S A B hA hB hdisj = kron X Y) :
    (∑ a : ↥A → Bool, X a a) * (∑ b : ↥B → Bool, Y b b) = 1 := by
  classical
  have h1 : (∑ a : ↥A → Bool, X a a) * (∑ b : ↥B → Bool, Y b b) =
      ∑ a : ↥A → Bool, ∑ b : ↥B → Bool, X a a * Y b b :=
    Finset.sum_mul_sum _ _ _ _
  have h2 : ∀ a : ↥A → Bool, ∀ b : ↥B → Bool, X a a * Y b b =
      rho ψ (A ∪ B) (combine A B a b) (combine A B a b) := by
    intro a b
    rw [rho_eq_mul_of_eq_kron hA hB hdisj hM, restrictT_of_combine hdisj, restrictU_of_combine hdisj]
  have h3 : (∑ a : ↥A → Bool, ∑ b : ↥B → Bool, rho ψ (A ∪ B) (combine A B a b) (combine A B a b)) =
      ∑ p : ↥(A ∪ B) → Bool, rho ψ (A ∪ B) p p := by
    rw [← sum_pi_union hdisj (fun a b => rho ψ (A ∪ B) (combine A B a b) (combine A B a b))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [combine_restrict hdisj p]
  rw [h1, Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => h2 a b)), h3,
    show (∑ p : ↥(A ∪ B) → Bool, rho ψ (A ∪ B) p p) = (rho ψ (A ∪ B)).trace from rfl,
    trace_rho_eq_one_of_normalized _ hnorm]

/-- **A Pauli string with one `X`, expectation `1`, whose two `Z` halves both have expectation `0`,
makes its two halves a correlated pair.** -/
theorem corrPair_of_pauliExpectation {ψ : State n}
    (hnorm : ∑ x : BitString n, Complex.normSq (ψ x) = 1)
    {S A B : Finset (Fin n)} (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    {u : Fin n} (hu : u ∈ A) {Z₁ Z₂ : Finset (Fin n)} (hZ₁ : Z₁ ⊆ A) (hZ₂ : Z₂ ⊆ B) (huZ₁ : u ∉ Z₁)
    (h1 : pauliExpectation ψ ⟨{u}, Z₁ ∪ Z₂⟩ = 1)
    (h0a : pauliExpectation ψ ⟨{u}, Z₁⟩ = 0) (h0b : pauliExpectation ψ ⟨∅, Z₂⟩ = 0) :
    CorrPair ψ S A B := by
  classical
  refine (corrPair_iff ψ S A B).mpr ⟨hA, hB, hdisj, ?_⟩
  rintro ⟨X, Y, hM⟩
  -- the flip at `u` is invisible on `B`
  have hflipB : ∀ b : ↥B → Bool, flipOnT {u} b = b := by
    intro b
    funext q
    have hq : (q : Fin n) ≠ u := by
      intro h
      exact Finset.disjoint_right.mp hdisj q.2 (by rw [h]; exact hu)
    simp only [flipOnT, Finset.mem_singleton]
    exact ite_eq_right hq
  have hflipA : ∀ a : ↥A → Bool, flipOnT (∅ : Finset (Fin n)) a = a := by
    intro a
    funext q
    simp [flipOnT]
  -- set-theoretic normalisations
  have hZA : (Z₁ ∪ Z₂) ∩ A = Z₁ := by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hZ₁,
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hZ₂ hdisj.symm),
      Finset.union_empty]
  have hZB : (Z₁ ∪ Z₂) ∩ B = Z₂ := by
    rw [Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hZ₁ hdisj),
      Finset.empty_union, Finset.inter_eq_left.mpr hZ₂]
  have hZAB : Z₁ ∩ B = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hZ₁ hdisj)
  have hZBA : Z₂ ∩ A = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hZ₂ hdisj.symm)
  have hsub1 : Z₁ ⊆ A ∪ B := hZ₁.trans (Finset.subset_union_left)
  have hsub2 : Z₂ ⊆ A ∪ B := hZ₂.trans (Finset.subset_union_right)
  have hsubu : {u} ⊆ A ∪ B := Finset.singleton_subset_iff.mpr (Finset.mem_union_left B hu)
  have huZ₂ : u ∉ Z₁ ∪ Z₂ := by
    intro hc
    rcases Finset.mem_union.mp hc with h1' | h2'
    · exact huZ₁ h1'
    · exact Finset.disjoint_left.mp hdisj hu (hZ₂ h2')
  -- the three factorised sums
  have hJ : (1 : ℂ) =
      (∑ a : ↥A → Bool, ∑ a' : ↥A → Bool,
        (if a' = flipOnT {u} a then zsignT Z₁ A a else 0) * X a a') *
      (∑ b : ↥B → Bool, ∑ b' : ↥B → Bool,
        (if b' = b then zsignT Z₂ B b else 0) * Y b b') := by
    rw [← h1, pauliExpectation_eq_sum_rho ψ {u} (Z₁ ∪ Z₂) (Finset.disjoint_singleton_left.mpr huZ₂) hsubu
      (Finset.union_subset hsub1 hsub2), sum_rho_eq_mul_of_eq_kron hA hB hdisj hM {u} (Z₁ ∪ Z₂)
      (Finset.union_subset hsub1 hsub2), hZA, hZB]
    simp only [hflipB]
  have hA' : (0 : ℂ) =
      (∑ a : ↥A → Bool, ∑ a' : ↥A → Bool,
        (if a' = flipOnT {u} a then zsignT Z₁ A a else 0) * X a a') * (∑ b : ↥B → Bool, Y b b) := by
    have h := pauliExpectation_eq_sum_rho ψ {u} Z₁ (Finset.disjoint_singleton_left.mpr huZ₁) hsubu hsub1
    rw [sum_rho_eq_mul_of_eq_kron hA hB hdisj hM {u} Z₁ hsub1, Finset.inter_eq_left.mpr hZ₁, hZAB,
      show pauliExpectation ψ ⟨{u}, Z₁⟩ = 0 from h0a] at h
    simp only [zsignT, Finset.prod_empty, hflipB] at h
    rw [show (∑ b : ↥B → Bool, ∑ b' : ↥B → Bool, (if b' = b then (1 : ℂ) else 0) * Y b b') =
      ∑ b : ↥B → Bool, Y b b from by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)
        (fun b' _ hb => by rw [ite_eq_right hb, zero_mul]), ite_eq_left rfl, one_mul]] at h
    exact h
  have hB' : (0 : ℂ) =
      (∑ a : ↥A → Bool, X a a) *
      (∑ b : ↥B → Bool, ∑ b' : ↥B → Bool,
        (if b' = b then zsignT Z₂ B b else 0) * Y b b') := by
    have h := pauliExpectation_eq_sum_rho ψ ∅ Z₂ (by simp : Disjoint (∅ : Finset (Fin n)) Z₂) (Finset.empty_subset _) hsub2
    rw [sum_rho_eq_mul_of_eq_kron hA hB hdisj hM ∅ Z₂ hsub2, Finset.inter_eq_left.mpr hZ₂, hZBA,
      show pauliExpectation ψ ⟨∅, Z₂⟩ = 0 from h0b] at h
    simp only [zsignT, Finset.prod_empty, hflipA] at h
    rw [show (∑ a : ↥A → Bool, ∑ a' : ↥A → Bool, (if a' = a then (1 : ℂ) else 0) * X a a') =
      ∑ a : ↥A → Bool, X a a from by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
        (fun a' _ ha => by rw [ite_eq_right ha, zero_mul]), ite_eq_left rfl, one_mul]] at h
    exact h
  have hT : (∑ a : ↥A → Bool, X a a) * (∑ b : ↥B → Bool, Y b b) = 1 :=
    trace_mul_trace_of_eq_kron hnorm hA hB hdisj hM
  -- name the four numbers that occur
  obtain ⟨cA, hcA⟩ : ∃ c : ℂ, c = ∑ a : ↥A → Bool, ∑ a' : ↥A → Bool,
      (if a' = flipOnT {u} a then zsignT Z₁ A a else 0) * X a a' := ⟨_, rfl⟩
  obtain ⟨cB, hcB⟩ : ∃ c : ℂ, c = ∑ b : ↥B → Bool, ∑ b' : ↥B → Bool,
      (if b' = b then zsignT Z₂ B b else 0) * Y b b' := ⟨_, rfl⟩
  obtain ⟨tX, htX⟩ : ∃ c : ℂ, c = ∑ a : ↥A → Bool, X a a := ⟨_, rfl⟩
  obtain ⟨tY, htY⟩ : ∃ c : ℂ, c = ∑ b : ↥B → Bool, Y b b := ⟨_, rfl⟩
  rw [← hcA] at hJ hA'
  rw [← hcB] at hJ hB'
  rw [← htX] at hB' hT
  rw [← htY] at hA' hT
  have hcon : (1 : ℂ) = (0 : ℂ) := by
    calc (1 : ℂ) = cA * cB := hJ
      _ = cA * cB * (tX * tY) := by rw [hT, mul_one]
      _ = cA * tY * (tX * cB) := by ring
      _ = (0 : ℂ) := by rw [← hA', ← hB']; ring
  exact one_ne_zero hcon

end Generic

/-! ### Graph states -/

/-- A neighbour of `u` lies in the `Z` set of the generator at `u`. -/
lemma mem_zset_of_adj {n : ℕ} (G : Finset (Fin n × Fin n)) {u v : Fin n} (hG : IsSimpleGraphAt G u)
    (hadj : (u, v) ∈ G ∨ (v, u) ∈ G) : v ∈ (stabilizerPauli G u).zset := by
  rcases hadj with h | h
  · exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨h, Or.inl rfl⟩, farEndpoint_of_left rfl⟩
  · have hvu : (v, u).1 ≠ u := by
      intro hc
      have hvu : v = u := hc
      subst hvu
      exact hG.1 h
    exact Finset.mem_image.mpr
      ⟨(v, u), Finset.mem_filter.mpr ⟨h, Or.inr rfl⟩, farEndpoint_of_right hvu⟩

/-- A site is not its own neighbour. -/
lemma not_mem_zset_self {n : ℕ} (G : Finset (Fin n × Fin n)) {u : Fin n}
    (hG : IsSimpleGraphAt G u) : u ∉ (stabilizerPauli G u).zset := by
  intro h
  obtain ⟨e, he, hfar⟩ := Finset.mem_image.mp h
  have heG := (Finset.mem_filter.mp he).1
  by_cases h1 : e.1 = u
  · have h2 : e.2 = u := by rw [farEndpoint_of_left h1] at hfar; exact hfar
    have hee : e = (u, u) := by
      cases e
      simp_all
    exact hG.1 (hee ▸ heG)
  · have h2 := farEndpoint_of_right h1
    rw [hfar] at h2
    exact absurd h2.symm h1

/-- A string with a single `X` at `u` and `Z`s avoiding `v` anticommutes with the generator at `v`
whenever `u` is a neighbour of `v`. -/
lemma anticommute_singleX_gen {n : ℕ} (G : Finset (Fin n × Fin n)) {u v : Fin n}
    (Z₁ : Finset (Fin n)) (huv : u ∈ (stabilizerPauli G v).zset) (hvZ : v ∉ Z₁) :
    Anticommute ⟨{u}, Z₁⟩ (stabilizerPauli G v) := by
  have h2 : ({v} : Finset (Fin n)) ∩ Z₁ = ∅ := Finset.singleton_inter_of_notMem hvZ
  unfold Anticommute pauliPhase
  rw [Finset.singleton_inter_of_mem huv, stabilizerPauli_xset, h2]
  norm_num

/-- A `Z`-only string containing `v` anticommutes with the generator at `v`. -/
lemma anticommute_zOnly_gen {n : ℕ} (G : Finset (Fin n × Fin n)) {v : Fin n}
    (Z₂ : Finset (Fin n)) (hvZ : v ∈ Z₂) :
    Anticommute ⟨∅, Z₂⟩ (stabilizerPauli G v) := by
  unfold Anticommute pauliPhase
  rw [stabilizerPauli_xset, Finset.empty_inter, Finset.singleton_inter_of_mem hvZ]
  norm_num

/-- **A crossing edge gives a correlated pair of size `1 + |N(u)|`.** -/
theorem corrPair_graphState_of_crossing {n : ℕ} (G : Finset (Fin n × Fin n))
    (hG : ∀ i, IsSimpleGraphAt G i) {S : Finset (Fin n)} {u v : Fin n} (hu : u ∈ S) (hv : v ∉ S)
    (hadj : (u, v) ∈ G ∨ (v, u) ∈ G) :
    CorrPair (graphState G) S ({u} ∪ ((stabilizerPauli G u).zset ∩ S))
      ((stabilizerPauli G u).zset \ S) := by
  classical
  set Z := (stabilizerPauli G u).zset with hZ
  have hvZ : v ∈ Z := mem_zset_of_adj G (hG u) hadj
  have huZ : u ∉ Z := not_mem_zset_self G (hG u)
  refine corrPair_of_pauliExpectation (ψ := graphState G) (normSq_graphState G)
    (u := u) (Z₁ := Z ∩ S) (Z₂ := Z \ S) ?_ ?_ ?_ ?_ ?_ ?_ (fun hc => huZ (Finset.mem_inter.mp hc).1) ?_ ?_ ?_
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hu
    · exact (Finset.mem_inter.mp hw').2
  · intro w hw
    exact mem_complFinset.mpr (Finset.mem_sdiff.mp hw).2
  · rw [Finset.disjoint_left]
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · intro hc
      exact huZ (Finset.mem_sdiff.mp hc).1
    · intro hc
      exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_inter.mp hw').2
  · simp [hu]
  · exact Finset.subset_union_right
  · exact subset_rfl
  · rw [show Z ∩ S ∪ (Z \ S) = Z from by rw [Finset.union_comm, Finset.sdiff_union_inter]]
    exact pauliExpectation_stabilizerGen_graphState G u (hG u)
  · exact pauliExpectation_eq_zero_of_anticommute_stabilizerGen G v (hG v)
      (anticommute_singleX_gen G (Z ∩ S) (mem_zset_of_adj G (hG v) hadj.symm) (fun hc => hv (Finset.mem_inter.mp hc).2))
  · exact pauliExpectation_eq_zero_of_anticommute_stabilizerGen G v (hG v)
      (anticommute_zOnly_gen G (Z \ S) (Finset.mem_sdiff.mpr ⟨hvZ, hv⟩))

/-- **`P9.91` (ii): a cut of rank at least two has a witness of size at most `1 + Δ`.** -/
theorem tx_le_one_add_deg_of_cutRank_ge_two {n : ℕ} (G : Finset (Fin n × Fin n))
    (hG : ∀ i, IsSimpleGraphAt G i) (hE : ∀ i j, (i, j) ∈ G → (j, i) ∉ G)
    (S : Finset (Fin n)) (hrank : 2 ≤ cutRank (graphState G) S) (Δ : ℕ)
    (hΔ : ∀ i, ((stabilizerPauli G i).zset).card ≤ Δ) :
    tx (graphState G) S ≤ ((1 + Δ : ℕ) : WithTop ℕ) := by
  classical
  -- some edge crosses the cut
  have hpos : graphCutRank G S ≠ 0 := by
    intro h
    rw [cutRank_graphState_eq_two_pow_graphCutRank G hE S, h] at hrank
    norm_num at hrank
  have hne : ¬ NoCrossing G S := by
    intro h
    exact hpos ((graphCutRank_eq_zero_iff G S).mpr h)
  unfold NoCrossing at hne
  obtain ⟨e, he⟩ := not_forall.mp hne
  obtain ⟨heG, hne'⟩ := not_imp.mp he
  have key : ∃ u v : Fin n, u ∈ S ∧ v ∉ S ∧ ((u, v) ∈ G ∨ (v, u) ∈ G) := by
    by_cases h1 : e.1 ∈ S
    · by_cases h2 : e.2 ∈ S
      · exact absurd (iff_of_true h1 h2) hne'
      · exact ⟨e.1, e.2, h1, h2, Or.inl heG⟩
    · by_cases h2 : e.2 ∈ S
      · exact ⟨e.2, e.1, h2, h1, Or.inr heG⟩
      · exact absurd (iff_of_false h1 h2) hne'
  obtain ⟨u, v, hu, hv, hadj⟩ := key
  refine le_trans (tx_le_of_corrPair (corrPair_graphState_of_crossing G hG hu hv hadj)) ?_
  have huZ : u ∉ (stabilizerPauli G u).zset := not_mem_zset_self G (hG u)
  have hdisj : Disjoint ({u} : Finset (Fin n)) ((stabilizerPauli G u).zset ∩ S) := by
    rw [Finset.disjoint_left]
    rintro w hw hc
    exact huZ (Finset.mem_inter.mp (Finset.mem_singleton.mp hw ▸ hc)).1
  have hZcard : ((stabilizerPauli G u).zset ∩ S).card +
      ((stabilizerPauli G u).zset \ S).card = ((stabilizerPauli G u).zset).card :=
    Finset.card_inter_add_card_sdiff _ _
  have hcard : ({u} ∪ ((stabilizerPauli G u).zset ∩ S)).card +
      ((stabilizerPauli G u).zset \ S).card = 1 + ((stabilizerPauli G u).zset).card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    omega
  rw [← Nat.cast_add, hcard]
  exact_mod_cast Nat.add_le_add_left (hΔ u) 1

/-- **Square grids: `t_×(S) ≤ 5`** on every cut of rank at least two, since a grid vertex has at most
four neighbours. -/
theorem tx_le_five_of_degree_le_four {n : ℕ} (G : Finset (Fin n × Fin n))
    (hG : ∀ i, IsSimpleGraphAt G i) (hE : ∀ i j, (i, j) ∈ G → (j, i) ∉ G)
    (h4 : ∀ i, ((stabilizerPauli G i).zset).card ≤ 4) (S : Finset (Fin n))
    (hrank : 2 ≤ cutRank (graphState G) S) :
    tx (graphState G) S ≤ (5 : WithTop ℕ) :=
  by simpa using tx_le_one_add_deg_of_cutRank_ge_two G hG hE S hrank 4 h4

/-- **`P9.91`, parts (i) and (ii).** Part (i) is the cut-rank formula of the graph state (`T9.64`);
part (ii) is the bound `t_×(S) ≤ 1 + Δ` on every cut of rank at least two. Part (iii), the explicit
`4 × 4` instance with `t_×(S) ≥ 3`, is not in this file. -/
theorem p9_91_parts_one_two {n : ℕ} (G : Finset (Fin n × Fin n))
    (hG : ∀ i, IsSimpleGraphAt G i) (hE : ∀ i j, (i, j) ∈ G → (j, i) ∉ G)
    (S : Finset (Fin n)) :
    cutRank (graphState G) S = 2 ^ f2Rank G S ∧
      ∀ Δ : ℕ, (∀ i, ((stabilizerPauli G i).zset).card ≤ Δ) →
        2 ≤ cutRank (graphState G) S → tx (graphState G) S ≤ ((1 + Δ : ℕ) : WithTop ℕ) :=
  ⟨cutRank_graphState_eq_two_pow_f2Rank G S hE,
    fun Δ hΔ hrank => tx_le_one_add_deg_of_cutRank_ge_two G hG hE S hrank Δ hΔ⟩
end

end QuantumComplexityTheory.Shallow2DBoundary
