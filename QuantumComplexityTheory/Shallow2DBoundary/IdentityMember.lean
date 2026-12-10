import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.CutRankCounterexample
import QuantumComplexityTheory.Shallow2DBoundary.EvenBond
import QuantumComplexityTheory.Shallow2DBoundary.MPSBridge
import QuantumComplexityTheory.Shallow2DBoundary.QCircuitBond
import QuantumComplexityTheory.Shallow2DBoundary.BondByCrossing

/-!

# shallow-2d formalization: the identity member has bond one (source P26-2.1 / `P9.80`)

Proposition P9.80 of the research draft
(§9.32.2, source document P26-2.1) is the negative half of the class-level bond
statement: the literal "every member, every order" lower bound (Q1) is **false**.
The witness is the member of `V_alt` with **all one-qubit gates equal to the
identity**, i.e. equation (9.49) with `u_{k,q} = I` for all `k, q`. Such a member
is the all-zero state `|0…0⟩`; every cut matrix of `|0…0⟩` has a single nonzero
entry, so its rank is one at **every** cut, not merely at the cuts of one order.

Modeling choices:

* `allZeroState n` and `cutRank` are the ones of `StripFactor.lean` /
  `Basic.lean`; the cut rank is the Schmidt rank, and this file's `bondAt` is the
  `bondAt ψ S = cutRank ψ S` vocabulary of `BondByCrossing.lean`;
* the class `V_alt` itself is not defined in this repository; a **member** is
  represented by the explicit circuit syntax `QStep`/`QCircuit` of
  `QCircuitBond.lean`. `IdentityMember n ψ` says that `ψ` is obtained from
  `allZeroState n` by a circuit all of whose one-qubit gates are `1` and whose
  two-qubit gates are arbitrary `CZ`s. `altIdentityCircuit` is the concrete
  depth-3 shape (9.49) `U₃ CZ U₂ CZ U₁ CZ U₀` with `U_k = I`.

Main results:

* `cutRank_allZero_eq_one_of_nonempty` and `isRankOneCut_allZero_of_nonempty`:
  the nonempty/proper cut forms of `cutRank_allZero_eq_one` from `EvenBond.lean`;
* `hasBond_allZeroState_one` : `HasBond (allZeroState n) 1`, the explicit
  bond-one MPS of `MPSBridge.lean` at `χ = 1`;
* `apply1q_one`, `applyCZ_allZeroState` : the identity one-qubit gate and any
  `CZ` gate fix the all-zero state, hence
  `applyQCircuit_allZeroState_of_trivial` : the identity member's circuit output
  is `allZeroState n` (in particular it does not depend on the `CZ` layers);
* `bondAt_identityMember`, `bondAlong_identityMember_le_one` : **every cut of the
  identity member has bond one**, and so does the maximum over the prefix cuts of
  any site order;
* `not_forall_bond_ge`, `not_forall_bond_ge_nontrivial`, `not_forall_bondAlong_ge` :
  no constant `c ≥ 2` lower-bounds the bond of all members at all cuts, at all
  nonempty proper cuts, or along all orders (`P9.80`; the positive form is
  `exists_identityMember_bond_one`).

What is *not* claimed: the class `V_alt` as a set of parametrised states, the
reverse direction `bond one ⇒ identity member`, the upper-bound halves of the
class-level statement (P9.83/P9.84), the measure-zero statement P9.81, and any
statement about members whose one-qubit gates are not the identity. See the
README (`phase-2y` and its 未证清单) for the full boundary.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped Matrix

/-! ### The all-zero state across an arbitrary cut -/

/-- **The all-zero state is a rank-one cut at every nonempty proper cut.** This is
`cutRank_allZero_eq_one` with the nonemptiness hypotheses of the source statement
spelled out; the equality itself holds for the two trivial cuts as well. -/
theorem isRankOneCut_allZero_of_nonempty {n : ℕ} (S : Finset (Fin n))
    (_hS : S.Nonempty) (_hS' : Sᶜ.Nonempty) : IsRankOneCut (allZeroState n) S :=
  cutRank_allZero_eq_one S

/-- The same statement in `cutRank` form. -/
theorem cutRank_allZero_eq_one_of_nonempty {n : ℕ} (S : Finset (Fin n))
    (_hS : S.Nonempty) (_hS' : Sᶜ.Nonempty) : cutRank (allZeroState n) S = 1 :=
  cutRank_allZero_eq_one S

/-! ### Bond one: an explicit matrix product state -/

/-- The local factors of the all-zero state: `1` at `false`, `0` at `true`. -/
def allZeroFactor1q {n : ℕ} : Fin n → Bool → ℂ := fun _ b => if b then 0 else 1

/-- **The all-zero state is a product state**, so it is `productVec` of its local
factors. -/
lemma productVec_allZeroFactor1q {n : ℕ} :
    productVec (allZeroFactor1q (n := n)) = allZeroState n := by
  funext x
  rw [productVec, allZeroState]
  by_cases hx : ∀ q : Fin n, x q = false
  · rw [ite_eq_left hx]
    exact Finset.prod_eq_one (fun i _ => by rw [hx i]; simp [allZeroFactor1q])
  · rw [ite_eq_right hx]
    obtain ⟨i, hi⟩ := not_forall.mp hx
    have hi' : x i = true := by cases h : x i <;> simp_all
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi']; simp [allZeroFactor1q])

/-- **`HasBond (allZeroState n) 1`**: the all-zero state is a matrix product state
of bond dimension one, witnessed by the `χ = 1` product-state MPS of
`MPSBridge.lean`. -/
theorem hasBond_allZeroState_one (n : ℕ) : HasBond (allZeroState n) 1 := by
  have h := hasBond_productVec (n := n) (allZeroFactor1q (n := n))
  rwa [productVec_allZeroFactor1q] at h

/-! ### Identity gates and `CZ` on the all-zero state -/

/-- **The identity one-qubit gate fixes every state.** -/
theorem apply1q_one {n : ℕ} (i : Fin n) (ψ : State n) :
    apply1q (1 : Matrix2) i ψ = ψ := by
  funext x
  unfold apply1q
  rw [Fintype.sum_bool]
  cases hx : x i
  · have hupd : Function.update x i false = x := Function.update_eq_self_iff.mpr hx.symm
    simp [bitIdx, hupd]
  · have hupd : Function.update x i true = x := Function.update_eq_self_iff.mpr hx.symm
    simp [bitIdx, hupd]

/-- **Any `CZ` gate fixes the all-zero state**: the controlled phase only fires on
the `|11⟩` component. -/
@[simp] theorem applyCZ_allZeroState {n : ℕ} (i j : Fin n) :
    applyCZ i j (allZeroState n) = allZeroState n := by
  funext x
  unfold applyCZ allZeroState
  by_cases hx : ∀ q : Fin n, x q = false
  · have hi : x i = false := hx i
    have hnot : ¬ (x i = true ∧ x j = true) := by
      intro h; rw [hi] at h; exact Bool.false_ne_true h.1
    rw [ite_eq_left hx, ite_eq_right hnot]
  · rw [ite_eq_right hx]
    by_cases h : x i = true ∧ x j = true <;> simp [h]

/-! ### The identity member of the class -/

/-- A one-qubit layer all of whose gates are the identity matrix. -/
def IsIdentityLayer {n : ℕ} (L : List (Fin n × Matrix2)) : Prop := ∀ p ∈ L, p.2 = 1

/-- A step is **trivial** if every one-qubit gate of its layer is the identity;
`CZ` steps are always trivial in this sense. -/
def IsTrivialStep {n : ℕ} : QStep n → Prop
  | QStep.oneq L => IsIdentityLayer L
  | QStep.cz _ _ => True

/-- A one-qubit layer of identities fixes every state. -/
theorem applyOneqLayer_eq_self_of_forall {n : ℕ} :
    ∀ (L : List (Fin n × Matrix2)), IsIdentityLayer L → ∀ ψ : State n,
      applyOneqLayer L ψ = ψ
  | [], _, _ => rfl
  | p :: t, hL, ψ => by
      have hp : p.2 = 1 := hL p (by simp)
      have ht : IsIdentityLayer t := fun q hq => hL q (List.mem_cons_of_mem p hq)
      show apply1q p.2 p.1 (applyOneqLayer t ψ) = ψ
      rw [applyOneqLayer_eq_self_of_forall t ht ψ, hp, apply1q_one]

/-- A trivial step fixes the all-zero state. -/
theorem applyQStep_allZeroState_of_trivial {n : ℕ} (s : QStep n) (h : IsTrivialStep s) :
    applyQStep s (allZeroState n) = allZeroState n := by
  cases s with
  | oneq L => exact applyOneqLayer_eq_self_of_forall L h (allZeroState n)
  | cz i j => exact applyCZ_allZeroState i j

/-- **A circuit of identity one-qubit layers and arbitrary `CZ` gates fixes the
all-zero state.** In particular the output does not depend on the `CZ` layers. -/
theorem applyQCircuit_allZeroState_of_trivial {n : ℕ} (C : QCircuit n)
    (hC : ∀ s ∈ C, IsTrivialStep s) :
    applyQCircuit C (allZeroState n) = allZeroState n := by
  induction C with
  | nil => rfl
  | cons s rest ih =>
      rw [applyQCircuit_cons,
        applyQStep_allZeroState_of_trivial s (hC s (by simp))]
      exact ih (fun t ht => hC t (List.mem_cons_of_mem s ht))

/-- **A member of the class with all one-qubit gates equal to the identity**: the
output of a circuit whose one-qubit layers are all-identity layers and whose
two-qubit steps are arbitrary `CZ` gates, applied to `|0…0⟩`. -/
def IdentityMember (n : ℕ) (ψ : State n) : Prop :=
  ∃ C : QCircuit n, (∀ s ∈ C, IsTrivialStep s) ∧ ψ = applyQCircuit C (allZeroState n)

/-- The all-zero state itself is the identity member of the empty circuit. -/
theorem identityMember_allZeroState (n : ℕ) : IdentityMember n (allZeroState n) :=
  ⟨[], by simp, rfl⟩

/-- **Every cut of the identity member has bond one.** -/
theorem bondAt_identityMember {n : ℕ} {ψ : State n} (h : IdentityMember n ψ)
    (S : Finset (Fin n)) : bondAt ψ S = 1 := by
  obtain ⟨C, hC, rfl⟩ := h
  rw [bondAt, applyQCircuit_allZeroState_of_trivial C hC, cutRank_allZero_eq_one]

/-- **The identity member is a bond-one MPS** (`HasBond ψ 1`). -/
theorem hasBond_identityMember {n : ℕ} {ψ : State n} (h : IdentityMember n ψ) :
    HasBond ψ 1 := by
  obtain ⟨C, hC, rfl⟩ := h
  rw [applyQCircuit_allZeroState_of_trivial C hC]
  exact hasBond_allZeroState_one n

/-- The bond of a state along a site order, read as the maximum of `bondAt` over
the prefix cuts `S₁, …, S_{n-1}` of that order (an empty list gives `0`). -/
def bondAlong {n : ℕ} (ψ : State n) : List (Finset (Fin n)) → ℕ
  | [] => 0
  | S :: rest => max (bondAt ψ S) (bondAlong ψ rest)

/-- **The bond along any order of the identity member is at most one.** Since
every cut has bond exactly one, the maximum over any nonempty list of prefix cuts
is one; the bound `≤ 1` holds uniformly and refutes every lower bound `c ≥ 2`. -/
theorem bondAlong_identityMember_le_one {n : ℕ} {ψ : State n} (h : IdentityMember n ψ)
    (cuts : List (Finset (Fin n))) : bondAlong ψ cuts ≤ 1 := by
  induction cuts with
  | nil => simp [bondAlong]
  | cons S rest ih =>
      rw [bondAlong, bondAt_identityMember h S]
      omega

/-- **The identity member of the depth-3 `V_alt` shape** (equation (9.49)): the
one-qubit layer `idLayer n` on every qubit around the three `CZ` layers `e₀`,
`e₁`, `e₂`, i.e. `U₃ CZ U₂ CZ U₁ CZ U₀` with `U_k = I`. -/
def idLayer (n : ℕ) : List (Fin n × Matrix2) := (List.finRange n).map (fun i => (i, 1))

lemma isIdentityLayer_idLayer (n : ℕ) : IsIdentityLayer (idLayer n) := by
  intro p hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
  rfl

/-- A step of a pure-`CZ` circuit is trivial. -/
lemma isTrivialStep_of_mem_czOnlyCircuit {n : ℕ} {edges : List (Fin n × Fin n)}
    {s : QStep n} (hs : s ∈ czOnlyCircuit edges) : IsTrivialStep s := by
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hs
  exact trivial

/-- **The depth-3 identity member of `V_alt`** in the circuit syntax of
`QCircuitBond.lean`. -/
def altIdentityCircuit {n : ℕ} (e₀ e₁ e₂ : List (Fin n × Fin n)) : QCircuit n :=
  QStep.oneq (idLayer n) ::
    czOnlyCircuit e₀ ++
      (QStep.oneq (idLayer n) ::
        czOnlyCircuit e₁ ++
          (QStep.oneq (idLayer n) ::
            czOnlyCircuit e₂ ++ [QStep.oneq (idLayer n)]))

/-- A one-qubit identity layer followed by a pure-`CZ` section and an arbitrary
trivial rest keeps every step trivial. -/
lemma isTrivial_identity_cons {n : ℕ} (L : List (Fin n × Matrix2))
    (e : List (Fin n × Fin n)) (rest : QCircuit n) (hL : IsIdentityLayer L)
    (hRest : ∀ s ∈ rest, IsTrivialStep s) :
    ∀ s ∈ QStep.oneq L :: (czOnlyCircuit e ++ rest), IsTrivialStep s := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact hL
  · rcases List.mem_append.mp hs with h | h
    · exact isTrivialStep_of_mem_czOnlyCircuit h
    · exact hRest s h

lemma isTrivial_altIdentityCircuit {n : ℕ} (e₀ e₁ e₂ : List (Fin n × Fin n)) :
    ∀ s ∈ altIdentityCircuit e₀ e₁ e₂, IsTrivialStep s := by
  refine isTrivial_identity_cons _ _ _ (isIdentityLayer_idLayer n) ?_
  refine isTrivial_identity_cons _ _ _ (isIdentityLayer_idLayer n) ?_
  refine isTrivial_identity_cons _ _ _ (isIdentityLayer_idLayer n) ?_
  intro s hs
  rw [List.mem_singleton] at hs
  subst hs
  exact isIdentityLayer_idLayer n

/-- **The depth-3 identity member is an `IdentityMember`.** -/
theorem identityMember_altIdentityCircuit {n : ℕ} (e₀ e₁ e₂ : List (Fin n × Fin n)) :
    IdentityMember n (applyQCircuit (altIdentityCircuit e₀ e₁ e₂) (allZeroState n)) :=
  ⟨altIdentityCircuit e₀ e₁ e₂, isTrivial_altIdentityCircuit e₀ e₁ e₂, rfl⟩

/-- **The depth-3 identity member of `V_alt` has bond one at every cut**, whatever
the three `CZ` layers are. -/
theorem bondAt_altIdentityCircuit {n : ℕ} (e₀ e₁ e₂ : List (Fin n × Fin n))
    (S : Finset (Fin n)) :
    bondAt (applyQCircuit (altIdentityCircuit e₀ e₁ e₂) (allZeroState n)) S = 1 :=
  bondAt_identityMember (identityMember_altIdentityCircuit e₀ e₁ e₂) S

/-! ### The "all members" lower bound is false (`P9.80`) -/

/-- **`P9.80`, per-cut form.** No constant `c ≥ 2` is a lower bound for the bond of
every member at every cut: the identity member already has bond one at every cut. -/
theorem not_forall_bond_ge (c : ℕ) (hc : 2 ≤ c) :
    ¬ ∀ (n : ℕ) (ψ : State n), IdentityMember n ψ →
      ∀ S : Finset (Fin n), c ≤ bondAt ψ S := by
  intro h
  have h1 : c ≤ bondAt (allZeroState 1) ∅ :=
    h 1 (allZeroState 1) (identityMember_allZeroState 1) ∅
  have h2 : bondAt (allZeroState 1) ∅ = 1 := cutRank_allZero_eq_one ∅
  omega

/-- **`P9.80`, nonempty proper cuts.** The same refutation with the nonemptiness
hypotheses of the source statement: on two qubits the cut `{0}` has bond one. -/
theorem not_forall_bond_ge_nontrivial (c : ℕ) (hc : 2 ≤ c) :
    ¬ ∀ (n : ℕ) (ψ : State n), IdentityMember n ψ →
      ∀ S : Finset (Fin n), S.Nonempty → Sᶜ.Nonempty → c ≤ bondAt ψ S := by
  intro h
  have h1 : c ≤ bondAt (allZeroState 2) ({0} : Finset (Fin 2)) :=
    h 2 (allZeroState 2) (identityMember_allZeroState 2) {0}
      ⟨0, by simp⟩ ⟨1, by simp⟩
  have h2 : bondAt (allZeroState 2) ({0} : Finset (Fin 2)) = 1 :=
    cutRank_allZero_eq_one {0}
  omega

/-- **`P9.80`, order form.** No constant `c ≥ 2` lower-bounds the bond along every
order: the identity member has bond at most one along every list of prefix cuts. -/
theorem not_forall_bondAlong_ge (c : ℕ) (hc : 2 ≤ c) :
    ¬ ∀ (n : ℕ) (ψ : State n), IdentityMember n ψ →
      ∀ cuts : List (Finset (Fin n)), c ≤ bondAlong ψ cuts := by
  intro h
  have h1 : c ≤ bondAlong (allZeroState 1) [∅] :=
    h 1 (allZeroState 1) (identityMember_allZeroState 1) [∅]
  have h2 : bondAlong (allZeroState 1) [∅] ≤ 1 :=
    bondAlong_identityMember_le_one (identityMember_allZeroState 1) [∅]
  omega

/-- **`P9.80`, positive form.** There is a member of the class all of whose cuts
have bond exactly one, so that the "all members" lower bound fails. -/
theorem exists_identityMember_bond_one (n : ℕ) :
    ∃ ψ : State n, IdentityMember n ψ ∧ ∀ S : Finset (Fin n), bondAt ψ S = 1 :=
  ⟨allZeroState n, identityMember_allZeroState n, fun S => cutRank_allZero_eq_one S⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
