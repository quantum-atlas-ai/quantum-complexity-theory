/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CausalCone
import QuantumComplexityTheory.Shallow2DBoundary.ConstantThresholdPoly
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.88, a `k log n`-bit description verified on the causal cone

Source: `RANK1-VERIFY-P27.md` §2.2–2.3 (proposition P27-3). The witness ("`A`, `B` with
`|A| + |B| ≤ k`, `ρ_{AB}` not a product") has

* a **short description**: the pair is specified by `k` sites out of `n`, i.e. `O(k log n)` bits —
  formalised here as: the number of such pairs is at most `(n+1)^{k+2}` (`k + 2` base-`(n+1)`
  digits);
* a **cone-local verification, no global amplitudes**: `ρ_{AB}` only depends on the backward cone of
  `A ∪ B`, and along each gate layer (a matching) the cone grows by a factor at most `2`, so after
  `d` layers it has at most `2^d |A ∪ B| ≤ 2^d k` sites. For constant depth `2^d` is a constant, so
  the verification reads only `O(k)` sites of the final state — no global amplitudes.

**What is formalised.** The cone growth `|coneFrom S ls| ≤ 2^{ls.length} |S|` for matching layers
(new lemmas on top of `CausalCone.lean`), the consequence that the cone is a strict subset of the
register when `2^{ls.length} |S| < N` (no global amplitudes), and the description counting bound
`candidateCount n k ≤ (n+1)^{k+2}` (reusing `P9.92`).

**Not formalised.** The reduction "ρ_{AB} is determined by the restricted final state on the cone"
is `BackwardConeIndependence.lean` (separate item); the `corr` test itself is not implemented.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ShortDescription

open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.ConstantThresholdPoly
open scoped BigOperators

/-- The site picked from an edge touching `S` (inside `S` when possible). -/
noncomputable def pick {N : ℕ} (S : Finset (Fin N)) (e : Fin N × Fin N) : Fin N :=
  if e.1 ∈ S then e.1 else e.2

/-- **A matching layer grows the cone by at most a factor of two.** If every site lies in at most
one edge of `E`, then `neighborsOf E S` has at most `2 |S|` sites. -/
theorem card_neighborsOf_le_matching {N : ℕ} (E : Finset (Fin N × Fin N)) (S : Finset (Fin N))
    (hE : ∀ s : Fin N, (E.filter (fun e => e.1 = s ∨ e.2 = s)).card ≤ 1) :
    (neighborsOf E S).card ≤ 2 * S.card := by
  -- two edges of `E` containing a common site are equal (matching hypothesis)
  have hmatch : ∀ s : Fin N, ∀ e ∈ E, ∀ e' ∈ E,
      (e.1 = s ∨ e.2 = s) → (e'.1 = s ∨ e'.2 = s) → e = e' := by
    intro s e he e' he' h1 h2
    by_contra hne
    have hsub : ({e, e'} : Finset (Fin N × Fin N)) ⊆
        E.filter (fun x => x.1 = s ∨ x.2 = s) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_filter.mpr ⟨he, h1⟩
      · rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_filter.mpr ⟨he', h2⟩
    have hc : 2 ≤ (E.filter (fun x => x.1 = s ∨ x.2 = s)).card := by
      have hp : ({e, e'} : Finset (Fin N × Fin N)).card = 2 := Finset.card_pair hne
      calc 2 = ({e, e'} : Finset (Fin N × Fin N)).card := hp.symm
        _ ≤ _ := Finset.card_le_card hsub
    have := hE s
    omega
  -- the touching edges inject into `S`
  set T := E.filter (fun e => e.1 ∈ S ∨ e.2 ∈ S) with hT
  have hpick_mem : ∀ e ∈ T, pick S e ∈ S := by
    intro e he
    have h := (Finset.mem_filter.mp he).2
    unfold pick
    by_cases h1 : e.1 ∈ S
    · simp [h1]
    · simp [h1]; exact h.resolve_left h1
  have hpick_coord : ∀ e ∈ T, e.1 = pick S e ∨ e.2 = pick S e := by
    intro e _
    unfold pick
    by_cases h1 : e.1 ∈ S
    · left; simp [h1]
    · right; simp [h1]
  have hinj : Set.InjOn (pick S) (↑T : Set (Fin N × Fin N)) := by
    intro e he e' he' hval
    have heE := (Finset.mem_filter.mp he).1
    have he'E := (Finset.mem_filter.mp he').1
    have h1 := hpick_coord e he
    have h2 := hpick_coord e' he'
    rw [← hval] at h2
    exact hmatch (pick S e) e heE e' he'E h1 h2
  have hTcard : T.card ≤ S.card := by
    have := Finset.card_le_card_of_injOn (f := pick S) (t := S) ?_ hinj
    · simpa using this
    · intro e he
      exact hpick_mem e he
  -- the new cells are the partners of the touching edges
  have hnew : (neighborsOf E S).card ≤ S.card + T.card := by
    unfold neighborsOf
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact Finset.card_image_le.trans (le_of_eq (by rw [hT]))
  omega

/-- **The cone grows at most like `2^{depth}`**: along matching layers, the backward cone of `S` has
at most `2^{ls.length} |S|` sites. -/
theorem card_coneFrom_le_pow {N : ℕ} (ls : List (Finset (Fin N × Fin N)))
    (hm : ∀ E ∈ ls, ∀ s : Fin N, (E.filter (fun e => e.1 = s ∨ e.2 = s)).card ≤ 1)
    (S : Finset (Fin N)) :
    (coneFrom S ls).card ≤ 2 ^ ls.length * S.card := by
  induction ls generalizing S with
  | nil => simp [coneFrom]
  | cons E rest ih =>
      have hlayer := card_neighborsOf_le_matching E S (hm E List.mem_cons_self)
      have hrest := ih (fun E' hE' => hm E' (List.mem_cons_of_mem E hE')) (neighborsOf E S)
      simp only [coneFrom, List.length_cons]
      calc (coneFrom (neighborsOf E S) rest).card
          ≤ 2 ^ rest.length * (neighborsOf E S).card := hrest
        _ ≤ 2 ^ rest.length * (2 * S.card) := Nat.mul_le_mul_left _ hlayer
        _ = 2 ^ (rest.length + 1) * S.card := by ring

/-- **No global amplitudes**: if the cone bound is smaller than the register, the verification only
touches a strict subset of the sites. -/
theorem cone_not_all {N : ℕ} (ls : List (Finset (Fin N × Fin N)))
    (hm : ∀ E ∈ ls, ∀ s : Fin N, (E.filter (fun e => e.1 = s ∨ e.2 = s)).card ≤ 1)
    (S : Finset (Fin N)) (hsmall : 2 ^ ls.length * S.card < N) :
    (coneFrom S ls).card < N :=
  lt_of_le_of_lt (card_coneFrom_le_pow ls hm S) hsmall

/-- **The witness description is `(k+2)` base-`(n+1)` digits**: the number of candidate pairs
(`A`, `B` with `|A| + |B| ≤ k`) is at most `(n+1)^{k+2}`, i.e. `O(k log n)` bits. -/
theorem candidateCount_le_digits (n k : ℕ) (hk : k ≤ n) :
    candidateCount n k ≤ (n + 1) ^ (k + 2) := by
  have h := candidateCount_le n k
  have hsq : (k + 1) * (k + 1) ≤ (n + 1) * (n + 1) := by
    have h1 : k + 1 ≤ n + 1 := by omega
    exact Nat.mul_le_mul h1 h1
  have hpow : (n + 1) ^ k * (n + 1) * (n + 1) = (n + 1) ^ (k + 2) := by
    rw [show (n + 1) ^ k * (n + 1) * (n + 1) = (n + 1) ^ k * (n + 1) ^ 2 by ring]
    rw [← Nat.pow_add]
  calc candidateCount n k ≤ (k + 1) * (k + 1) * (n + 1) ^ k := h
    _ ≤ ((n + 1) * (n + 1)) * (n + 1) ^ k := Nat.mul_le_mul_right _ hsq
    _ = (n + 1) ^ (k + 2) := by
        rw [← hpow]
        ring

end QuantumComplexityTheory.Shallow2DBoundary.ShortDescription
