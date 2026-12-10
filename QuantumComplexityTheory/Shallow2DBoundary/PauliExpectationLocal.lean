import QuantumComplexityTheory.Shallow2DBoundary.GraphPauli
import QuantumComplexityTheory.Shallow2DBoundary.PauliSupport
import QuantumComplexityTheory.Shallow2DBoundary.ProductStateExpectation
import QuantumComplexityTheory.Shallow2DBoundary.Density

/-!

# shallow-2d formalization: the Pauli expectation depends only on `rho` on the support

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It records the locality statement that the machinery
of the shallow-2d line uses when it wants to evaluate a Pauli string `P` without
touching the complement of its support:

* §1 the explicit computational-basis expansion
  `pauliExpectation_eq_sum_flip`:
  `⟨ψ|P|ψ⟩ = ∑ x, conj (ψ x) * (-1)^{|P.zset ∩ {x = 1}|} * ψ (pauliFlip P x)`,
  where `pauliSignAt P x = (-1)^{|P.zset ∩ {x = 1}|}` is the `Z` sign of `P` at `x`;
* §2 two bookkeeping lemmas that read the sign and the flip of a glued bit string
  `glueBits S a c` on the assignment `a` on `S` alone, for `S` containing the
  corresponding part of `P` (`pauliSignAt_glueBits`, `pauliFlip_glueBits`);
* §3 the **reduced-density-matrix form**
  `pauliExpectation_eq_sum_rho`:
  `⟨ψ|P|ψ⟩ = ∑ a, signLeft (pauliSupport P) P a *
     rho ψ (pauliSupport P) (flipLeft (pauliSupport P) P a) a`,
  obtained by reindexing the expansion along `cutSplitEquiv (pauliSupport P)` and
  recognising the inner sum over the complement as a matrix element of `rho`;
* §4 the **locality theorem** `pauliExpectation_eq_of_rho_eq_on_support`: if the
  reduced density matrices of `ψ` and `φ` on `pauliSupport P` agree, then the two
  Pauli expectations agree.

The sign and one-sided flip are the ones already introduced in
`ProductStateExpectation.lean` (`signLeft`, `flipLeft`); nothing here redefines them.
The new definition is only `pauliSignAt`, the `Z` sign of a Pauli string at a bit
string; it is the `(-1)^{…}` factor appearing in `pauliApply`.

**Boundary.**  This is a **pure-state locality** statement only.  It only says that
`⟨ψ|P|ψ⟩` is a function of `rho ψ (pauliSupport P)`; it does **not** define a mixed
state, a channel, or an expectation `tr (rho * P)` for an arbitrary density matrix.
It does **not** define or estimate `t_×`, the minimum weight of a stabilizer element,
the subgroup `𝔄` / `𝔅`, or any threshold equality; it does **not** claim any of
`P9.116`, `P9.117`, `P9.118`, `P9.141`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped BigOperators

variable {n : ℕ}

/-! ## 1. The explicit expansion of the Pauli expectation -/

/-- **The `Z` sign of a Pauli string at a bit string**:
`(-1)` raised to the number of `Z` positions on which `x` is `true`.  This is exactly
the scalar factor multiplying the flipped amplitude in `pauliApply`. -/
def pauliSignAt (P : PauliString n) (x : BitString n) : ℂ :=
  (-1 : ℂ) ^ (P.zset.filter (fun i => x i = true)).card

/-- **The Pauli expectation as a single sum over the basis.**  Unfolding
`pauliExpectation` and `pauliApply`, the expectation is
`∑ x, conj (ψ x) * pauliSignAt P x * ψ (pauliFlip P x)`; the only work is the
reassociation of the three factors. -/
theorem pauliExpectation_eq_sum_flip (ψ : State n) (P : PauliString n) :
    pauliExpectation ψ P =
      ∑ x : BitString n, star (ψ x) * pauliSignAt P x * ψ (pauliFlip P x) := by
  unfold pauliExpectation
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [pauliApply_apply]
  unfold pauliSignAt
  ring

/-! ## 2. Reading the sign and the flip on the support of `P` -/

/-- **The sign of a glued bit string is the sign of its assignment on `S`.**  When the
`Z` part of `P` lies in `S`, the `Z` sign computed at `glueBits S a c` depends only on
the assignment `a`; in the `ProductStateExpectation.lean` vocabulary it is
`signLeft S P a` (which extends `a` by zeros outside `S` before reading the `Z` part,
so the values outside `S` are immaterial once `P.zset ⊆ S`). -/
lemma pauliSignAt_glueBits {S : Finset (Fin n)} {P : PauliString n} (hz : P.zset ⊆ S)
    (a : ↥S → Bool) (c : ComplAssign S) :
    pauliSignAt P (glueBits S a c) = signLeft S P a := by
  unfold pauliSignAt signLeft
  have hfilter : P.zset.filter (fun i => glueBits S a c i = true)
      = P.zset.filter (fun i => extendLeft S a i = true) := by
    apply Finset.filter_congr
    intro i hi
    have hiS : i ∈ S := hz hi
    have h1 : glueBits S a c i = a ⟨i, hiS⟩ := by simp [glueBits, hiS]
    have h2 : extendLeft S a i = a ⟨i, hiS⟩ := by simp [extendLeft, glueBits, hiS]
    rw [h1, h2]
  rw [hfilter]

/-- **The flip of a glued bit string stays glued to the flipped assignment.**  When the
`X` part of `P` lies in `S`, flipping `glueBits S a c` gives
`glueBits S (flipLeft S P a) c`: the `X` part never touches the complement, and on `S`
it is exactly the one-sided flip `flipLeft`. -/
lemma pauliFlip_glueBits {S : Finset (Fin n)} {P : PauliString n} (hx : P.xset ⊆ S)
    (a : ↥S → Bool) (c : ComplAssign S) :
    pauliFlip P (glueBits S a c) = glueBits S (flipLeft S P a) c := by
  funext q
  by_cases hq : (q : Fin n) ∈ S
  · have hglue : glueBits S a c q = a ⟨q, hq⟩ := by simp [glueBits, hq]
    have hglue' : glueBits S (flipLeft S P a) c q = flipLeft S P a ⟨q, hq⟩ := by
      simp [glueBits, hq]
    rw [pauliFlip, hglue, hglue']
    unfold flipLeft
    by_cases hxq : (q : Fin n) ∈ P.xset <;> simp [hxq]
  · have hxq : (q : Fin n) ∉ P.xset := fun h => hq (hx h)
    simp only [pauliFlip, hxq, ite_false]
    simp [glueBits, hq]

/-! ## 3. The expectation as a function of `rho` on the support -/

/-- **The Pauli expectation read through `rho` on the support of `P`.**  Reindexing the
sum of `pauliExpectation_eq_sum_flip` along
`cutSplitEquiv (pauliSupport P) : BitString n ≃ (↥(pauliSupport P) → Bool) × ComplAssign …`
splits the sum into an assignment `a` on the support and an assignment `c` on the
complement.  By §2 the sign and the flipped amplitude depend only on `a` (and on `c`
through the flipped string), and the inner sum over `c` is exactly the `rho` entry
`rho ψ (pauliSupport P) (flipLeft (pauliSupport P) P a) a`. -/
theorem pauliExpectation_eq_sum_rho (ψ : State n) (P : PauliString n) :
    pauliExpectation ψ P =
      ∑ a : ↥(pauliSupport P) → Bool,
        signLeft (pauliSupport P) P a *
          rho ψ (pauliSupport P) (flipLeft (pauliSupport P) P a) a := by
  rw [pauliExpectation_eq_sum_flip]
  rw [← Equiv.sum_comp (cutSplitEquiv (pauliSupport P))
    (fun x : BitString n => star (ψ x) * pauliSignAt P x * ψ (pauliFlip P x))]
  rw [Fintype.sum_prod_type]
  change ∑ a : ↥(pauliSupport P) → Bool, ∑ c : ComplAssign (pauliSupport P),
      star (ψ (glueBits (pauliSupport P) a c))
          * pauliSignAt P (glueBits (pauliSupport P) a c)
          * ψ (pauliFlip P (glueBits (pauliSupport P) a c))
      = ∑ a : ↥(pauliSupport P) → Bool,
        signLeft (pauliSupport P) P a *
          rho ψ (pauliSupport P) (flipLeft (pauliSupport P) P a) a
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hstep : ∀ c : ComplAssign (pauliSupport P),
      star (ψ (glueBits (pauliSupport P) a c))
          * pauliSignAt P (glueBits (pauliSupport P) a c)
          * ψ (pauliFlip P (glueBits (pauliSupport P) a c))
        = signLeft (pauliSupport P) P a *
            (star (ψ (glueBits (pauliSupport P) a c)) *
              ψ (glueBits (pauliSupport P) (flipLeft (pauliSupport P) P a) c)) := by
    intro c
    rw [pauliSignAt_glueBits
          (show P.zset ⊆ pauliSupport P from fun i hi =>
            mem_pauliSupport.mpr (Or.inr hi)) a c,
      pauliFlip_glueBits
          (show P.xset ⊆ pauliSupport P from fun i hi =>
            mem_pauliSupport.mpr (Or.inl hi)) a c]
    ring
  rw [Finset.sum_congr rfl (fun c _ => hstep c), ← Finset.mul_sum, rho_apply]
  congr 1
  exact Finset.sum_congr rfl (fun c _ => mul_comm _ _)

/-! ## 4. Locality: equal `rho` on the support gives equal expectations -/

/-- **The Pauli expectation depends only on `rho` on the support of `P`.**  If the
reduced density matrices of two pure states `ψ` and `φ` agree on
`pauliSupport P`, then the expectations of `P` agree.  This is immediate from
`pauliExpectation_eq_sum_rho`, whose right-hand side only evaluates `rho` on the
support. -/
theorem pauliExpectation_eq_of_rho_eq_on_support {ψ φ : State n} {P : PauliString n}
    (h : rho ψ (pauliSupport P) = rho φ (pauliSupport P)) :
    pauliExpectation ψ P = pauliExpectation φ P := by
  rw [pauliExpectation_eq_sum_rho ψ P, pauliExpectation_eq_sum_rho φ P, h]

end

end QuantumComplexityTheory.Shallow2DBoundary
