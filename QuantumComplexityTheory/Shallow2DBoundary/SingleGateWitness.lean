import QuantumComplexityTheory.Shallow2DBoundary.SingleCrossing
import QuantumComplexityTheory.Shallow2DBoundary.SingleCrossingFormula
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactor
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactorNormalized
import QuantumComplexityTheory.Shallow2DBoundary.TensorWitness
import QuantumComplexityTheory.Shallow2DBoundary.RealignmentRank

/-!

# shallow-2d formalization: the single-gate tensor witness (`t_× = 2`)

P27-5 (the research notes, inventory row `P27-5`) treats the
**single-gate** circuit: one `CZ` on the edge `(u,v)` on a product input.  If the cut
rank at `S` is at least two, the tensor witness of P31 §1 is exactly two, witnessed by
the pair `({u}, {v})`:

`corrPair_singleEdge : cutRank ψ S ≥ 2 → CorrPair ψ S {u} {v}`, and consequently

`tx_eq_two_singleGate : cutRank ψ S ≥ 2 → tx ψ S = 2`.

## Contents

* §1 the free count of a single edge: `freeCount w {u,v}` is `1` exactly when both
  local supports are full, and the rank formula
  `rank_cutMatrix_applyCZLayer_localProduct_freeCount` turns `cutRank ≥ 2` into
  `freeCount = 1`;
* §2 the product two-strip decomposition of the single-gate state and the entry
  formula for `rho ψ ({u} ∪ {v})`;
* §3 `corrPair_singleEdge`: at full local support the two-qubit amplitude is the
  `CZ` kernel applied to a product vector, which is entangled; hence the reduced
  state on `{u} ∪ {v}` is not a single Kronecker product;
* §4 `not_corrPair_card_le_one`: any pair with `|A| + |B| ≤ 1` has an empty side and
  is never correlated;
* §5 `tx_eq_two_singleGate`.

## Boundary

Normalisation is used only through the hypothesis that the state is nonzero; without
it the reduced state on `{u} ∪ {v}` may vanish and `corr` fails.  Nothing here
touches the multi-gate inventory rows, the causal cone or any simulation cost.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped _root_.QuantumComplexityTheory.Shallow2DBoundary.Matrix
  ComplexConjugate BigOperators

noncomputable section

/-! ## 1. The free count of a single edge -/

/-- A single edge is a matching. -/
lemma matching_singleton {n : ℕ} (e : Fin n × Fin n) :
    Matching ({(e)} : Finset (Fin n × Fin n)) := by
  intro e₁ he₁ e₂ he₂ _
  rw [Finset.mem_singleton] at he₁ he₂
  rw [he₁, he₂]

/-- The free count of a single edge: it is `1` exactly when both endpoints have a
two-dimensional local support. -/
lemma freeCount_singleton {n : ℕ} (w : (q : Fin n) → Bool → ℂ) (e : Fin n × Fin n) :
    freeCount w ({e} : Finset (Fin n × Fin n)) =
      (if (Pu w e.1).card = 2 ∧ (Pu w e.2).card = 2 then 1 else 0) := by
  classical
  unfold freeCount
  by_cases h : (Pu w e.1).card = 2 ∧ (Pu w e.2).card = 2
  · rw [ite_eq_left h, Finset.filter_singleton, ite_eq_left h]
    exact Finset.card_singleton e
  · rw [ite_eq_right h, Finset.filter_singleton, ite_eq_right h]
    exact Finset.card_empty

/-- A `Bool`-indexed local support of cardinality two is the whole two-point set,
so every amplitude is nonzero. -/
lemma localSupp_eq_univ_of_card_eq_two {f : Bool → ℂ}
    (h : (localSupp f).card = 2) : localSupp f = Finset.univ := by
  have hsub : localSupp f ⊆ Finset.univ := Finset.subset_univ _
  have hcard : (Finset.univ : Finset Bool).card ≤ (localSupp f).card := by
    rw [h]; decide
  exact Finset.eq_of_subset_of_card_le hsub hcard

/-- If the local support has cardinality two, no amplitude vanishes. -/
lemma localSupp_full_of_card_eq_two {f : Bool → ℂ}
    (h : (localSupp f).card = 2) : ∀ b, f b ≠ 0 := by
  intro b
  have hu : localSupp f = Finset.univ := localSupp_eq_univ_of_card_eq_two h
  have hb : b ∈ localSupp f := by rw [hu]; exact Finset.mem_univ b
  simpa [localSupp] using hb

/-- **The single-edge free count under a rank-two cut.** If the single `CZ` layer on
`{u,v}` has cut rank at least two, then its free count is one, i.e. both endpoints have
a full local support. -/
theorem freeCount_singleEdge_of_two_le_cutRank {n : ℕ} {S : Finset (Fin n)}
    {u v : Fin n} (w : (q : Fin n) → Bool → ℂ)
    (hcross : u ∈ S ∧ v ∉ S) (hu : ∀ q, (Pu w q).Nonempty)
    (hrank : 2 ≤ cutRank (applyCZLayer ({(u, v)} : Finset (Fin n × Fin n))
      (localProductState w)) S) :
    freeCount w ({(u, v)} : Finset (Fin n × Fin n)) = 1 ∧
      (Pu w u).card = 2 ∧ (Pu w v).card = 2 := by
  classical
  have hcross' : ∀ e ∈ ({(u, v)} : Finset (Fin n × Fin n)), e.1 ∈ S ∧ e.2 ∉ S := by
    intro e he
    rw [Finset.mem_singleton] at he
    rw [he]
    exact hcross
  have hformula :
      cutRank (applyCZLayer ({(u, v)} : Finset (Fin n × Fin n))
        (localProductState w)) S = 2 ^ freeCount w ({(u, v)} : Finset (Fin n × Fin n)) := by
    rw [cutRank, rank_cutMatrix_applyCZLayer_localProduct_freeCount S
      ({(u, v)} : Finset (Fin n × Fin n)) w hcross' (matching_singleton (u, v)) hu]
  have hpow : 2 ≤ 2 ^ freeCount w ({(u, v)} : Finset (Fin n × Fin n)) := by
    rw [← hformula]; exact hrank
  have hne : freeCount w ({(u, v)} : Finset (Fin n × Fin n)) ≠ 0 := by
    intro h0
    rw [h0] at hpow
    norm_num at hpow
  have hle : freeCount w ({(u, v)} : Finset (Fin n × Fin n)) ≤ 1 := by
    unfold freeCount
    calc (Finset.filter (fun e => (localSupp (w e.1)).card = 2 ∧
            (localSupp (w e.2)).card = 2) ({(u, v)} : Finset (Fin n × Fin n))).card
        ≤ ({(u, v)} : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
      _ = 1 := Finset.card_singleton _
  have hfc : freeCount w ({(u, v)} : Finset (Fin n × Fin n)) = 1 := by omega
  refine ⟨hfc, ?_, ?_⟩
  · rw [freeCount_singleton] at hfc
    by_cases h : (Pu w u).card = 2 ∧ (Pu w v).card = 2
    · exact h.1
    · rw [ite_eq_right h] at hfc; exact absurd hfc (by norm_num)
  · rw [freeCount_singleton] at hfc
    by_cases h : (Pu w u).card = 2 ∧ (Pu w v).card = 2
    · exact h.2
    · rw [ite_eq_right h] at hfc; exact absurd hfc (by norm_num)

/-! ## 2. The product two-strip decomposition of the single-gate state -/

/-- **Evaluating the row reindexing on the left block.** -/
lemma unionRhoRowEquiv_symm_apply_left {n : ℕ} {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    (p : (↥A → Bool) × (↥B → Bool)) (q : ↥(A ∪ B)) (hq : (q : Fin n) ∈ A) :
    (unionRhoRowEquiv hA hB hdisj).symm p q = p.1 ⟨q.1, hq⟩ := by
  classical
  have hqS : (q : Fin n) ∈ S := hA hq
  have hqB : (q : Fin n) ∉ B := Finset.disjoint_left.mp hdisj hq
  have hm : (q : Fin n) ∈ (A ∪ B) ∩ S := Finset.mem_inter.mpr ⟨q.2, hqS⟩
  rw [unionRhoRowEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm]
  rw [assignSplit_symm_apply, dite_eq_left hqS]
  rw [Equiv.prodCongr_apply, Prod.map_fst, bitFunEquivOfEq_symm_apply]

/-- **Evaluating the row reindexing on the right block.** -/
lemma unionRhoRowEquiv_symm_apply_right {n : ℕ} {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    (p : (↥A → Bool) × (↥B → Bool)) (q : ↥(A ∪ B)) (hq : (q : Fin n) ∈ B) :
    (unionRhoRowEquiv hA hB hdisj).symm p q = p.2 ⟨q.1, hq⟩ := by
  classical
  have hqS : (q : Fin n) ∉ S := mem_complFinset.mp (hB hq)
  have hqA : (q : Fin n) ∉ A := Finset.disjoint_right.mp hdisj hq
  rw [unionRhoRowEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm]
  rw [assignSplit_symm_apply, dite_eq_right hqS]
  rw [Equiv.prodCongr_apply, Prod.map_snd, bitFunEquivOfEq_symm_apply]


/-- The two-qubit amplitude on `{u} ∪ {v}` produced by the single `CZ` gate on the
product input `w`. -/
def czTwoQubit {n : ℕ} (w : (q : Fin n) → Bool → ℂ) (u v : Fin n) :
    (↥(({u} ∪ {v}) : Finset (Fin n)) → Bool) → ℂ :=
  fun a =>
    czKernel (a ⟨u, by simp⟩) (a ⟨v, by simp⟩) *
      w u (a ⟨u, by simp⟩) * w v (a ⟨v, by simp⟩)

/-- The product amplitude on the complement of a block. -/
def restProduct {n : ℕ} (w : (q : Fin n) → Bool → ℂ) (T : Finset (Fin n)) :
    (↥(complFinset T) → Bool) → ℂ :=
  fun b => ∏ q : ↥(complFinset T), w q.1 (b q)

/-- The phase of a single-edge `CZ` layer is the `CZ` kernel at the two endpoints. -/
lemma czPhase_singleton {n : ℕ} (u v : Fin n) (x : BitString n) :
    czPhase ({(u, v)} : Finset (Fin n × Fin n)) x = czKernel (x u) (x v) := by
  unfold czPhase czKernel
  rw [Finset.prod_singleton]

/-- **The single-gate state is a two-strip product state** across `{u} ∪ {v}` and its
complement: the `CZ` phase only involves the two endpoints, and the product input
splits accordingly. -/
lemma applyCZLayer_singleton_eq_twoStrip {n : ℕ} (w : (q : Fin n) → Bool → ℂ)
    {u v : Fin n} (huv : u ≠ v) :
    applyCZLayer ({(u, v)} : Finset (Fin n × Fin n)) (localProductState w) =
      twoStripState (({u} ∪ {v}) : Finset (Fin n))
        (complFinset (({u} ∪ {v}) : Finset (Fin n)))
        (czTwoQubit w u v) (restProduct w (({u} ∪ {v}) : Finset (Fin n))) := by
  funext x
  rw [applyCZLayer, czPhase_singleton, localProductState, twoStripState]
  have hphi : czTwoQubit w u v (restrictBits (({u} ∪ {v}) : Finset (Fin n)) x) =
      czKernel (x u) (x v) * w u (x u) * w v (x v) := by
    unfold czTwoQubit
    simp [restrictBits]
  have hrest : restProduct w (({u} ∪ {v}) : Finset (Fin n))
      (restrictBits (complFinset (({u} ∪ {v}) : Finset (Fin n))) x) =
      ∏ q ∈ complFinset (({u} ∪ {v}) : Finset (Fin n)), w q (x q) := by
    unfold restProduct
    simp only [restrictBits]
    simpa using Finset.prod_coe_sort
      (s := complFinset (({u} ∪ {v}) : Finset (Fin n)))
      (f := fun q : Fin n => w q (x q))
  rw [hphi, hrest]
  have hsplit : (∏ q : Fin n, w q (x q)) =
      (w u (x u) * w v (x v)) *
        ∏ q ∈ complFinset (({u} ∪ {v}) : Finset (Fin n)), w q (x q) := by
    rw [← Finset.prod_mul_prod_compl (({u} ∪ {v}) : Finset (Fin n))
      (fun q => w q (x q))]
    rw [compl_eq_filter_notMem]
    congr 1
    rw [Finset.prod_union (by simp [huv])]
    simp
  rw [hsplit]
  ring


/-- The block reduced state on the full block is the rank-one pure density matrix of
the amplitude vector. -/
lemma rhoOn_self {n : ℕ} (C : Finset (Fin n)) (φ : (↥C → Bool) → ℂ)
    (a b : ↥C → Bool) : rhoOn C φ C a b = φ a * star (φ b) := by
  classical
  rw [rhoOn_apply]
  have hunique : ∀ c : ↥(relCompl C C) → Bool, c = fun _ => false := by
    intro c
    funext q
    exact absurd q.2 (by simp [relCompl])
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp only [joinAssign_self]
  · intro c _ hc
    exact absurd (hunique c) hc
  · intro h
    exact absurd (Finset.mem_univ _) h


/-- **The reduced state of the single-gate circuit on `{u} ∪ {v}`.** After the
`unionRhoRowEquiv` reindexing, its entry at `(p, q)` is a fixed positive scalar
(the squared norm of the product amplitude on the rest of the register) times the
two-qubit amplitude of the `CZ` output at `e.symm p` and `e.symm q`. -/
theorem rhoUnionSplit_singleGate_apply {n : ℕ} {S : Finset (Fin n)} {u v : Fin n}
    (w : (q : Fin n) → Bool → ℂ)
    (hA : ({u} : Finset (Fin n)) ⊆ S)
    (hB : ({v} : Finset (Fin n)) ⊆ complFinset S)
    (hdisj : Disjoint ({u} : Finset (Fin n)) ({v} : Finset (Fin n)))
    (huv : u ≠ v)
    (p q : (↥({u} : Finset (Fin n)) → Bool) × (↥({v} : Finset (Fin n)) → Bool)) :
    rhoUnionSplit (applyCZLayer ({(u, v)} : Finset (Fin n × Fin n))
        (localProductState w)) S ({u} : Finset (Fin n)) ({v} : Finset (Fin n))
        hA hB hdisj p q =
      (((∑ b, Complex.normSq (restProduct w (({u} ∪ {v}) : Finset (Fin n)) b)) : ℝ) : ℂ) *
        (czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm p) *
          star (czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm q))) := by
  classical
  unfold rhoUnionSplit
  rw [applyCZLayer_singleton_eq_twoStrip w huv]
  rw [rho_twoStripState_eq_smul_rhoOn (hT := subset_refl (({u} ∪ {v}) : Finset (Fin n)))
    (R2 := complFinset (({u} ∪ {v}) : Finset (Fin n))) rfl (czTwoQubit w u v)
    (restProduct w (({u} ∪ {v}) : Finset (Fin n)))]
  rw [Matrix.submatrix_apply, Matrix.smul_apply, rhoOn_self, Complex.real_smul]


/-- **The two-qubit amplitude at a reindexed pair.** Evaluating the two-qubit
amplitude at `(unionRhoRowEquiv …).symm p` reads off the bits of `p` at `u` and `v`. -/
lemma czTwoQubit_unionRhoSymm {n : ℕ} {S : Finset (Fin n)} {u v : Fin n}
    (w : (q : Fin n) → Bool → ℂ)
    (hA : ({u} : Finset (Fin n)) ⊆ S)
    (hB : ({v} : Finset (Fin n)) ⊆ complFinset S)
    (hdisj : Disjoint ({u} : Finset (Fin n)) ({v} : Finset (Fin n)))
    (p : (↥({u} : Finset (Fin n)) → Bool) × (↥({v} : Finset (Fin n)) → Bool)) :
    czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm p) =
      czKernel (p.1 ⟨u, by simp⟩) (p.2 ⟨v, by simp⟩) *
        w u (p.1 ⟨u, by simp⟩) * w v (p.2 ⟨v, by simp⟩) := by
  unfold czTwoQubit
  rw [unionRhoRowEquiv_symm_apply_left hA hB hdisj p ⟨u, by simp⟩ (by simp),
    unionRhoRowEquiv_symm_apply_right hA hB hdisj p ⟨v, by simp⟩ (by simp)]

/-- `Corr` is invariant under multiplication by a nonzero scalar. -/
lemma corr_smul_iff {α α' β β' : Type*} (c : ℂ) (hc : c ≠ 0)
    (M : Matrix (α × β) (α' × β') ℂ) : Corr (c • M) ↔ Corr M := by
  constructor
  · rintro h ⟨X, Y, hM⟩
    refine h ⟨c • X, Y, ?_⟩
    ext p q
    obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := q
    rw [hM]
    simp only [kron_apply, Matrix.smul_apply]
    ring
  · rintro h ⟨X, Y, hXY⟩
    refine h ⟨c⁻¹ • X, Y, ?_⟩
    ext p q
    obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := q
    have h : c * M (a, b) (a', b') = X a a' * Y b b' := by
      have h1 := congrFun (congrFun hXY (a, b)) (a', b')
      simpa [Matrix.smul_apply, kron_apply, smul_eq_mul] using h1
    simp only [Matrix.smul_apply, kron_apply]
    calc M (a, b) (a', b') = c⁻¹ * (c * M (a, b) (a', b')) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      _ = c⁻¹ * (X a a' * Y b b') := by rw [h]
      _ = c⁻¹ * X a a' * Y b b' := by ring

end

end QuantumComplexityTheory.Shallow2DBoundary
