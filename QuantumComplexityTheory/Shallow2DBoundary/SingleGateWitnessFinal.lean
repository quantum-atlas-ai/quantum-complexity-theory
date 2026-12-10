import QuantumComplexityTheory.Shallow2DBoundary.SingleGateWitness

/-!

# shallow-2d formalization: the single-gate tensor witness is exactly two (P9.90)

`SingleGateWitness.lean` assembled the infrastructure of P27-5 (inventory row `P9.90`):
the single-edge free count, the product two-strip decomposition of the single-gate state,
the explicit entry formula for `ρ` on `{u} ∪ {v}`, and the invariance of `Corr` under a
nonzero scalar.  This file closes the two missing theorems:

* `corrPair_singleEdge`: for a single `CZ` on `(u,v)` applied to a product input `w`, a
  cut `S` with `u ∈ S`, `v ∉ S` and `cutRank ψ S ≥ 2` makes the pair `({u}, {v})`
  correlated, i.e. `ρ_{uv}` is **not** a single Kronecker product;
* `not_corrPair_card_le_one`: any pair with `|A| + |B| ≤ 1` has an empty side and is
  never correlated;
* `tx_eq_two_singleGate`: consequently `t_×(S) = 2` for the single-gate state.

## Contents

* §1 `not_corrPair_card_le_one`: a witness of size at most one is impossible, so the
  lower bound for `t_×` is `2`;
* §2 the matrix layer: a rank-one amplitude matrix `Φ Φ*` is a single Kronecker product
  only if the entries of `Φ` satisfy the four-entry multiplicativity relation.  For a
  nonzero amplitude matrix with the `CZ` sign pattern this relation fails, which is the
  two-by-two entanglement of the `CZ` output;
* §3 the reduced state on `{u} ∪ {v}` as a nonzero scalar times the rank-one matrix
  `Φ Φ*` (`rhoUnionSplit_singleGate_eq_smul_vecMulVec`), and `corrPair_singleEdge`;
* §4 `tx_eq_two_singleGate`.

## Method

The key point is that `ρ_{uv}` is `c • (Φ Φ*)` with `c > 0` the squared norm of the
amplitudes outside `{u,v}`, and `Φ (a,b) = czKernel a b · w u a · w v b` is nowhere zero
once `cutRank ≥ 2` (the free count is then one).  A single Kronecker product can only
produce amplitude matrices whose four entries satisfy
`Φ(a₀,b₀)Φ(a₁,b₁) = Φ(a₀,b₁)Φ(a₁,b₀)`; for the `CZ` kernel the two sides are `-A` and
`A` with `A ≠ 0`.  Normalisation is never used, only nonvanishing.

## Boundary

Only the single-gate state `applyCZLayer {(u,v)} (localProductState w)` is covered: the
surrounding one-qubit layers of the source's P9.90 are not formalized here (they are
local invertible layers, which the source uses only to argue that entanglement is
preserved).  Nothing here touches the multi-gate inventory rows, the causal cone, or any
simulation cost.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped ComplexConjugate BigOperators

noncomputable section

/-! ## 1. A witness of size at most one is impossible -/

/-- **No pair with `|A| + |B| ≤ 1` is correlated.** Such a pair has an empty side, and the
reduced state on `A ∪ B` then carries a one-dimensional factor on that side, so it is
always a single Kronecker product.  This is the lower-bound half of `t_×(S) ≥ 2`. -/
theorem not_corrPair_card_le_one {n : ℕ} {ψ : State n} {S A B : Finset (Fin n)}
    (h : A.card + B.card ≤ 1) : ¬ CorrPair ψ S A B := by
  by_cases hA : A = ∅
  · subst hA
    exact corrPair_empty_left ψ S B
  · have hApos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
    have hBcard : B.card = 0 := by omega
    have hB : B = ∅ := Finset.card_eq_zero.mp hBcard
    subst hB
    exact corrPair_empty_right ψ S A

/-! ## 2. The matrix layer: `Φ Φ*` is not a single Kronecker product -/

/-- **A Kronecker-product matrix satisfies the four-entry relation.** If
`M : Matrix (α × β) (α × β)` is a single Kronecker product, then for every choice of two
row blocks and two column blocks the entries satisfy
`M((a,b),(a',b')) M((a'',b''),(a''',b''')) = M((a,b''),(a',b''')) M((a'',b),(a''',b'))`:
both sides are the same product of the `X`- and `Y`-entries in a different order. -/
theorem kron_four_entries {α β : Type*} {M : Matrix (α × β) (α × β) ℂ}
    (hM : ∃ X : Matrix α α ℂ, ∃ Y : Matrix β β ℂ, M = kron X Y)
    (a a' a'' a''' : α) (b b' b'' b''' : β) :
    M (a, b) (a', b') * M (a'', b'') (a''', b''') =
      M (a, b'') (a', b''') * M (a'', b) (a''', b') := by
  obtain ⟨X, Y, rfl⟩ := hM
  simp only [kron_apply]
  ring

/-- **A rank-one amplitude matrix with a sign pattern is not a single Kronecker product.**
If `Φ : α × β → ℂ` has a nonzero entry at `(a₀,b₀)` and its four corner entries violate the
multiplicativity relation `Φ(a₀,b₀)Φ(a₁,b₁) = Φ(a₀,b₁)Φ(a₁,b₀)`, then the matrix
`Φ Φ*` (entrywise `Φ p * conj (Φ q)`) is not a single Kronecker product.

This is the two-qubit entanglement criterion used in `corrPair_singleEdge`: a pure
two-qubit amplitude matrix is a product state exactly when its amplitude matrix factorises
(equivalently, when its `2 × 2` "Hadamard-type" sign pattern is absent). -/
theorem corr_vecMulVec_star_of_cross {α β : Type*} (Φ : α × β → ℂ)
    (a₀ a₁ : α) (b₀ b₁ : β) (h00 : Φ (a₀, b₀) ≠ 0)
    (hcr : Φ (a₀, b₀) * Φ (a₁, b₁) ≠ Φ (a₀, b₁) * Φ (a₁, b₀)) :
    Corr (Matrix.vecMulVec Φ (fun p => star (Φ p))) := by
  intro hXY
  obtain ⟨X, Y, hXY⟩ := hXY
  have hfour := kron_four_entries ⟨X, Y, hXY⟩ a₀ a₀ a₁ a₀ b₀ b₀ b₁ b₀
  simp only [Matrix.vecMulVec_apply] at hfour
  set s : ℂ := star (Φ (a₀, b₀)) with hsdef
  have hs : s ≠ 0 := by
    rw [hsdef]
    exact fun hz => h00 (by simpa using hz)
  have hsq : (Φ (a₀, b₀) * Φ (a₁, b₁)) * (s * s) =
      (Φ (a₀, b₁) * Φ (a₁, b₀)) * (s * s) := by
    linear_combination hfour
  exact hcr (mul_right_cancel₀ (mul_ne_zero hs hs) hsq)

/-! ## 3. The reduced state on `{u} ∪ {v}` and `corrPair_singleEdge` -/

/-- **The two-qubit amplitude at constant assignments.** On the two constant assignments
of the two endpoints the two-qubit amplitude is the `CZ` kernel times the two local
amplitudes. -/
lemma czTwoQubit_const {n : ℕ} {S : Finset (Fin n)} {u v : Fin n}
    (w : (q : Fin n) → Bool → ℂ)
    (hA : ({u} : Finset (Fin n)) ⊆ S)
    (hB : ({v} : Finset (Fin n)) ⊆ complFinset S)
    (hdisj : Disjoint ({u} : Finset (Fin n)) ({v} : Finset (Fin n)))
    (t s : Bool) :
    czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm
        ((fun _ => t), (fun _ => s))) = czKernel t s * w u t * w v s := by
  rw [czTwoQubit_unionRhoSymm]

/-- **The reduced state on `{u} ∪ {v}` is a scalar times the amplitude matrix `Φ Φ*`.**
The scalar is the squared norm of the amplitude of the rest of the register, and
`Φ` is the two-qubit amplitude after the `unionRhoRowEquiv` reindexing. -/
theorem rhoUnionSplit_singleGate_eq_smul_vecMulVec {n : ℕ} {S : Finset (Fin n)}
    {u v : Fin n} (w : (q : Fin n) → Bool → ℂ)
    (hA : ({u} : Finset (Fin n)) ⊆ S)
    (hB : ({v} : Finset (Fin n)) ⊆ complFinset S)
    (hdisj : Disjoint ({u} : Finset (Fin n)) ({v} : Finset (Fin n)))
    (huv : u ≠ v) :
    rhoUnionSplit (applyCZLayer ({(u, v)} : Finset (Fin n × Fin n))
        (localProductState w)) S ({u} : Finset (Fin n)) ({v} : Finset (Fin n))
        hA hB hdisj =
      (((∑ b : (↥(complFinset (({u} ∪ {v}) : Finset (Fin n))) → Bool),
          Complex.normSq (restProduct w (({u} ∪ {v}) : Finset (Fin n)) b)) : ℝ) : ℂ) •
        Matrix.vecMulVec
          (fun p : (↥({u} : Finset (Fin n)) → Bool) × (↥({v} : Finset (Fin n)) → Bool) =>
            czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm p))
          (fun p : (↥({u} : Finset (Fin n)) → Bool) × (↥({v} : Finset (Fin n)) → Bool) =>
            star (czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm p))) := by
  ext p q
  rw [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  exact rhoUnionSplit_singleGate_apply w hA hB hdisj huv p q

/-- **P9.90, the correlated pair.** For the single-gate state on a product input, a cut
with `u ∈ S`, `v ∉ S` and cut rank at least two makes `({u}, {v})` a correlated pair:
the reduced state on `{u} ∪ {v}` is entangled, hence not a single Kronecker product.

The hypothesis `cutRank ≥ 2` is used (i) to derive that both local supports at `u` and
`v` are full — so that the two-qubit amplitude has no zero entries — and (ii) to derive
that some amplitude outside `{u,v}` is nonzero, so that the scalar prefactor does not
vanish. -/
theorem corrPair_singleEdge {n : ℕ} {S : Finset (Fin n)} {u v : Fin n}
    (w : (q : Fin n) → Bool → ℂ) (hcross : u ∈ S ∧ v ∉ S)
    (hrank : 2 ≤ cutRank (applyCZLayer ({(u, v)} : Finset (Fin n × Fin n))
      (localProductState w)) S) :
    CorrPair (applyCZLayer ({(u, v)} : Finset (Fin n × Fin n))
      (localProductState w)) S {u} {v} := by
  classical
  have huv : u ≠ v := by rintro rfl; exact hcross.2 hcross.1
  -- the state is nonzero, hence every local support is nonempty
  have hψne : applyCZLayer ({(u, v)} : Finset (Fin n × Fin n)) (localProductState w) ≠ 0 := by
    intro h0
    rw [h0] at hrank
    have hzero : cutRank (0 : State n) S = 0 := by
      rw [cutRank]
      have hmat : cutMatrix (0 : State n) S = 0 := rfl
      rw [hmat, Matrix.rank_zero]
    rw [hzero] at hrank
    omega
  have hprodne : localProductState w ≠ 0 := by
    intro h0
    exact hψne (by funext x; simp [applyCZLayer, h0])
  have hwne : ∀ q, w q ≠ 0 := by
    intro q hq
    apply hprodne
    funext x
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])
  have hu : ∀ q, (Pu w q).Nonempty := by
    intro q
    by_contra hq
    apply hwne q
    have hq0 : Pu w q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hq
    funext b
    have hb : b ∉ Pu w q := by rw [hq0]; exact Finset.notMem_empty b
    simpa [Pu, localSupp] using hb
  -- rank at least two gives the single-edge free count one, i.e. both supports are full
  obtain ⟨_hfc, hsu, hsv⟩ := freeCount_singleEdge_of_two_le_cutRank w hcross hu hrank
  have hwu : ∀ a, w u a ≠ 0 := localSupp_full_of_card_eq_two (by simpa [Pu] using hsu)
  have hwv : ∀ b, w v b ≠ 0 := localSupp_full_of_card_eq_two (by simpa [Pu] using hsv)
  have hA : ({u} : Finset (Fin n)) ⊆ S := by
    intro q hq
    rw [Finset.mem_singleton] at hq
    rw [hq]
    exact hcross.1
  have hB : ({v} : Finset (Fin n)) ⊆ complFinset S := by
    intro q hq
    rw [Finset.mem_singleton] at hq
    rw [hq]
    exact mem_complFinset.mpr hcross.2
  have hdisj : Disjoint ({u} : Finset (Fin n)) ({v} : Finset (Fin n)) := by
    rw [Finset.disjoint_singleton_left]
    simpa using huv
  -- the scalar prefactor is a positive sum of squared norms
  have hc : (((∑ b : (↥(complFinset (({u} ∪ {v}) : Finset (Fin n))) → Bool),
      Complex.normSq (restProduct w (({u} ∪ {v}) : Finset (Fin n)) b)) : ℝ) : ℂ) ≠ 0 := by
    have hpos : 0 < ∑ b : (↥(complFinset (({u} ∪ {v}) : Finset (Fin n))) → Bool),
        Complex.normSq (restProduct w (({u} ∪ {v}) : Finset (Fin n)) b) := by
      have hex : ∃ b : (↥(complFinset (({u} ∪ {v}) : Finset (Fin n))) → Bool),
          restProduct w (({u} ∪ {v}) : Finset (Fin n)) b ≠ 0 := by
        have hq : ∀ q : ↥(complFinset (({u} ∪ {v}) : Finset (Fin n))),
            ∃ t : Bool, w q.1 t ≠ 0 := by
          intro q
          obtain ⟨t, ht⟩ := hu q.1
          exact ⟨t, by simpa [Pu, localSupp] using ht⟩
        choose bb hbb using hq
        exact ⟨bb, by rw [restProduct]; exact Finset.prod_ne_zero_iff.mpr (fun q _ => hbb q)⟩
      obtain ⟨b₀, hb₀⟩ := hex
      have h1 : Complex.normSq (restProduct w (({u} ∪ {v}) : Finset (Fin n)) b₀) ≤
          ∑ b : (↥(complFinset (({u} ∪ {v}) : Finset (Fin n))) → Bool),
            Complex.normSq (restProduct w (({u} ∪ {v}) : Finset (Fin n)) b) :=
        Finset.single_le_sum (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ b₀)
      have h2 : 0 < Complex.normSq (restProduct w (({u} ∪ {v}) : Finset (Fin n)) b₀) :=
        Complex.normSq_pos.mpr hb₀
      linarith
    intro hzero
    apply ne_of_gt hpos
    exact_mod_cast hzero
  -- the four corner values of the two-qubit amplitude
  have hFF : czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm
      ((fun _ => false), (fun _ => false))) = w u false * w v false := by
    rw [czTwoQubit_const w hA hB hdisj false false]
    simp [czKernel]
  have hFT : czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm
      ((fun _ => false), (fun _ => true))) = w u false * w v true := by
    rw [czTwoQubit_const w hA hB hdisj false true]
    simp [czKernel]
  have hTF : czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm
      ((fun _ => true), (fun _ => false))) = w u true * w v false := by
    rw [czTwoQubit_const w hA hB hdisj true false]
    simp [czKernel]
  have hTT : czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm
      ((fun _ => true), (fun _ => true))) = -(w u true * w v true) := by
    rw [czTwoQubit_const w hA hB hdisj true true]
    simp [czKernel]
  -- the sign relation contradicts a Kronecker-product decomposition
  have hsign : czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm
        ((fun _ => false), (fun _ => false))) *
      czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm
        ((fun _ => true), (fun _ => true))) ≠
      czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm
        ((fun _ => false), (fun _ => true))) *
      czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm
        ((fun _ => true), (fun _ => false))) := by
    rw [hFF, hTT, hFT, hTF]
    intro heq
    have hA0 : (w u false * w v false) * (w u true * w v true) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hwu false) (hwv false))
        (mul_ne_zero (hwu true) (hwv true))
    have h2 : (((-1 : ℂ) - 1) * ((w u false * w v false) * (w u true * w v true))) = 0 := by
      linear_combination heq
    exact hA0 (mul_eq_zero.mp h2 |>.resolve_left (by norm_num))
  have hnot := corr_vecMulVec_star_of_cross
    (fun p : (↥({u} : Finset (Fin n)) → Bool) × (↥({v} : Finset (Fin n)) → Bool) =>
      czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm p))
    (fun _ : ↥({u} : Finset (Fin n)) => false)
    (fun _ : ↥({u} : Finset (Fin n)) => true)
    (fun _ : ↥({v} : Finset (Fin n)) => false)
    (fun _ : ↥({v} : Finset (Fin n)) => true)
    (by
      show czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm
        ((fun _ => false), (fun _ => false))) ≠ 0
      rw [hFF]
      exact mul_ne_zero (hwu false) (hwv false))
    (by
      show czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm
            ((fun _ => false), (fun _ => false))) *
          czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm
            ((fun _ => true), (fun _ => true))) ≠
          czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm
            ((fun _ => false), (fun _ => true))) *
          czTwoQubit w u v ((unionRhoRowEquiv hA hB hdisj).symm
            ((fun _ => true), (fun _ => false)))
      exact hsign)
  refine ⟨hA, hB, hdisj, ?_⟩
  rw [rhoUnionSplit_singleGate_eq_smul_vecMulVec w hA hB hdisj huv]
  by_contra hcon
  exact hcon ((corr_smul_iff _ hc _).mpr hnot)

/-! ## 4. The tensor witness of the single-gate state is two -/

/-- **P9.90: the single-gate state has tensor witness `t_×(S) = 2`.** The upper bound is
the correlated pair `({u}, {v})` of size two; the lower bound excludes every pair of size
at most one (`not_corrPair_card_le_one`). -/
theorem tx_eq_two_singleGate {n : ℕ} {S : Finset (Fin n)} {u v : Fin n}
    (w : (q : Fin n) → Bool → ℂ) (hcross : u ∈ S ∧ v ∉ S)
    (hrank : 2 ≤ cutRank (applyCZLayer ({(u, v)} : Finset (Fin n × Fin n))
      (localProductState w)) S) :
    tx (applyCZLayer ({(u, v)} : Finset (Fin n × Fin n)) (localProductState w)) S = 2 := by
  set ψ : State n := applyCZLayer ({(u, v)} : Finset (Fin n × Fin n)) (localProductState w)
    with hψdef
  have hwit : CorrPair ψ S {u} {v} := corrPair_singleEdge w hcross hrank
  have hup : tx ψ S ≤ (2 : WithTop ℕ) := by
    have h := tx_le_of_corrPair hwit
    rw [Finset.card_singleton, Finset.card_singleton] at h
    exact h
  have hlow : (2 : WithTop ℕ) ≤ tx ψ S := by
    have h2 : ¬ tx ψ S ≤ ((1 : ℕ) : WithTop ℕ) := by
      rw [tx_le_iff_hasWitnessLe]
      rintro ⟨A, B, hc, hle⟩
      exact not_corrPair_card_le_one hle hc
    rcases eq_or_ne (tx ψ S) ⊤ with htop | htop
    · rw [htop]
      exact le_top
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
      have hm1 : ¬ m ≤ 1 := fun hm1 => h2 (by rw [← hm]; exact WithTop.coe_le_coe.mpr hm1)
      have hm3 : 2 ≤ m := by omega
      rw [← hm]
      exact WithTop.coe_le_coe.mpr hm3
  exact le_antisymm hup hlow

end

end QuantumComplexityTheory.Shallow2DBoundary
