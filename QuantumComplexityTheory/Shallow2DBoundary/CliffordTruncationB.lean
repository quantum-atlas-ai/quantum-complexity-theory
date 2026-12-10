import QuantumComplexityTheory.Shallow2DBoundary.CliffordTruncation
import QuantumComplexityTheory.Shallow2DBoundary.BFamilyLazy

/-!

# P11.6 for the B family: from the prepared distribution to block additivity
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### 1. Product entropies with dependent fibres -/

/-- The product over all indices other than `i`, written over the subtype. -/
lemma prod_erase_eq_prod_subtype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Type*} [CommMonoid M] (i : ι) (g : ι → M) :
    (∏ j ∈ Finset.univ.erase i, g j) = ∏ j : {j // j ≠ i}, g j.1 :=
  Finset.prod_subtype _ (fun x => by simp) _

/-- **The Shannon entropy of a product distribution with dependent fibres is the
sum of the fibre entropies.** This is `DeltaStar.shannonEntropy_pi` with the
common fibre `Bool` replaced by an arbitrary family `Y i`; the proof is the same
one: expand `Real.negMulLog` of a product (`negMulLog_prod`), split the sum over
the function type at one coordinate (`Equiv.piSplitAt`), and factor the sum of a
product over a dependent function type (`Finset.prod_univ_sum`).

Each fibre carries total mass one (`hf`); no positivity is assumed, the identity
is algebraic in `Real.negMulLog`. -/
theorem shannonEntropy_pi_dep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y : ι → Type*} [∀ i, Fintype (Y i)]
    (f : (i : ι) → Y i → ℝ) (hf : ∀ i, ∑ y, f i y = 1) :
    shannonEntropy (fun w : (i : ι) → Y i => ∏ i, f i (w i)) =
      ∑ i, shannonEntropy (f i) := by
  classical
  rw [shannonEntropy_eq_sum_negMulLog]
  rw [show (∑ i, shannonEntropy (f i)) = ∑ i, ∑ b, Real.negMulLog (f i b) from
    Finset.sum_congr rfl (fun i _ => shannonEntropy_eq_sum_negMulLog (f i))]
  have hpoint : ∀ w : (i : ι) → Y i, Real.negMulLog (∏ i, f i (w i)) =
      ∑ i, (∏ j ∈ Finset.univ.erase i, f j (w j)) * Real.negMulLog (f i (w i)) := by
    intro w
    have h := negMulLog_prod (Finset.univ : Finset ι) (fun i => f i (w i))
    simpa using h
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  -- reindex the product over the erased index set as a product over the subtype
  have hstep : (∑ w : (j : ι) → Y j,
        (∏ j ∈ Finset.univ.erase i, f j (w j)) * Real.negMulLog (f i (w i))) =
      ∑ p : Y i × ((j : {j // j ≠ i}) → Y j),
        Real.negMulLog (f i p.1) * ∏ j : {j // j ≠ i}, f j.1 (p.2 j) := by
    refine Fintype.sum_equiv (Equiv.piSplitAt i Y) _ _ (fun w => ?_)
    rw [prod_erase_eq_prod_subtype]
    exact mul_comm _ _
  rw [hstep, Fintype.sum_prod_type]
  -- the sum over the pair factorizes
  have hmul : ∀ y : Y i,
      (∑ w : (j : {j // j ≠ i}) → Y j, Real.negMulLog (f i y) *
        ∏ j : {j // j ≠ i}, f j.1 (w j)) =
      Real.negMulLog (f i y) * ∏ j : {j // j ≠ i}, ∑ y : Y j.1, f j.1 y := by
    intro y
    rw [← Finset.mul_sum,
      Finset.prod_univ_sum (fun j : {j // j ≠ i} => (Finset.univ : Finset (Y j.1)))
        (fun j (y : Y j.1) => f j.1 y),
      Fintype.piFinset_univ]
  simp_rw [hmul]
  have hprod : (∏ j : {j // j ≠ i}, ∑ y : Y j.1, f j.1 y) = 1 := by
    refine Finset.prod_eq_one (fun j _ => ?_)
    exact hf j.1
  rw [← Finset.sum_mul, hprod, mul_one]

/-! ### 2. Splitting an assignment on a cut by the blocks

The marginal `marginal p S a` of a distribution that is a product over the blocks of
a pairwise disjoint covering family `P` factorizes over the pieces `S ∩ A`. This
section supplies the index bookkeeping: the pieces of an assignment on `S`, and the
bijection between assignments on `S` and one assignment per piece. -/

/-- The piece of an assignment on `S` inside the block `A`. -/
def pieceAssign {n : ℕ} (S : Finset (Fin n)) (P : Finset (Finset (Fin n)))
    (a : ↥S → Bool) : (A : ↥P) → ↥(S ∩ (A : Finset (Fin n))) → Bool :=
  fun A => cutPieceAssign S (A : Finset (Fin n)) a

/-- **Different assignments on `S` differ on some piece**, provided the blocks cover
the register. -/
lemma pieceAssign_injective {n : ℕ} {S : Finset (Fin n)} {P : Finset (Finset (Fin n))}
    (hcover : P.biUnion id = Finset.univ) :
    Function.Injective (pieceAssign S P) := by
  intro a a' h
  funext q
  obtain ⟨A, hA, hq⟩ :=
    Finset.mem_biUnion.mp (by rw [hcover]; exact Finset.mem_univ (q : Fin n))
  have hq' : (q : Fin n) ∈ S ∩ A := Finset.mem_inter.mpr ⟨q.2, hq⟩
  have := congrFun (congrFun h ⟨A, hA⟩) ⟨(q : Fin n), hq'⟩
  simpa [pieceAssign, cutPieceAssign, restrictAssign] using this

/-- **Every tuple of pieces comes from an assignment on `S`.** The pieces `S ∩ A` are
pairwise disjoint, so they can be glued by `exists_assign_of_pairwiseDisjoint`. -/
lemma pieceAssign_surjective {n : ℕ} {S : Finset (Fin n)} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) :
    Function.Surjective (pieceAssign S P) := by
  classical
  intro w
  have hdisjP : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint (S ∩ A) (S ∩ B) := by
    intro A hA B hB hAB
    rw [Finset.disjoint_left]
    intro q hqA hqB
    exact Finset.disjoint_left.mp (hdisj A hA B hB hAB)
      (Finset.mem_inter.mp hqA).2 (Finset.mem_inter.mp hqB).2
  obtain ⟨a, ha⟩ := exists_assign_of_pairwiseDisjoint (T := S) P (fun A => S ∩ A)
    (fun A _ => Finset.inter_subset_left) hdisjP
    (fun A => if h : A ∈ P then w ⟨A, h⟩ else fun _ => false)
  refine ⟨a, ?_⟩
  funext A q
  have h := congrFun (ha (A : Finset (Fin n)) A.2) q
  rw [dite_eq_left A.2] at h
  simpa [pieceAssign, cutPieceAssign, restrictAssign] using h

/-- **Assignments on a cut split into one assignment per block piece.** -/
def pieceEquiv {n : ℕ} (S : Finset (Fin n)) (P : Finset (Finset (Fin n)))
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ) :
    (↥S → Bool) ≃ ((A : ↥P) → ↥(S ∩ (A : Finset (Fin n))) → Bool) :=
  Equiv.ofBijective (pieceAssign S P)
    ⟨pieceAssign_injective hcover, pieceAssign_surjective hdisj⟩

/-! ### 3. The marginal of a product of real factors -/

/-- The **unnormalised marginal of a local factor** `f` on the piece `S ∩ A`: sum
`f` over the assignments of `A` that agree with `b` on `S ∩ A`. -/
def localMarg {n : ℕ} (S : Finset (Fin n)) (A : Finset (Fin n)) (f : (↥A → Bool) → ℝ) :
    (↥(S ∩ A) → Bool) → ℝ :=
  fun b => ∑ z : ↥(relCompl A (S ∩ A)) → Bool, f (joinAssign A (S ∩ A) b z)

/-- **The pieces `A \ S` of the complement of `S`.** -/
lemma relCompl_subset_complFinset {n : ℕ} {S A : Finset (Fin n)} :
    relCompl A (S ∩ A) ⊆ complFinset S :=
  fun _q hq => mem_complFinset.mpr (fun hqS =>
    (mem_relCompl.mp hq).2 (Finset.mem_inter.mpr ⟨hqS, (mem_relCompl.mp hq).1⟩))

/-- The pieces of the complement of `S` are pairwise disjoint. -/
lemma relCompl_pairwiseDisjoint {n : ℕ} {S : Finset (Fin n)} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) :
    ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
      Disjoint (relCompl A (S ∩ A)) (relCompl B (S ∩ B)) := by
  intro A hA B hB hAB
  rw [Finset.disjoint_left]
  intro q hqA hqB
  exact Finset.disjoint_left.mp (hdisj A hA B hB hAB)
    (relCompl_subset (A : Finset (Fin n)) (S ∩ A) hqA)
    (relCompl_subset (B : Finset (Fin n)) (S ∩ B) hqB)

/-- **Gluing the pieces of the complement of `S` back into an assignment.** -/
lemma exists_complAssign_of_pieces {n : ℕ} {S : Finset (Fin n)}
    {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (w : (A : ↥P) → ↥(relCompl (A : Finset (Fin n)) (S ∩ (A : Finset (Fin n)))) → Bool) :
    ∃ c : ComplAssign S, ∀ (A : ↥P)
      (q : ↥(relCompl (A : Finset (Fin n)) (S ∩ (A : Finset (Fin n))))),
      c ⟨q.1, relCompl_subset_complFinset q.2⟩ = w A q := by
  classical
  obtain ⟨c, hc⟩ := exists_assign_of_pairwiseDisjoint (T := complFinset S) P
    (fun A => relCompl A (S ∩ A)) (fun A _ => relCompl_subset_complFinset)
    (relCompl_pairwiseDisjoint hdisj)
    (fun A => if h : A ∈ P then w ⟨A, h⟩ else fun _ => false)
  refine ⟨c, fun A q => ?_⟩
  have h := congrFun (hc (A : Finset (Fin n)) A.2) q
  rw [dite_eq_left A.2] at h
  exact h

/-- The map sending an assignment on the complement of `S` to its pieces on `A \ S`. -/
def complPieceAssign {n : ℕ} (S : Finset (Fin n)) (P : Finset (Finset (Fin n))) :
    ComplAssign S → ((A : ↥P) → ↥(relCompl (A : Finset (Fin n))
      (S ∩ (A : Finset (Fin n)))) → Bool) :=
  fun c _A q => c ⟨q.1, relCompl_subset_complFinset q.2⟩

/-- **The pieces of the complement are again a bijection.** -/
lemma complPieceAssign_injective {n : ℕ} {S : Finset (Fin n)}
    {P : Finset (Finset (Fin n))} (hcover : P.biUnion id = Finset.univ) :
    Function.Injective (complPieceAssign S P) := by
  intro c c' h
  funext q
  obtain ⟨A, hA, hq⟩ := Finset.mem_biUnion.mp (by rw [hcover]; exact Finset.mem_univ (q : Fin n))
  have hqS : (q : Fin n) ∉ S := mem_complFinset.mp q.2
  have hq' : (q : Fin n) ∈ relCompl A (S ∩ A) :=
    mem_relCompl.mpr ⟨hq, fun hmem => hqS (Finset.mem_inter.mp hmem).1⟩
  have hstep := congrFun (congrFun h ⟨A, hA⟩) ⟨(q : Fin n), hq'⟩
  simpa [complPieceAssign] using hstep

/-- **The marginal of a product of real factors factorizes over the block pieces.** -/
theorem marginal_prod_factors {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (f : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℝ)
    (S : Finset (Fin n)) (a : ↥S → Bool) :
    marginal (fun x => ∏ A : ↥P, f A (restrictBits (A : Finset (Fin n)) x)) S a =
      ∏ A : ↥P, localMarg S (A : Finset (Fin n)) (f A)
        (cutPieceAssign S (A : Finset (Fin n)) a) := by
  classical
  -- rewrite every summand using the block pieces
  have hterm : ∀ c : ComplAssign S,
      (∏ A : ↥P, f A (restrictBits (A : Finset (Fin n)) (glueBits S a c))) =
        ∏ A : ↥P, f A (joinAssign (A : Finset (Fin n))
          (S ∩ (A : Finset (Fin n))) (cutPieceAssign S (A : Finset (Fin n)) a)
          (complPieceAssign S P c A)) := by
    intro c
    refine Finset.prod_congr rfl (fun A _ => ?_)
    have harg : restrictBits (A : Finset (Fin n)) (glueBits S a c) =
        joinAssign (A : Finset (Fin n)) (S ∩ (A : Finset (Fin n)))
          (cutPieceAssign S (A : Finset (Fin n)) a) (complPieceAssign S P c A) := by
      rw [restrictBits_glueBits]
      funext q
      unfold joinAssign
      by_cases hq : (q : Fin n) ∈ S ∩ (A : Finset (Fin n))
      · simp only [dite_eq_left hq]
        exact congrArg a (Subtype.ext rfl)
      · simp only [dite_eq_right hq]
        exact congrArg c (Subtype.ext rfl)
    rw [harg]
  change (∑ c : ComplAssign S,
      ∏ A : ↥P, f A (restrictBits (A : Finset (Fin n)) (glueBits S a c))) = _
  rw [Finset.sum_congr rfl (fun c _ => hterm c)]
  -- reindex the sum over the complement by its pieces
  rw [show (∑ c : ComplAssign S, ∏ A : ↥P, f A (joinAssign (A : Finset (Fin n))
        (S ∩ (A : Finset (Fin n))) (cutPieceAssign S (A : Finset (Fin n)) a)
        (complPieceAssign S P c A))) =
      ∑ w : ((A : ↥P) → ↥(relCompl (A : Finset (Fin n))
          (S ∩ (A : Finset (Fin n)))) → Bool),
        ∏ A : ↥P, f A (joinAssign (A : Finset (Fin n))
          (S ∩ (A : Finset (Fin n))) (cutPieceAssign S (A : Finset (Fin n)) a)
          (w A)) from
    Finset.sum_bij (fun c _ => complPieceAssign S P c)
      (fun c _ => Finset.mem_univ _)
      (fun c _ c' _ h => complPieceAssign_injective hcover h)
      (fun w _ => by
        obtain ⟨c, hc⟩ := exists_complAssign_of_pieces hdisj w
        exact ⟨c, Finset.mem_univ _, funext fun A => funext fun q => hc A q⟩)
      (fun c _ => rfl)]
  -- factor the sum over the dependent product of a product
  have hfac := Finset.prod_univ_sum
    (κ := fun A : ↥P => ↥(relCompl (A : Finset (Fin n))
      (S ∩ (A : Finset (Fin n)))) → Bool)
    (fun A => Finset.univ)
    (fun A w => f A (joinAssign (A : Finset (Fin n))
      (S ∩ (A : Finset (Fin n))) (cutPieceAssign S (A : Finset (Fin n)) a) w))
  rw [Fintype.piFinset_univ] at hfac
  rw [← hfac]
  rfl

/-! ### 4. Entropy additivity over the block pieces -/

/-- The local marginal with the piece named directly: `S` is replaced by `T`. -/
def localMargOn {n : ℕ} (A T : Finset (Fin n)) (f : (↥A → Bool) → ℝ) : (↥T → Bool) → ℝ :=
  fun b => ∑ z : ↥(relCompl A T) → Bool, f (joinAssign A T b z)

/-- **The local marginal has the same total mass as the local factor.** -/
lemma sum_localMargOn {n : ℕ} (A T : Finset (Fin n)) (hTA : T ⊆ A)
    (f : (↥A → Bool) → ℝ) :
    (∑ b : ↥T → Bool, localMargOn A T f b) = ∑ y : ↥A → Bool, f y := by
  classical
  unfold localMargOn
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_bijective
    (fun p : (↥T → Bool) × (↥(relCompl A T) → Bool) => joinAssign A T p.1 p.2)
    ⟨?_, ?_⟩ (fun p => f (joinAssign A T p.1 p.2)) (fun y => f y) (fun p => rfl)
  · -- injectivity
    rintro ⟨b, z⟩ ⟨b', z'⟩ h
    simp only at h
    have h1 : (fun q : ↥T => joinAssign A T b z ⟨q.1, hTA q.2⟩) =
        (fun q : ↥T => joinAssign A T b' z' ⟨q.1, hTA q.2⟩) := by rw [h]
    rw [joinAssign_restrict_left, joinAssign_restrict_left] at h1
    have h2 : (fun q : ↥(relCompl A T) => joinAssign A T b z ⟨q.1, (mem_relCompl.mp q.2).1⟩) =
        (fun q : ↥(relCompl A T) =>
          joinAssign A T b' z' ⟨q.1, (mem_relCompl.mp q.2).1⟩) := by rw [h]
    rw [joinAssign_restrict_right, joinAssign_restrict_right] at h2
    rw [h1, h2]
  · -- surjectivity
    intro y
    refine ⟨(fun q : ↥T => y ⟨q.1, hTA q.2⟩,
      fun q : ↥(relCompl A T) => y ⟨q.1, (mem_relCompl.mp q.2).1⟩), ?_⟩
    exact (eq_joinAssign hTA y).symm

/-- **The local marginal is the marginal of the piece.** -/
lemma localMarg_eq_localMargOn {n : ℕ} (S A : Finset (Fin n)) (f : (↥A → Bool) → ℝ) :
    localMarg S A f = localMargOn A (S ∩ A) f := rfl

/-- **`H_p(S) = ∑_A H_A(S ∩ A)` for a product of normalized nonnegative factors.**
This is the entropy-additivity step of P11.6: the output distribution of a circuit
whose gates stay inside the blocks of `P` factorizes over `P`
(`EffectiveComponents.effectiveComponents_factorization`), and a product of
**normalized** factors has region entropy equal to the sum of the local entropies.

The proof is `marginal_prod_factors` (the marginal itself factorizes), the
reindexing of assignments on `S` by their block pieces (`pieceEquiv`) and the
dependent-product additivity `shannonEntropy_pi_dep`. -/
theorem regionEntropy_eq_sum_localMarg {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (f : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℝ)
    (hf : ∀ A, ∑ y, f A y = 1) (S : Finset (Fin n)) :
    regionEntropy (fun x => ∏ A : ↥P, f A (restrictBits (A : Finset (Fin n)) x)) S =
      ∑ A : ↥P, shannonEntropy (localMarg S (A : Finset (Fin n)) (f A)) := by
  classical
  unfold regionEntropy
  rw [show marginal (fun x => ∏ A : ↥P, f A (restrictBits (A : Finset (Fin n)) x)) S =
      (fun a : ↥S → Bool => ∏ A : ↥P,
        localMarg S (A : Finset (Fin n)) (f A)
          (cutPieceAssign S (A : Finset (Fin n)) a)) from
    funext fun a => marginal_prod_factors hdisj hcover f S a]
  have hcomp : (fun a : ↥S → Bool => ∏ A : ↥P,
        localMarg S (A : Finset (Fin n)) (f A) (cutPieceAssign S (A : Finset (Fin n)) a)) =
      (fun a : ↥S → Bool => (fun w : ((A : ↥P) →
          ↥(S ∩ (A : Finset (Fin n))) → Bool) =>
        ∏ A : ↥P, localMarg S (A : Finset (Fin n)) (f A) (w A))
        (pieceEquiv S P hdisj hcover a)) := rfl
  rw [hcomp]
  exact (shannonEntropy_equiv (pieceEquiv S P hdisj hcover)
    (fun w : ((A : ↥P) → ↥(S ∩ (A : Finset (Fin n))) → Bool) =>
      ∏ A : ↥P, localMarg S (A : Finset (Fin n)) (f A) (w A))).trans
    (shannonEntropy_pi_dep (fun A : ↥P => localMarg S (A : Finset (Fin n)) (f A))
      (fun A => (sum_localMargOn (A : Finset (Fin n)) (S ∩ (A : Finset (Fin n)))
        Finset.inter_subset_right (f A)).trans (hf A)))

/-- **Block additivity in the `g`-form** consumed by
`deltaStar_eq_zero_of_block_additive`: there is one real number per block and per
region `T` — the entropy of the local marginal of that block on `T` — such that
`H_p(S)` is the sum of the values at `S ∩ b`. -/
theorem exists_entropy_blockAdditive {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (f : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℝ)
    (hf : ∀ A, ∑ y, f A y = 1) :
    ∃ g : Finset (Fin n) → Finset (Fin n) → ℝ, ∀ S : Finset (Fin n),
      regionEntropy (fun x => ∏ A : ↥P, f A (restrictBits (A : Finset (Fin n)) x)) S =
        ∑ b ∈ P, g b (S ∩ b) := by
  classical
  refine ⟨fun b T => if h : b ∈ P then shannonEntropy (localMargOn b T (f ⟨b, h⟩)) else 0,
    fun S => ?_⟩
  rw [regionEntropy_eq_sum_localMarg hdisj hcover f hf S]
  rw [← Finset.sum_attach (s := P)
    (f := fun b => if h : b ∈ P then shannonEntropy (localMargOn b (S ∩ b) (f ⟨b, h⟩)) else 0)]
  exact Finset.sum_congr rfl (fun A _ => by
    rw [dite_eq_left A.2]
    rfl)

/-! ### 5. The `M1` component family is a partition -/

/-- Membership in an `M1`-layout component through the label. -/
theorem mem_compM1_iff_slotM1 {W H g j : ℕ} {u : GridV W H} :
    u ∈ compM1 W H g j ↔ slotM1 u = (g, j) := by
  simp [compM1]

/-- `M1`-layout components with different labels are disjoint. -/
theorem compM1_disjoint {W H : ℕ} {v w : GridV W H} (h : slotM1 v ≠ slotM1 w) :
    Disjoint (compM1 W H (slotM1 v).1 (slotM1 v).2)
      (compM1 W H (slotM1 w).1 (slotM1 w).2) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  rw [mem_compM1_iff_slotM1] at hu hu'
  exact h (hu.symm.trans hu')

/-- Cells with the same `M1` label give the same transported component. -/
theorem compM1Idx_eq_of_slotM1_eq {W H : ℕ} {v w : GridV W H}
    (h : slotM1 v = slotM1 w) : compM1Idx v = compM1Idx w := by
  unfold compM1Idx
  rw [h]

/-- **The transported `M1` components are pairwise disjoint.** -/
theorem compM1Family_pairwiseDisjoint (W H : ℕ) :
    ∀ b ∈ compM1Family W H, ∀ b' ∈ compM1Family W H, b ≠ b' → Disjoint b b' := by
  intro b hb b' hb' hne
  rw [compM1Family, Finset.mem_image] at hb hb'
  obtain ⟨v, -, rfl⟩ := hb
  obtain ⟨w, -, rfl⟩ := hb'
  have hslot : slotM1 v ≠ slotM1 w := fun h => hne (compM1Idx_eq_of_slotM1_eq h)
  have hsd : Disjoint (compM1 W H (slotM1 v).1 (slotM1 v).2)
      (compM1 W H (slotM1 w).1 (slotM1 w).2) := compM1_disjoint hslot
  unfold compM1Idx
  rw [Finset.disjoint_left]
  intro i hi hi'
  rw [Finset.mem_image] at hi hi'
  obtain ⟨u, hu, hui⟩ := hi
  obtain ⟨u', hu', hu'i⟩ := hi'
  have huu : u = u' := (gridIdx W H).injective (hui.trans hu'i.symm)
  subst huu
  exact Finset.disjoint_left.mp hsd hu hu'

/-- **The transported `M1` components cover the register.** -/
theorem compM1Family_cover (W H : ℕ) (i : Fin (W * H)) :
    ∃ b ∈ compM1Family W H, i ∈ b := by
  refine ⟨compM1Idx (gridOf W H i), ?_, ?_⟩
  · rw [compM1Family, Finset.mem_image]
    exact ⟨gridOf W H i, Finset.mem_univ _, rfl⟩
  · rw [mem_compM1Idx]
    simp [compM1, slotM1]

/-- **The `M1` components cover the register**, as a `biUnion`. -/
theorem compM1Family_biUnion (W H : ℕ) :
    (compM1Family W H).biUnion id = Finset.univ := by
  ext i
  constructor
  · intro _; exact Finset.mem_univ i
  · intro _
    exact Finset.mem_biUnion.mpr (compM1Family_cover W H i)

/-! ### 6. `δ_*` vanishes beyond `D_max = 1` for a normalized block product -/

/-- **P11.6, block-product form for the B-family layout `G_eff = M2 ∪ M1`.**
If the output distribution is a product of **normalized** nonnegative factors over
the `M1` components, then `δ_*(l) = 0` for every `l ≥ 2` (`l > D_max = 1`). -/
theorem deltaStarGrid_eq_zero_of_normalized_blockProduct_M1 {W H : ℕ}
    (f : (A : ↥(compM1Family W H)) → (↥(A : Finset (Fin (W * H))) → Bool) → ℝ)
    (hf : ∀ A, ∑ y, f A y = 1) {l : ℕ} (hl : 1 < l) :
    deltaStarGrid (fun x => ∏ A : ↥(compM1Family W H),
      f A (restrictBits (A : Finset (Fin (W * H))) x)) l = 0 := by
  obtain ⟨g, hg⟩ := exists_entropy_blockAdditive (compM1Family_pairwiseDisjoint W H)
    (compM1Family_biUnion W H) f hf
  exact deltaStarGrid_eq_zero_of_block_additive_M1 _ g hg hl

/-! ### 7. From a normalized state to normalized factors

The factorization `EffectiveComponents.effectiveComponents_factorization` produces
local factors whose Born weights need not have total mass one individually. If the
whole state is normalized, they can be rescaled: the product of the local masses is
the total mass, so each mass is nonzero, and dividing by it normalizes the factor
without changing the product distribution. -/

/-- **Rescaling a block product to normalized local weights.** -/
theorem exists_normalized_factors {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (hprob : ∑ x : BitString n, genProb (blockProduct P φ) x = 1) :
    ∃ f : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℝ,
      (∀ A, ∑ y, f A y = 1) ∧
        ∀ x : BitString n,
          genProb (blockProduct P φ) x =
            ∏ A : ↥P, f A (restrictBits (A : Finset (Fin n)) x) := by
  classical
  set c : (A : ↥P) → ℝ := fun A => ∑ y, genProb (φ A) y with hc
  have hcprod : (∏ A : ↥P, c A) = 1 := by
    rw [← hprob]
    exact (prob_sum_blockProduct hdisj hcover φ).symm
  have hcne : ∀ A, c A ≠ 0 := by
    intro A hA
    have h0 : (∏ A : ↥P, c A) = 0 := Finset.prod_eq_zero (Finset.mem_univ A) hA
    rw [hcprod] at h0
    exact one_ne_zero h0
  refine ⟨fun A y => genProb (φ A) y / c A, ?_, ?_⟩
  · intro A
    rw [← Finset.sum_div, div_self (hcne A)]
  · intro x
    rw [genProb, normSq_blockProduct]
    rw [show (∏ A : ↥P, Complex.normSq (φ A (restrictBits (A : Finset (Fin n)) x))) =
        ∏ A : ↥P, (c A * (Complex.normSq (φ A (restrictBits (A : Finset (Fin n)) x)) / c A))
        from Finset.prod_congr rfl (fun A _ => (mul_div_cancel₀ _ (hcne A)).symm)]
    rw [Finset.prod_mul_distrib, hcprod, one_mul]
    rfl

/-- **P11.6 for a circuit whose gates stay inside the `M1` blocks.** If the output
state of such a circuit is normalized, then `δ_*(l) = 0` for every `l ≥ 2`.

The gate hypothesis `CircuitWithinBlocks C (compM1Family W H)` is the B-family
geometry: every two-qubit gate acts inside a `2 × 2` block of `G_eff = M2 ∪ M1`
(`compM1_diam_le_one`). The normalization of the output state is the one input this
repository cannot currently derive from the circuit syntax (see the module
docstring and the directory README, 阶段 2bx 未证清单). -/
theorem deltaStarGrid_eq_zero_of_circuit_M1 {W H : ℕ} (C : Circuit (W * H))
    (hgate : CircuitWithinBlocks C (compM1Family W H))
    (hprob : ∑ x : BitString (W * H),
      genProb (applyCircuit C (allZeroState (W * H))) x = 1)
    {l : ℕ} (hl : 1 < l) :
    deltaStarGrid (outputDistribution (applyCircuit C (allZeroState (W * H)))) l = 0 := by
  obtain ⟨φ, hφ, -⟩ := effectiveComponents_factorization C (compM1Family W H)
    (compM1Family_pairwiseDisjoint W H) (compM1Family_biUnion W H) hgate
  have hprob' : ∑ x : BitString (W * H), genProb (blockProduct (compM1Family W H) φ) x = 1 := by
    rw [← hφ]
    exact hprob
  obtain ⟨f, hf, hfac⟩ := exists_normalized_factors (compM1Family_pairwiseDisjoint W H)
    (compM1Family_biUnion W H) φ hprob'
  have hzero := deltaStarGrid_eq_zero_of_normalized_blockProduct_M1 f hf hl
  rw [← hzero]
  refine congrArg (fun p => deltaStarGrid p l) ?_
  funext x
  change genProb (applyCircuit C (allZeroState (W * H))) x =
    ∏ A : ↥(compM1Family W H),
      f A (restrictBits (A : Finset (Fin (W * H))) x)
  rw [hφ, hfac x]

end

end QuantumComplexityTheory.Shallow2DBoundary
