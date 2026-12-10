import QuantumComplexityTheory.Shallow2DBoundary.PauliSupport
import QuantumComplexityTheory.Shallow2DBoundary.StabilizerProductSubgroup
import QuantumComplexityTheory.Shallow2DBoundary.StabilizerCorrWitness
import QuantumComplexityTheory.Shallow2DBoundary.TensorWitness
import QuantumComplexityTheory.Shallow2DBoundary.GraphState

set_option autoImplicit false

/-!

# shallow-2d formalization: the minimum weight over `G ∖ 𝔄𝔅` and its upper bound on `t_×`

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`) and continues `PauliSupport.lean`
(`pauliSupport`, `pauliWeight`), `StabilizerProductSubgroup.lean` (`InAB`, the product
`𝔄𝔅` of the two one-sided stabilizer groups), `StabilizerCorrWitness.lean`
(`corrPair_of_not_inAB`) and `TensorWitness.lean` (`tx`, `tx_le_of_corrPair`).

It supplies the **upper-bound half** of the finite-minimum form of `P31-6`:

> `t_×(S) ≤ min { wt(g) : g ∈ G ∖ 𝔄𝔅 }`.

Concretely:

* §1 the type of Pauli strings is finite (`instFintypePauliString`) and has decidable
  equality (`instDecidableEqPauliStringFromEquiv`), which is what lets us talk about a `Finset` of
  Pauli strings at all;
* §2 `abWeightSet G S`: the set of stabilizer elements outside `𝔄𝔅`,
  `{g : InStabilizerGroup G g ∧ ¬ InAB G S g}`, as a `Finset (PauliString n)`;
* §3 `tx_le_pauliWeight_of_not_inAB`: every such element gives the upper bound
  `t_×(S) ≤ wt(g)`.  The proof feeds `corrPair_of_not_inAB` into `tx_le_of_corrPair`
  and identifies `|A| + |B|` with `|pauliSupport g| = wt(g)` for
  `A = pauliSupport g ∩ S`, `B = pauliSupport g ∩ Sᶜ`;
* §4 `abWeightValues` and `minABWeight`: the weight set
  `{wt(g) : g ∈ G ∖ 𝔄𝔅}` and its minimum, with value `⊤` when the set is empty;
* §5 `tx_le_minABWeight`: the minimum weight over `G ∖ 𝔄𝔅` is an upper bound for
  `t_×(S)`, together with the auxiliary facts that the minimum is attained and that it
  is monotone with respect to membership in `abWeightSet`;
* §6 sanity checks: for the two trivial cuts `S = univ` and `S = ∅` every stabilizer
  element already lies in `𝔄𝔅`, so `abWeightSet` is empty and `minABWeight` is `⊤`.

**Boundary.**  This is the **upper-bound direction only**.  It does **not** prove the
reverse inequality `t_×(S) ≥ min { wt(g) : g ∈ G ∖ 𝔄𝔅 }`, does **not** prove the
equality of `P31-6`, does **not** prove that a correlated pair comes from a stabilizer
element, and does **not** claim any of `P9.116`, `P9.117`, `P9.118`, `P9.141`.
Nothing here is a mathematical acceptance of the research question.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. Finiteness and decidable equality of Pauli strings -/

/-- **The type of Pauli strings is a pair of finsets**, by reading off the `X` part and
the `Z` part. -/
def pauliStringEquivProd {n : ℕ} :
    PauliString n ≃ Finset (Fin n) × Finset (Fin n) where
  toFun P := (P.xset, P.zset)
  invFun p := ⟨p.1, p.2⟩
  left_inv P := by obtain ⟨x, z⟩ := P; rfl
  right_inv p := by obtain ⟨x, z⟩ := p; rfl

/-- **Pauli strings on `n` qubits form a finite type**, transported from the finite type
of pairs of finsets.  This is what makes `Finset.univ` available on `PauliString n`. -/
instance instFintypePauliString {n : ℕ} : Fintype (PauliString n) :=
  Fintype.ofEquiv _ pauliStringEquivProd.symm

/-- **Pauli strings have decidable equality**, again transported from pairs of finsets. -/
instance instDecidableEqPauliStringFromEquiv {n : ℕ} : DecidableEq (PauliString n) :=
  fun P Q => decidable_of_iff (pauliStringEquivProd P = pauliStringEquivProd Q)
    pauliStringEquivProd.injective.eq_iff

/-- The equivalence reads off the `X` part and the `Z` part as a pair of finsets. -/
@[simp] theorem pauliStringEquivProd_apply {n : ℕ} (P : PauliString n) :
    pauliStringEquivProd P = (P.xset, P.zset) := rfl

/-! ## 2. The set `G ∖ 𝔄𝔅` of stabilizer elements outside `𝔄𝔅` -/

/-- **The stabilizer elements outside `𝔄𝔅`**: all Pauli strings that belong to the
stabilizer group up to phase and are **not** a product of a stabilizer element supported
inside `S` and one supported inside `Sᶜ`.  This is the `Finset` form of the set
`G ∖ 𝔄𝔅` over which the finite minimum of `P31-6` ranges.

The set is finite because `PauliString n` is (`instFintypePauliString`), so no separate
finiteness of the stabilizer group is needed. -/
def abWeightSet {n : ℕ} (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Finset (PauliString n) := by
  classical
  exact Finset.univ.filter (fun P => InStabilizerGroup G P ∧ ¬ InAB G S P)

/-- Membership in `abWeightSet` unfolds to stabilizer membership plus exclusion from
`𝔄𝔅`. -/
@[simp] theorem mem_abWeightSet {n : ℕ} {G : Finset (Fin n × Fin n)}
    {S : Finset (Fin n)} {P : PauliString n} :
    P ∈ abWeightSet G S ↔ InStabilizerGroup G P ∧ ¬ InAB G S P := by
  classical
  simp only [abWeightSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **An empty candidate set.**  If every stabilizer element already lies in `𝔄𝔅`, then
the set of weights to minimise over is empty. -/
theorem abWeightSet_eq_empty_of_forall_inAB {n : ℕ} {G : Finset (Fin n × Fin n)}
    {S : Finset (Fin n)} (h : ∀ P : PauliString n, InStabilizerGroup G P → InAB G S P) :
    abWeightSet G S = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  exact (mem_abWeightSet.mp hP).2 (h P (mem_abWeightSet.mp hP).1)

/-! ## 3. Every element outside `𝔄𝔅` bounds `t_×` by its weight -/

/-- The complement of the empty set is the whole register, in the `complFinset` form used
by the cuts of this development. -/
@[simp] theorem complFinset_empty {n : ℕ} :
    complFinset (∅ : Finset (Fin n)) = Finset.univ := by
  ext i
  simp [complFinset]

/-- **The two halves of the support split its weight.**  For
`A = pauliSupport g ∩ S` and `B = pauliSupport g ∩ Sᶜ` one has
`|A| + |B| = |pauliSupport g|`, i.e. the sizes of the two pieces add up to the weight of
`g`. -/
theorem card_inter_add_card_inter_complFinset {n : ℕ} {g : PauliString n}
    {S : Finset (Fin n)} :
    (pauliSupport g ∩ S).card + (pauliSupport g ∩ complFinset S).card
      = pauliWeight g := by
  have hsplit : pauliSupport g ∩ complFinset S = pauliSupport g \ S := by
    ext i
    simp [complFinset]
  rw [pauliWeight_eq_card_support, hsplit, Finset.card_inter_add_card_sdiff]

/-- **A stabilizer element outside `𝔄𝔅` gives the upper bound `t_× ≤ wt(g)`.**

The proof obtains the correlated pair
`A = pauliSupport g ∩ S`, `B = pauliSupport g ∩ Sᶜ` from `corrPair_of_not_inAB`, reads
`t_×(S) ≤ |A| + |B|` off `tx_le_of_corrPair`, and uses
`card_inter_add_card_inter_complFinset` to identify `|A| + |B|` with the weight. -/
theorem tx_le_pauliWeight_of_not_inAB {n : ℕ} {G : Finset (Fin n × Fin n)}
    {S : Finset (Fin n)} {g : PauliString n}
    (hsimple : ∀ i, IsSimpleGraphAt G i)
    (hg : InStabilizerGroup G g) (hnot : ¬ InAB G S g) :
    tx (graphState G) S ≤ (pauliWeight g : WithTop ℕ) := by
  have hcorr : CorrPair (graphState G) S
      (pauliSupport g ∩ S) (pauliSupport g ∩ complFinset S) :=
    corrPair_of_not_inAB hsimple hg hnot
  refine le_trans (tx_le_of_corrPair hcorr) (WithTop.coe_le_coe.mpr ?_)
  exact (card_inter_add_card_inter_complFinset (g := g) (S := S)).le

/-! ## 4. The minimum weight over `G ∖ 𝔄𝔅` -/

/-- **The set of weights of the stabilizer elements outside `𝔄𝔅`**, i.e. the finite set
`{wt(g) : g ∈ G ∖ 𝔄𝔅}` over which the minimum of `P31-6` ranges. -/
def abWeightValues {n : ℕ} (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Finset ℕ :=
  (abWeightSet G S).image pauliWeight

/-- The weight set is the image of `abWeightSet` under `pauliWeight`. -/
@[simp] theorem abWeightValues_apply {n : ℕ} (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) :
    abWeightValues G S = (abWeightSet G S).image pauliWeight := rfl

/-- **The minimum weight over `G ∖ 𝔄𝔅`**, with value `⊤` (i.e. `∞`) when the set is
empty.  This is the right-hand side of the finite-minimum form of `P31-6`. -/
def minABWeight {n : ℕ} (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    WithTop ℕ :=
  if h : (abWeightValues G S).Nonempty then ((abWeightValues G S).min' h : WithTop ℕ)
  else ⊤

/-- The weight set is nonempty exactly when `abWeightSet` is. -/
theorem abWeightValues_nonempty_iff {n : ℕ} (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) : (abWeightValues G S).Nonempty ↔ (abWeightSet G S).Nonempty := by
  rw [abWeightValues]
  exact Finset.image_nonempty

/-- **`minABWeight` is `⊤` on an empty candidate set.** -/
theorem minABWeight_eq_top_of_empty {n : ℕ} {G : Finset (Fin n × Fin n)}
    {S : Finset (Fin n)} (h : ¬ (abWeightSet G S).Nonempty) : minABWeight G S = ⊤ := by
  unfold minABWeight
  split_ifs with h'
  · exact absurd ((abWeightValues_nonempty_iff G S).mp h') h
  · rfl

/-- **`minABWeight` is finite on a nonempty candidate set.** -/
theorem minABWeight_ne_top_of_nonempty {n : ℕ} {G : Finset (Fin n × Fin n)}
    {S : Finset (Fin n)} (h : (abWeightSet G S).Nonempty) : minABWeight G S ≠ ⊤ := by
  unfold minABWeight
  split_ifs with h'
  · exact WithTop.coe_ne_top
  · exact absurd ((abWeightValues_nonempty_iff G S).mpr h) h'

/-- **`minABWeight` is attained.**  A nonempty candidate set has an element whose weight
is exactly the minimum. -/
theorem exists_mem_abWeightSet_pauliWeight_eq_minABWeight {n : ℕ}
    {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    (h : (abWeightSet G S).Nonempty) :
    ∃ g ∈ abWeightSet G S, minABWeight G S = (pauliWeight g : WithTop ℕ) := by
  unfold minABWeight
  split_ifs with h'
  · obtain ⟨g, hg, hgw⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (abWeightValues G S) h')
    exact ⟨g, hg, by rw [hgw]⟩
  · exact absurd ((abWeightValues_nonempty_iff G S).mpr h) h'

/-- **The minimum is a lower bound on the weights of the candidate set.**  This is the
`Finset.min'_le` form of minimality, stated for elements of `abWeightSet`. -/
theorem minABWeight_le_pauliWeight_of_mem {n : ℕ} {G : Finset (Fin n × Fin n)}
    {S : Finset (Fin n)} {g : PauliString n} (h : (abWeightSet G S).Nonempty)
    (hg : g ∈ abWeightSet G S) :
    minABWeight G S ≤ (pauliWeight g : WithTop ℕ) := by
  unfold minABWeight
  split_ifs with h'
  · refine WithTop.coe_le_coe.mpr (Finset.min'_le _ _ ?_)
    exact Finset.mem_image.mpr ⟨g, hg, rfl⟩
  · exact absurd ((abWeightValues_nonempty_iff G S).mpr h) h'

/-! ## 5. The upper bound `t_× ≤ minABWeight` -/

/-- **The minimum weight over `G ∖ 𝔄𝔅` is an upper bound for `t_×(S)`.**

Every element `g` of `abWeightSet` satisfies `t_×(S) ≤ wt(g)`
(`tx_le_pauliWeight_of_not_inAB`), and the minimum weight is one of these `wt(g)`, so the
minimum is still an upper bound.  This is the "`≤`" half of `P31-6` (the finite-minimum
form); the reverse inequality is not proved here. -/
theorem tx_le_minABWeight {n : ℕ} {G : Finset (Fin n × Fin n)}
    {S : Finset (Fin n)}
    (hsimple : ∀ i, IsSimpleGraphAt G i)
    (hne : (abWeightSet G S).Nonempty) :
    tx (graphState G) S ≤ minABWeight G S := by
  obtain ⟨g, hg, hmin⟩ := exists_mem_abWeightSet_pauliWeight_eq_minABWeight hne
  rw [hmin]
  have hmem := mem_abWeightSet.mp hg
  exact tx_le_pauliWeight_of_not_inAB hsimple hmem.1 hmem.2

/-- **The finite form of the upper bound**: `t_×(S)` is at most the weight of any
candidate, and `minABWeight` is the least such weight. -/
theorem tx_le_pauliWeight_of_mem_abWeightSet {n : ℕ} {G : Finset (Fin n × Fin n)}
    {S : Finset (Fin n)} {g : PauliString n}
    (hsimple : ∀ i, IsSimpleGraphAt G i) (hg : g ∈ abWeightSet G S) :
    tx (graphState G) S ≤ (pauliWeight g : WithTop ℕ) := by
  have hmem := mem_abWeightSet.mp hg
  exact tx_le_pauliWeight_of_not_inAB hsimple hmem.1 hmem.2

/-! ## 6. The two trivial cuts: `S = univ` and `S = ∅` -/

/-- **The whole-register cut has no candidate.**  Every stabilizer element is supported
inside `univ`, hence lies in `𝔄𝔅` through its left factor. -/
@[simp] theorem abWeightSet_univ {n : ℕ} (G : Finset (Fin n × Fin n)) :
    abWeightSet G (Finset.univ : Finset (Fin n)) = ∅ := by
  refine abWeightSet_eq_empty_of_forall_inAB ?_
  intro P hP
  exact InAB.of_left ⟨hP, Finset.subset_univ _⟩

/-- **The empty-region cut has no candidate.**  Every stabilizer element is supported
inside `univ = (∅ : Finset (Fin n))ᶜ`, hence lies in `𝔄𝔅` through its right factor. -/
@[simp] theorem abWeightSet_empty {n : ℕ} (G : Finset (Fin n × Fin n)) :
    abWeightSet G (∅ : Finset (Fin n)) = ∅ := by
  refine abWeightSet_eq_empty_of_forall_inAB ?_
  intro P hP
  refine InAB.of_right ?_
  rw [complFinset_empty]
  exact ⟨hP, Finset.subset_univ _⟩

/-- **The whole-register cut has minimum weight `⊤`**, matching the fact that a
whole-register cut is rank one and `t_×(S) = ⊤` there. -/
@[simp] theorem minABWeight_univ {n : ℕ} (G : Finset (Fin n × Fin n)) :
    minABWeight G (Finset.univ : Finset (Fin n)) = ⊤ :=
  minABWeight_eq_top_of_empty (by rw [abWeightSet_univ]; exact Finset.not_nonempty_empty)

/-- **The empty-region cut has minimum weight `⊤`**, again matching the rank-one case
`t_×(S) = ⊤`. -/
@[simp] theorem minABWeight_empty {n : ℕ} (G : Finset (Fin n × Fin n)) :
    minABWeight G (∅ : Finset (Fin n)) = ⊤ :=
  minABWeight_eq_top_of_empty (by rw [abWeightSet_empty]; exact Finset.not_nonempty_empty)

end

end QuantumComplexityTheory.Shallow2DBoundary
