import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.StripFactor
import QuantumComplexityTheory.Shallow2DBoundary.CutInducedBlocks

/-!

# shallow-2d formalization: exact factorization over the components of `G_eff` (P11.8)

Source: the research draft §11.20.5,
proposition B2 (inventory row `P11.8`). In the source, `G_eff` is the graph of the
two-qubit edges that actually act on the prepared state, `C_1, …, C_m` are its
connected components, and the claim is

`U = ⨂_c U_c`, `|ψ⟩ = ⨂_c |ψ_c⟩`, `p = ⨂_c p_c`.

This file formalizes the **block-partition form** of that statement and deliberately
does **not** construct the quotient of the register by the connected components.
The combinatorial content of "the state factorizes over the components" is that a
circuit whose every gate lies inside a single block of a partition of the register
acts blockwise; connectivity is then only *one* way of producing such a partition,
namely the finest partition for which the hypothesis holds (in the source, the
connected components of `G_eff`; any coarsening of it also satisfies the
hypothesis, see `CircuitWithinBlocks.coarsen`).

The abstraction is the following. Fix a finite family `P : Finset (Finset (Fin n))`
that is pairwise disjoint and covers the register, and assume

`hgate : ∀ g ∈ C.flatten, ∃ A ∈ P, gateSupport g ⊆ A`

— every gate of the circuit lies inside one block. Then:

* `blockProduct_action_factorizes` : the circuit sends every block product state to
  a block product state for the same family, `C · blockProduct P φ₀ =
  blockProduct P φ`. This is the state-level content of `U = ⨂_c U_c` read on
  product inputs;
* `exists_blockProduct_of_circuit` : the all-zero state is a block product state
  (`blockState_allZero`, `StripFactor.lean`), so `applyCircuit C |0…0⟩ =
  blockProduct P φ`;
* `effectiveComponents_factorization` : the inventory statement, with
  `|ψ⟩ = ⨂_c |ψ_c⟩` and the Born distribution factorizing pointwise,
  `p(x) = ∏_c p_c(x|_{C_c})`;
* `prob_sum_blockProduct` / `sum_prob_effectiveComponents` : the stronger
  distribution-level form `p = ⨂_c p_c`, i.e. the total mass of `p` is the product
  of the total masses of the local distributions. This uses the bijection between
  bit strings and one local assignment per block
  (`exists_bitString_of_blockAssign`, `eq_of_blockAssign_eq` of
  `CutInducedBlocks.lean`);
* `marginalMass_effectiveComponents` : the marginal on **any** cut `S` factorizes
  over the blocks, `p_S = ⨂_c p_{S ∩ C_c}`, by `marginalMass_blockProduct`;
* `CircuitWithinBlocks.coarsen` : the gate-block hypothesis is monotone under
  coarsening a partition. Hence if `P` satisfies `hgate`, so does every coarser
  partition; the connected components of `G_eff` are the finest instance, and this
  file never needs the quotient.

Not claimed here (see the directory `README.md`, "未证清单"):

* the operator identity `U = ⨂_c U_c` on the whole `2^n`-dimensional space (only
  its action on block product states is proved, and the local operators are not
  explicitly constructed);
* the entropy-side corollary of the source, `I_p(A : C | B) = 0` for `A`, `C` in
  different components, which needs additivity of entropy under tensor products
  (`Entropy.lean` records that this is not available);
* the construction of the connected components themselves (equivalence classes,
  quotient family `Finset (Finset (Fin n))` of the register, and the proof that
  `gateSupport g` lies in one class) — the block family is an input here;
* any statement about the brickwork geometry of `G_eff` (`EffectiveGraph.lean`) or
  about `δ_*`; nothing in this file identifies `P` with the components of a
  particular graph.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### Born weights

The repository already uses `Complex.normSq` for the squared modulus of an
amplitude (`Basic.normSq`, `CutInducedBlocks.normSq_blockProduct`). `genProb` is the
same weight at a single basis string, written for an arbitrary amplitude function
so that it applies both to a state on the full register and to a local factor on a
block.
-/

/-- The **Born weight** of the outcome `a` for the pure amplitude function `ψ`:
`‖ψ a‖²`. For `ψ : State n` this is the probability of the basis string `a`; for a
local factor `σ` on a block it is the weight of the local assignment `a`. -/
def genProb {α : Type*} (ψ : α → ℂ) (a : α) : ℝ := Complex.normSq (ψ a)

/-- The Born weight is nonnegative. -/
lemma genProb_nonneg {α : Type*} (ψ : α → ℂ) (a : α) : 0 ≤ genProb ψ a :=
  Complex.normSq_nonneg (ψ a)

/-- The Born weight is zero exactly on the zero amplitudes. -/
lemma genProb_eq_zero_iff {α : Type*} (ψ : α → ℂ) (a : α) : genProb ψ a = 0 ↔ ψ a = 0 :=
  Complex.normSq_eq_zero

/-- The Born weight written through the modulus. -/
lemma genProb_apply {α : Type*} (ψ : α → ℂ) (a : α) :
    genProb ψ a = ‖ψ a‖ ^ 2 := Complex.normSq_eq_norm_sq _

/-! ### Circuits whose gates lie in the blocks of a partition

`Circuit n = List (Layer n)` is a list of lists of gates, and `List.flatten` reads
it as a flat list of gates. The hypothesis below is exactly the one used in the
task: every gate of the circuit is supported in a single block.
-/

/-- **Every gate of `C` lies in a block of `P`.** This is the hypothesis `hgate` of
P11.8 in block-partition form; `gateSupport g ⊆ A` is definitionally
`GateWithin A g`. -/
def CircuitWithinBlocks {n : ℕ} (C : Circuit n) (P : Finset (Finset (Fin n))) : Prop :=
  ∀ g ∈ C.flatten, ∃ A ∈ P, gateSupport g ⊆ A

/-- The flat-list hypothesis is the same as the layer-wise hypothesis used by
`StripFactor.exists_blockProduct_applyCircuit`. -/
lemma circuitWithinBlocks_iff {n : ℕ} (C : List (List (Gate n)))
    (P : Finset (Finset (Fin n))) :
    CircuitWithinBlocks C P ↔
      ∀ L : List (Gate n), L ∈ C → ∀ g : Gate n, g ∈ L →
        ∃ A : ↥P, GateWithin (A : Finset (Fin n)) g := by
  constructor
  · intro h L hL g hg
    obtain ⟨A, hA, hsupp⟩ := h g (List.mem_flatten.mpr ⟨L, hL, hg⟩)
    exact ⟨⟨A, hA⟩, hsupp⟩
  · intro h g hg
    obtain ⟨L, hL, hgL⟩ := List.mem_flatten.mp hg
    obtain ⟨A, hsupp⟩ := h L hL g hgL
    exact ⟨(A : Finset (Fin n)), A.2, hsupp⟩

/-- **Coarsening keeps the gate-block hypothesis.** If every block of `P` sits
inside a block of `Q`, then a circuit whose gates lie in blocks of `P` also has all
its gates inside blocks of `Q`.

This is the formal content of "connected components are only one special case":
the hypothesis is a property of a partition, and it is inherited by every coarser
partition. In the source the components of `G_eff` are the finest partition with
this property; that identification, and the quotient family of components, are
**not** formalized here — the block family is an input. -/
theorem CircuitWithinBlocks.coarsen {n : ℕ} {C : Circuit n}
    {P Q : Finset (Finset (Fin n))}
    (hP : CircuitWithinBlocks C P)
    (hcoarse : ∀ A ∈ P, ∃ B ∈ Q, A ⊆ B) :
    CircuitWithinBlocks C Q := by
  intro g hg
  obtain ⟨A, hA, hsupp⟩ := hP g hg
  obtain ⟨B, hB, hAB⟩ := hcoarse A hA
  exact ⟨B, hB, hsupp.trans hAB⟩

/-! ### The action on block product states (`U = ⨂_c U_c` on product inputs)

`exists_blockProduct_applyCircuit` states that a circuit with gates inside the
blocks of `P` maps any block product state to another block product state with the
same block family. This is the state-level reading of `U = ⨂_c U_c`: no factor
mixes two blocks. The local factors `φ_c` are produced existentially; the local
operators themselves are not constructed.
-/

/-- **The circuit acts blockwise on block product states.** Applied to
`blockProduct P φ₀`, the circuit produces `blockProduct P φ` for some `φ`. -/
theorem blockProduct_action_factorizes {n : ℕ} {C : Circuit n}
    {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hgate : CircuitWithinBlocks C P)
    (φ₀ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ) :
    ∃ φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ,
      applyCircuit C (blockProduct P φ₀) = blockProduct P φ :=
  exists_blockProduct_applyCircuit hdisj φ₀ C
    ((circuitWithinBlocks_iff C P).mp hgate)

/-- **The all-zero state factorizes over the blocks.** A circuit whose gates each
lie in a block of the pairwise disjoint covering family `P` prepares a block
product state from `|0…0⟩`. Covering is used only to write `|0…0⟩` as a block
product state (`blockState_allZero`). -/
theorem exists_blockProduct_of_circuit {n : ℕ} (C : Circuit n)
    {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (hgate : CircuitWithinBlocks C P) :
    ∃ φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ,
      applyCircuit C (allZeroState n) = blockProduct P φ := by
  obtain ⟨φ, hφ⟩ := blockProduct_action_factorizes hdisj hgate
    (fun A : ↥P => allZeroFactor (A : Finset (Fin n)))
  exact ⟨φ, by rw [blockState_allZero hcover, hφ]⟩

/-! ### P11.8: the factorization theorem -/

/-- **P11.8 (B2), block-partition form: exact factorization over the effective
components.**

Let `P` be a pairwise disjoint family of blocks covering the register and let every
gate of the circuit `C` lie inside a block of `P`. Then the state prepared from
`|0…0⟩` is a block product state `⨂_c |ψ_c⟩`, and the Born distribution of the
output factorizes over the blocks:

`p(x) = ∏_c p_c(x|_{C_c})`.

The family `P` is an input; nothing here constructs the connected components of
`G_eff`. In the source those components are the finest partition for which the
gate hypothesis holds (`CircuitWithinBlocks.coarsen` records that coarsenings stay
valid), but the quotient construction is not formalized in this file. -/
theorem effectiveComponents_factorization {n : ℕ} (C : Circuit n)
    (P : Finset (Finset (Fin n)))
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (hgate : CircuitWithinBlocks C P) :
    ∃ φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ,
      applyCircuit C (allZeroState n) = blockProduct P φ ∧
        ∀ x : BitString n,
          genProb (applyCircuit C (allZeroState n)) x =
            ∏ A : ↥P,
              genProb (φ A) (restrictBits (A : Finset (Fin n)) x) := by
  obtain ⟨φ, hφ⟩ := exists_blockProduct_of_circuit C hdisj hcover hgate
  refine ⟨φ, hφ, fun x => ?_⟩
  rw [hφ, genProb, normSq_blockProduct]
  rfl

/-! ### `p = ⨂_c p_c` as an identity of distributions

The pointwise factorization above is the statement that the output distribution is
the product distribution of the local ones. The next theorem records the
distribution-level consequence: the total mass is multiplicative, so normalizing
the local distributions (when the total mass is nonzero) gives a product
probability distribution. -/

/-- **The total mass of a block product state is the product of the local masses.**
The proof reindexes the sum over bit strings by the tuple of block restrictions,
which is a bijection by `eq_of_blockAssign_eq` (injectivity, using the cover) and
`exists_bitString_of_blockAssign` (surjectivity, using disjointness), then applies
`Finset.prod_univ_sum`. -/
theorem prob_sum_blockProduct {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ) :
    (∑ x : BitString n, genProb (blockProduct P φ) x) =
      ∏ A : ↥P,
        ∑ y : (↥(A : Finset (Fin n)) → Bool), genProb (φ A) y := by
  classical
  have hpt : ∀ x : BitString n,
      genProb (blockProduct P φ) x =
        ∏ A : ↥P,
          genProb (φ A) (restrictBits (A : Finset (Fin n)) x) := by
    intro x
    rw [genProb, normSq_blockProduct]
    rfl
  simp only [hpt]
  -- reindex the bit strings by their tuple of block restrictions
  have hreindex :
      (∑ x : BitString n,
          ∏ A : ↥P, genProb (φ A) (restrictBits (A : Finset (Fin n)) x)) =
        ∑ w : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool),
          ∏ A : ↥P, genProb (φ A) (w A) := by
    refine Fintype.sum_bijective
      (fun x : BitString n => fun A : ↥P => restrictBits (A : Finset (Fin n)) x)
      ?_ (fun x => ∏ A : ↥P, genProb (φ A) (restrictBits (A : Finset (Fin n)) x))
      (fun w => ∏ A : ↥P, genProb (φ A) (w A)) (fun x => rfl)
    constructor
    · intro x x' h
      exact eq_of_blockAssign_eq hcover (fun A => congrFun h A)
    · intro w
      obtain ⟨x, hx⟩ := exists_bitString_of_blockAssign hdisj w
      exact ⟨x, funext hx⟩
  rw [hreindex]
  -- the sum over all tuples of local assignments of a product is the product of sums
  have hstep :
      (∑ w : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool),
          ∏ A : ↥P, genProb (φ A) (w A)) =
        ∑ w ∈ Fintype.piFinset
            (fun A : ↥P => (Finset.univ : Finset (↥(A : Finset (Fin n)) → Bool))),
          ∏ A : ↥P, genProb (φ A) (w A) := by
    rw [Fintype.piFinset_univ]
  rw [hstep, ← Finset.prod_univ_sum
    (fun A : ↥P => (Finset.univ : Finset (↥(A : Finset (Fin n)) → Bool)))
    (fun A y => genProb (φ A) y)]

/-- **P11.8, distribution form: the output mass factorizes over the blocks.** -/
theorem sum_prob_effectiveComponents {n : ℕ} (C : Circuit n)
    (P : Finset (Finset (Fin n)))
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (hgate : CircuitWithinBlocks C P) :
    ∃ φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ,
      applyCircuit C (allZeroState n) = blockProduct P φ ∧
        (∑ x : BitString n, genProb (applyCircuit C (allZeroState n)) x) =
          ∏ A : ↥P,
            ∑ y : (↥(A : Finset (Fin n)) → Bool), genProb (φ A) y := by
  obtain ⟨φ, hφ⟩ := exists_blockProduct_of_circuit C hdisj hcover hgate
  exact ⟨φ, hφ, by rw [hφ, prob_sum_blockProduct hdisj hcover φ]⟩

/-! ### `p_S = ⨂_c p_{S ∩ C_c}` for an arbitrary cut `S`

`CutInducedBlocks.marginalMass_blockProduct` factorizes the marginal mass of a
block product state on any cut. Composing it with the state factorization above
gives the marginal form of P11.8: the distribution of any sub-region `S`
factorizes over the intersections `S ∩ C_c`. -/

/-- **The marginal mass of the prepared state factorizes over the blocks.**
`marginalMass (applyCircuit C |0…0⟩) S a = ∏_c marginalMassOn C_c (φ_c) (S ∩ C_c)
a|_{S ∩ C_c}`. -/
theorem marginalMass_effectiveComponents {n : ℕ} (C : Circuit n)
    (P : Finset (Finset (Fin n)))
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (hgate : CircuitWithinBlocks C P)
    (S : Finset (Fin n)) (a : ↥S → Bool) :
    ∃ φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ,
      applyCircuit C (allZeroState n) = blockProduct P φ ∧
        marginalMass (applyCircuit C (allZeroState n)) S a =
          ∏ A : ↥P,
            marginalMassOn (A : Finset (Fin n)) (φ A)
              (S ∩ (A : Finset (Fin n))) Finset.inter_subset_right
              (cutPieceAssign S (A : Finset (Fin n)) a) := by
  obtain ⟨φ, hφ⟩ := exists_blockProduct_of_circuit C hdisj hcover hgate
  exact ⟨φ, hφ, by rw [hφ, marginalMass_blockProduct hdisj hcover φ a]⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
