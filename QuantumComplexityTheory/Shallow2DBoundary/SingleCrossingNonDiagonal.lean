import QuantumComplexityTheory.Shallow2DBoundary.SingleCrossingFormula

/-!

# P9.135a, the compensation branch: a concrete counterexample to the naive reading

Source: the research draft §9.40.2,
proposition P9.135a / P34-5a and the "compensation branch" paragraph of P9.135b
(P34 §3.2); inventory line `P9.135a`.

`SingleCrossingFormula.lean` proves the main formula

`rank B_S = 2 ^ free(M)`

for a single crossing `CZ` layer on a matching and a **product input** `⊗_q u q`.  This
file records the companion observation of P9.135b: the formula is not a statement about
support alone.  If the state entering the crossing layer has cut matrix
`B a b = tileKernel S M hcross a b` (the *reciprocal* of the `CZ` kernel, which equals the
kernel because every entry is `±1`), then the crossing layer acts as the entrywise product
`K_M ∘ B = K_M ∘ K_M = 1`, the all-ones matrix of rank one — even though the support of
`B` is the whole rectangle and every locally supported edge is "free".

## Contents

* §1 `czKernel_mul_self` and its tile version `tileKernel_mul_self`: the one-edge kernel
  squares to `1` pointwise.
* §2 `stateOfCutMatrix`: every cut matrix is the cut matrix of some state (the repository
  `State n` is an unnormalised amplitude function, so no normalisation obstruction is
  hidden here).  `cutMatrix_stateOfCutMatrix` is the exact realisation statement.
* §3 the compensation matrix `compCutMatrix = tileMatrixFull` and the compensation state
  `compState`, with `cutMatrix_compState`, the entrywise product identity
  `cutMatrix_applyCZLayer_compState` (the cut matrix of the layer output is constantly
  `1`) and its rank `cutRank_applyCZLayer_compState = 1`.
* §4 the bookkeeping comparison: `rank (cutMatrix (compState …) S) = 2 ^ M.card` for a
  matching (`rank_cutMatrix_compState`), while `freeCount` of the full-support product
  input is `M.card` (`freeCount_const_one`), so the main formula would predict
  `2 ^ M.card ≠ 1` (`compensationBranch_not_two_pow`).
* §5 the concrete two-edge strip, where the pre-layer cut matrix has rank `4` and the
  post-layer cut matrix has rank `1`.

## Boundary

This is **not** a refutation of the main formula of `P9.135`.  That formula carries the
hypothesis that the state entering the crossing layer is a product state
`⊗_q u q`; the compensation state is deliberately *not* a product state (its cut matrix
equals the `CZ` kernel itself).  What the example shows is that "support rectangle plus a
pinned endpoint on every crossing edge" is not necessary for rank one in general: the
cancellation `K_M ∘ (1/K_M) = 1` is invisible to the support.  The state realisation of
§2 is exact for the unnormalised `State n`; if a unit-norm representative is required it
is obtained by multiplying by a nonzero scalar, which leaves every cut rank unchanged.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped Matrix

noncomputable section

variable {n : ℕ}

/-! ## 1. The `CZ` kernel squares to one -/

/-- **The one-edge `CZ` kernel squares to `1`.**  Every entry of `!![1, 1; 1, -1]` is
`±1`, so its pointwise reciprocal is itself. -/
lemma czKernel_mul_self (a b : Bool) : czKernel a b * czKernel a b = 1 := by
  unfold czKernel
  split <;> norm_num

/-- **The matching kernel squares to `1` pointwise.** -/
lemma tileKernel_mul_self (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    tileKernel S M hcross a b * tileKernel S M hcross a b = 1 := by
  unfold tileKernel
  calc (∏ i : Fin M.card,
        czKernel (a (edgeRowFin S M hcross i)) (b (edgeColFin S M hcross i))) *
      (∏ i : Fin M.card,
        czKernel (a (edgeRowFin S M hcross i)) (b (edgeColFin S M hcross i)))
      = ∏ i : Fin M.card,
          (czKernel (a (edgeRowFin S M hcross i)) (b (edgeColFin S M hcross i)) *
           czKernel (a (edgeRowFin S M hcross i)) (b (edgeColFin S M hcross i))) := by
        rw [Finset.prod_mul_distrib]
    _ = ∏ _ : Fin M.card, (1 : ℂ) :=
        Finset.prod_congr rfl (fun i _ => czKernel_mul_self _ _)
    _ = 1 := Finset.prod_const_one

/-- **The matching kernel never vanishes.** -/
lemma tileKernel_ne_zero (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    tileKernel S M hcross a b ≠ 0 := by
  unfold tileKernel
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact czKernel_ne_zero _ _

/-! ## 2. Every cut matrix is realised by a state

`State n` is an amplitude function with no normalisation condition, so a cut matrix can be
read back into a state by lifting its two arguments to restrictions of a bit string. -/

/-- The state whose cut matrix is the prescribed matrix `B`: evaluate `B` at the two
restrictions of the bit string. -/
def stateOfCutMatrix (S : Finset (Fin n))
    (B : Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ) : State n :=
  fun x => B (fun q : ↥S => x q.1) (fun q : ComplIndex S => x q.1)

/-- On a glued bit string the reconstructed state returns the original entry. -/
lemma stateOfCutMatrix_glue (S : Finset (Fin n))
    (B : Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    stateOfCutMatrix S B (glueBits S a b) = B a b := by
  unfold stateOfCutMatrix
  have ha : (fun q : ↥S => glueBits S a b q.1) = a := by
    funext q
    rw [glueBits]
    exact dite_eq_left q.2
  have hb : (fun q : ComplIndex S => glueBits S a b q.1) = b := by
    funext q
    rw [glueBits, dite_eq_right (mem_complFilter.mp q.2)]
  rw [ha, hb]

/-- **State realisation**: the cut matrix of `stateOfCutMatrix S B` is `B`. -/
lemma cutMatrix_stateOfCutMatrix (S : Finset (Fin n))
    (B : Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ) :
    cutMatrix (stateOfCutMatrix S B) S = B := by
  ext a b
  rw [cutMatrix_apply_eq]
  exact stateOfCutMatrix_glue S B a b

/-! ## 3. The compensation branch

The compensation cut matrix is the `CZ` kernel itself.  Applying the crossing layer
multiplies it entrywise by the same kernel, and `±1 · ±1 = 1`. -/

/-- The compensation cut matrix: the reciprocal of the `CZ` kernel, which is the kernel
itself because every entry is `±1`.  It is definitionally `tileMatrixFull`. -/
def compCutMatrix (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) :
    Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ :=
  fun a b => tileKernel S M hcross a b

/-- The compensation state: the state realising `compCutMatrix`. -/
def compState (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) : State n :=
  stateOfCutMatrix S (compCutMatrix S M hcross)

lemma compCutMatrix_eq_tileMatrixFull (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) :
    compCutMatrix S M hcross = tileMatrixFull S M hcross := rfl

/-- The compensation state reads back the matching kernel on glued bit strings. -/
lemma compState_glue (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    compState S M hcross (glueBits S a b) = tileKernel S M hcross a b := by
  unfold compState
  rw [stateOfCutMatrix_glue]
  rfl

/-- The cut matrix of the compensation state is the matching kernel. -/
lemma cutMatrix_compState (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) :
    cutMatrix (compState S M hcross) S = compCutMatrix S M hcross := by
  unfold compState
  exact cutMatrix_stateOfCutMatrix S _

/-- The compensation cut matrix has full support: it never vanishes entrywise. -/
lemma compCutMatrix_ne_zero (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    compCutMatrix S M hcross a b ≠ 0 :=
  tileKernel_ne_zero S M hcross a b

/-- **The compensation identity `K_M ∘ B = 1`.**  The crossing kernel times the
compensation matrix (which is the same kernel) is one, entrywise. -/
lemma tileKernel_hadamard_compCutMatrix (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    tileKernel S M hcross a b * compCutMatrix S M hcross a b = 1 :=
  tileKernel_mul_self S M hcross a b

/-- **P9.135a: the layer output is the all-ones matrix.**  The crossing `CZ` layer
multiplies the compensation matrix entrywise by the same kernel, and every entry is `±1`. -/
lemma cutMatrix_applyCZLayer_compState (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) :
    cutMatrix (applyCZLayer M (compState S M hcross)) S =
      (fun (_ : ↥S → Bool) (_ : ComplIndex S → Bool) => (1 : ℂ)) := by
  ext a b
  rw [cutMatrix_apply_eq]
  show czPhase M (glueBits S a b) * compState S M hcross (glueBits S a b) = 1
  rw [czPhase_glue S M hcross, compState_glue, tileKernel_mul_self]

/-- The all-ones cut matrix has rank one. -/
lemma rank_allOnes (S : Finset (Fin n)) :
    Matrix.rank (fun (_ : ↥S → Bool) (_ : ComplIndex S → Bool) => (1 : ℂ)) = 1 := by
  have hEq : (fun (_ : ↥S → Bool) (_ : ComplIndex S → Bool) => (1 : ℂ)) =
      Matrix.vecMulVec (fun (_ : ↥S → Bool) => (1 : ℂ))
        (fun (_ : ComplIndex S → Bool) => (1 : ℂ)) := by
    ext a b
    simp [Matrix.vecMulVec_apply]
  rw [hEq]
  refine rank_vecMulVec_eq_one _ _ ?_ ?_
  · intro h
    exact one_ne_zero (congrFun h (fun _ => false))
  · intro h
    exact one_ne_zero (congrFun h (fun _ => false))

/-- **P9.135a: the compensated cut rank is one**, with no hypothesis on the matching or on
the cut. -/
theorem cutRank_applyCZLayer_compState (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) :
    cutRank (applyCZLayer M (compState S M hcross)) S = 1 := by
  unfold cutRank
  rw [cutMatrix_applyCZLayer_compState]
  exact rank_allOnes S

/-! ## 4. The bookkeeping comparison

The compensation matrix itself is far from rank one: for a matching it has the full rank
`2 ^ M.card` (`rank_tileMatrixFull`).  The support bookkeeping of `P9.135` also sees
nothing wrong: the full-support product input has `freeCount = M.card`, so the main
formula would predict `2 ^ M.card`.  The compensated rank is nevertheless `1`. -/

/-- The pre-layer cut matrix of the compensation state has the full rank `2 ^ M.card`. -/
theorem rank_cutMatrix_compState (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (hmatch : Matching M) :
    (cutMatrix (compState S M hcross) S).rank = 2 ^ M.card := by
  rw [cutMatrix_compState, compCutMatrix_eq_tileMatrixFull]
  exact rank_tileMatrixFull S M hcross hmatch

/-- **The full-support product input has `freeCount = M.card`.**  This is the support
bookkeeping the main formula would use on a product input with no zero amplitudes. -/
lemma freeCount_const_one (M : Finset (Fin n × Fin n)) :
    freeCount (fun (_ : Fin n) (_ : Bool) => (1 : ℂ)) M = M.card := by
  unfold freeCount
  rw [Finset.filter_true_of_mem]
  intro e _
  simp [localSupp]

/-- **The main formula would predict a rank different from `1`.**  For a nonempty
crossing layer, `2 ^ freeCount = 2 ^ M.card ≠ 1`, so on this state the conclusion
`rank B_S = 2 ^ free(M)` of `P9.135` fails while the layer output has rank one. -/
theorem compensationBranch_not_two_pow (M : Finset (Fin n × Fin n)) (hM : M.Nonempty) :
    2 ^ freeCount (fun (_ : Fin n) (_ : Bool) => (1 : ℂ)) M ≠ 1 := by
  rw [freeCount_const_one]
  have hpos : 0 < M.card := Finset.card_pos.mpr hM
  have htwo : (1 : ℕ) < 2 ^ M.card := by
    calc (1 : ℕ) = 2 ^ 0 := (pow_zero 2).symm
      _ < 2 ^ M.card := Nat.pow_lt_pow_right (by norm_num) hpos
  omega

/-- **P9.135a, summary.**  On a nonempty crossing layer the compensation state gives a
cut matrix of full rank `2 ^ M.card` whose crossing-layer image has rank `1`, while the
support bookkeeping of a full-support product input still gives `freeCount = M.card` and
hence the prediction `2 ^ M.card ≠ 1`. -/
theorem compensationBranch_counterexample (S : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (hmatch : Matching M) (hM : M.Nonempty) :
    cutRank (applyCZLayer M (compState S M hcross)) S = 1 ∧
      (cutMatrix (compState S M hcross) S).rank = 2 ^ M.card ∧
      freeCount (fun (_ : Fin n) (_ : Bool) => (1 : ℂ)) M = M.card ∧
      2 ^ freeCount (fun (_ : Fin n) (_ : Bool) => (1 : ℂ)) M ≠ 1 :=
  ⟨cutRank_applyCZLayer_compState S M hcross,
    rank_cutMatrix_compState S M hcross hmatch,
    freeCount_const_one M,
    compensationBranch_not_two_pow M hM⟩

/-! ## 5. The concrete two-edge strip

On the four-qubit register with cut `twoEdgeCut = {0, 2}` and matching
`twoEdgeMatching = {(0,1), (2,3)}`, the compensation matrix has rank `4` and its image
under the crossing layer has rank `1`. -/

/-- The pre-layer compensation cut matrix on the two-edge strip has rank `4`. -/
theorem rank_compState_twoEdge :
    (cutMatrix (compState twoEdgeCut twoEdgeMatching twoEdgeMatching_cross)
      twoEdgeCut).rank = 4 := by
  rw [rank_cutMatrix_compState twoEdgeCut twoEdgeMatching twoEdgeMatching_cross
    twoEdgeMatching_matching]
  have hcard : twoEdgeMatching.card = 2 := by decide
  rw [hcard]
  norm_num

/-- The compensated cut rank on the two-edge strip is `1`. -/
theorem cutRank_applyCZLayer_compState_twoEdge :
    cutRank (applyCZLayer twoEdgeMatching
      (compState twoEdgeCut twoEdgeMatching twoEdgeMatching_cross)) twoEdgeCut = 1 :=
  cutRank_applyCZLayer_compState _ _ _

/-- The two-edge instance of the counterexample: rank `4` before the layer, rank `1`
after it, and `freeCount = 2` so the main formula would predict `4`. -/
theorem compensationBranch_twoEdge :
    (cutMatrix (compState twoEdgeCut twoEdgeMatching twoEdgeMatching_cross)
        twoEdgeCut).rank = 4 ∧
      cutRank (applyCZLayer twoEdgeMatching
        (compState twoEdgeCut twoEdgeMatching twoEdgeMatching_cross)) twoEdgeCut = 1 ∧
      freeCount (fun (_ : Fin 4) (_ : Bool) => (1 : ℂ)) twoEdgeMatching = 2 := by
  refine ⟨rank_compState_twoEdge, cutRank_applyCZLayer_compState_twoEdge, ?_⟩
  rw [freeCount_const_one]
  decide

end

end QuantumComplexityTheory.Shallow2DBoundary
