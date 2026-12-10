import QuantumComplexityTheory.Shallow2DBoundary.CPhaseLayer

/-!

# shallow-2d formalization: a mixed `CZ`/`CPhase` layer of proposition P4.1

Source: the research draft §4.1,
proposition P4.1, inventory line `P4.1`.

`C1Sufficient.lean` proves the `CZ` layer (`applyCZLayer`) and `CPhaseLayer.lean`
proves the per-edge-angle `CPhase` layer (`applyCPhaseLayerE`). Both are layers of
the **same** diagonal edge gate up to the value of the phase:
`CZ` is the phase `-1`, `CPhase θ` is the phase `e^{iθ}`. This file isolates that
common gate

* `applyEdgePhase i j p ψ`: multiply the amplitude of every basis string with
  `x i = true ∧ x j = true` by `p`, and leave the rest unchanged;

and proves P4.1 for a layer whose phases may differ from edge to edge and may mix
`CZ` with `CPhase`:

* `p = 1` is the identity gate (`applyEdgePhase_one`), and `CZ`/`CPhase` are the
  instances `p = -1` / `p = e^{iθ}` (`applyEdgePhase_neg_one`,
  `applyEdgePhase_exp`);
* a `Z`-pure endpoint turns the gate into a local phase on one factor
  (`applyEdgePhase_tensorState_of_zPureAt`, `..._left`), so a product state stays
  a product state (`exists_tensorState_applyEdgePhase`,
  `isRankOneCut_applyEdgePhase`);
* a **mixed layer** `MixedLayer n = Finset (Fin n × Fin n × ℂ)` (edge plus
  phase) is handled by induction over the edge set
  (`exists_tensorState_applyMixedLayer`, `isRankOneCut_mixedLayer`).

The layer statement requires every phase to be nonzero (`hp`), which is met by
`p = 1`, `p = -1` and `p = e^{iθ}` (`hp_mixedLayer_ofCZLayer`,
`hp_mixedLayer_ofCPhaseLayerE`). The per-edge hypothesis of P4.1 is stated as
`e.2.2 = 1 ∨ (Z`-pure at one endpoint`)`, i.e. "trivial phase or `Z`-pure end".

Nothing here asserts T3.1 in full: the input is a product state `tensorState φL φR`
on the natural cut `leftBits m n`, every layer edge is oriented left-to-right, and
only a single crossing layer is handled. See `README.md` for the boundary.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. The diagonal edge phase gate -/

/-- **The diagonal edge phase**: multiply the `|11⟩` component of the edge `(i,j)`
by the complex phase `p`, and leave every other component unchanged. `p = -1` is
`CZ` and `p = e^{iθ}` is `CPhase θ`. -/
def applyEdgePhase {n : ℕ} (i j : Fin n) (p : ℂ) (ψ : State n) : State n :=
  fun x => if x i = true ∧ x j = true then p * ψ x else ψ x

/-- **Phase one is the identity gate.** -/
lemma applyEdgePhase_one {n : ℕ} (i j : Fin n) (ψ : State n) :
    applyEdgePhase i j 1 ψ = ψ := by
  funext x
  unfold applyEdgePhase
  by_cases h : x i = true ∧ x j = true
  · rw [ite_eq_left h, one_mul]
  · rw [ite_eq_right h]

/-- **`CZ` is the edge phase `p = -1`.** -/
lemma applyEdgePhase_neg_one {n : ℕ} (i j : Fin n) (ψ : State n) :
    applyEdgePhase i j (-1) ψ = applyCZ i j ψ := by
  funext x
  unfold applyEdgePhase applyCZ
  by_cases h : x i = true ∧ x j = true
  · rw [ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h]

/-- **`CPhase θ` is the edge phase `p = e^{iθ}`.** -/
lemma applyEdgePhase_exp {n : ℕ} (i j : Fin n) (θ : ℝ) (ψ : State n) :
    applyEdgePhase i j (Complex.exp ((θ : ℂ) * Complex.I)) ψ =
      applyCPhase i j θ ψ := rfl

/-! ## 2. Local factors at a `Z`-pure endpoint -/

/-- The left local factor after an edge phase `p` whose right endpoint is pinned
to `b`. -/
def edgePhaseLeftFactor {m : ℕ} (φL : State m) (iL : Fin m) (p : ℂ)
    (b : Bool) : State m :=
  fun a => if a iL = true ∧ b = true then p * φL a else φL a

/-- The right local factor after an edge phase `p` whose left endpoint is pinned
to `b`. -/
def edgePhaseRightFactor {n : ℕ} (φR : State n) (jR : Fin n) (p : ℂ)
    (b : Bool) : State n :=
  fun c => if c jR = true ∧ b = true then p * φR c else φR c

lemma edgePhaseLeftFactor_ne_zero {m : ℕ} (φL : State m) (iL : Fin m) (p : ℂ)
    (b : Bool) (hp : p ≠ 0) (h : φL ≠ 0) : edgePhaseLeftFactor φL iL p b ≠ 0 := by
  intro hz
  apply h
  funext a
  have ha := congrFun hz a
  change φL a = 0
  simp only [edgePhaseLeftFactor, Pi.zero_apply] at ha
  by_cases hc : a iL = true ∧ b = true
  · rw [ite_eq_left hc] at ha
    exact (mul_eq_zero.mp ha).resolve_left hp
  · rw [ite_eq_right hc] at ha
    exact ha

lemma edgePhaseRightFactor_ne_zero {n : ℕ} (φR : State n) (jR : Fin n) (p : ℂ)
    (b : Bool) (hp : p ≠ 0) (h : φR ≠ 0) : edgePhaseRightFactor φR jR p b ≠ 0 := by
  intro hz
  apply h
  funext a
  have ha := congrFun hz a
  change φR a = 0
  simp only [edgePhaseRightFactor, Pi.zero_apply] at ha
  by_cases hc : a jR = true ∧ b = true
  · rw [ite_eq_left hc] at ha
    exact (mul_eq_zero.mp ha).resolve_left hp
  · rw [ite_eq_right hc] at ha
    exact ha

/-- The two-block amplitude after an edge phase `p` whose right endpoint is
pinned to `b`, written as "local phase on the left factor times the original
amplitude". -/
lemma tensorState_edgePhaseLeftFactor_eq {m n : ℕ} (φL : State m) (φR : State n)
    (iL : Fin m) (p : ℂ) (b : Bool) (x : BitString (m + n)) :
    tensorState (edgePhaseLeftFactor φL iL p b) φR x =
      (if x (Fin.castAdd n iL) = true ∧ b = true then p else 1) *
        tensorState φL φR x := by
  unfold tensorState edgePhaseLeftFactor leftPart rightPart
  by_cases hc : x (Fin.castAdd n iL) = true ∧ b = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    ring
  · rw [ite_eq_right hc, ite_eq_right hc]
    simp

/-- The mirror statement for the right factor. -/
lemma tensorState_edgePhaseRightFactor_eq {m n : ℕ} (φL : State m) (φR : State n)
    (jR : Fin n) (p : ℂ) (b : Bool) (x : BitString (m + n)) :
    tensorState φL (edgePhaseRightFactor φR jR p b) x =
      (if x (Fin.natAdd m jR) = true ∧ b = true then p else 1) *
        tensorState φL φR x := by
  unfold tensorState edgePhaseRightFactor leftPart rightPart
  by_cases hc : x (Fin.natAdd m jR) = true ∧ b = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    ring
  · rw [ite_eq_right hc, ite_eq_right hc]
    simp

/-- `Z`-purity transfers to `tensorState (edgePhaseLeftFactor φL iL p b) φR`. -/
lemma isZPureAt_tensorState_edgePhaseLeftFactor {m n : ℕ} {φL : State m}
    {φR : State n} {iL : Fin m} {p : ℂ} {b : Bool} {v : Fin (m + n)}
    (h : IsZPureAt (tensorState φL φR) v) :
    IsZPureAt (tensorState (edgePhaseLeftFactor φL iL p b) φR) v := by
  obtain ⟨b0, hb0⟩ := h
  refine ⟨b0, fun x hx => ?_⟩
  rw [tensorState_edgePhaseLeftFactor_eq, hb0 x hx, mul_zero]

/-- `Z`-purity transfers to `tensorState φL (edgePhaseRightFactor φR jR p b)`. -/
lemma isZPureAt_tensorState_edgePhaseRightFactor {m n : ℕ} {φL : State m}
    {φR : State n} {jR : Fin n} {p : ℂ} {b : Bool} {v : Fin (m + n)}
    (h : IsZPureAt (tensorState φL φR) v) :
    IsZPureAt (tensorState φL (edgePhaseRightFactor φR jR p b)) v := by
  obtain ⟨b0, hb0⟩ := h
  refine ⟨b0, fun x hx => ?_⟩
  rw [tensorState_edgePhaseRightFactor_eq, hb0 x hx, mul_zero]

/-- **A `Z`-pure right endpoint makes the edge phase local on the left factor.** -/
lemma applyEdgePhase_tensorState_of_zPureAt {m n : ℕ} (φL : State m)
    (φR : State n) (iL : Fin m) (jR : Fin n) (p : ℂ) {b : Bool}
    (hb : ∀ x : BitString (m + n), x (Fin.natAdd m jR) ≠ b →
      tensorState φL φR x = 0) :
    applyEdgePhase (Fin.castAdd n iL) (Fin.natAdd m jR) p (tensorState φL φR) =
      tensorState (edgePhaseLeftFactor φL iL p b) φR := by
  funext x
  unfold applyEdgePhase tensorState edgePhaseLeftFactor leftPart rightPart
  by_cases hxj : x (Fin.natAdd m jR) = b
  · rw [← hxj]
    by_cases h : x (Fin.castAdd n iL) = true ∧ x (Fin.natAdd m jR) = true
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h]
  · have hzero : φL (fun i => x (Fin.castAdd n i)) *
        φR (fun j => x (Fin.natAdd m j)) = 0 := hb x hxj
    have hR : (if x (Fin.castAdd n iL) = true ∧ b = true then
          p * φL (fun i => x (Fin.castAdd n i))
        else φL (fun i => x (Fin.castAdd n i))) *
        φR (fun j => x (Fin.natAdd m j)) = 0 := by
      by_cases hc : x (Fin.castAdd n iL) = true ∧ b = true
      · rw [ite_eq_left hc, mul_assoc, hzero, mul_zero]
      · rw [ite_eq_right hc]
        exact hzero
    rw [hR]
    by_cases h : x (Fin.castAdd n iL) = true ∧ x (Fin.natAdd m jR) = true
    · rw [ite_eq_left h, hzero, mul_zero]
    · rw [ite_eq_right h]
      exact hzero

/-- **A `Z`-pure left endpoint makes the edge phase local on the right factor.** -/
lemma applyEdgePhase_tensorState_of_zPureAt_left {m n : ℕ} (φL : State m)
    (φR : State n) (iL : Fin m) (jR : Fin n) (p : ℂ) {b : Bool}
    (hb : ∀ x : BitString (m + n), x (Fin.castAdd n iL) ≠ b →
      tensorState φL φR x = 0) :
    applyEdgePhase (Fin.castAdd n iL) (Fin.natAdd m jR) p (tensorState φL φR) =
      tensorState φL (edgePhaseRightFactor φR jR p b) := by
  funext x
  unfold applyEdgePhase tensorState edgePhaseRightFactor leftPart rightPart
  by_cases hxi : x (Fin.castAdd n iL) = b
  · rw [← hxi]
    by_cases h : x (Fin.castAdd n iL) = true ∧ x (Fin.natAdd m jR) = true
    · rw [ite_eq_left h,
        ite_eq_left (show x (Fin.natAdd m jR) = true ∧ x (Fin.castAdd n iL) = true
          from ⟨h.2, h.1⟩)]
      ring
    · rw [ite_eq_right h,
        ite_eq_right (show ¬(x (Fin.natAdd m jR) = true ∧ x (Fin.castAdd n iL) = true)
          from fun hc => h ⟨hc.2, hc.1⟩)]
  · have hzero : φL (fun i => x (Fin.castAdd n i)) *
        φR (fun j => x (Fin.natAdd m j)) = 0 := hb x hxi
    have hR : φL (fun i => x (Fin.castAdd n i)) *
        (if x (Fin.natAdd m jR) = true ∧ b = true then
          p * φR (fun j => x (Fin.natAdd m j))
        else φR (fun j => x (Fin.natAdd m j))) = 0 := by
      by_cases hc : x (Fin.natAdd m jR) = true ∧ b = true
      · rw [ite_eq_left hc,
          show φL (fun i => x (Fin.castAdd n i)) *
              (p * φR (fun j => x (Fin.natAdd m j))) =
            p * (φL (fun i => x (Fin.castAdd n i)) *
              φR (fun j => x (Fin.natAdd m j))) by ring,
          hzero, mul_zero]
      · rw [ite_eq_right hc]
        exact hzero
    rw [hR]
    by_cases h : x (Fin.castAdd n iL) = true ∧ x (Fin.natAdd m jR) = true
    · rw [ite_eq_left h, hzero, mul_zero]
    · rw [ite_eq_right h]
      exact hzero

/-! ## 3. A product state after one edge -/

/-- **A product state stays a product after one edge phase**, when either the
phase is trivial (`p = 1`) or one endpoint is `Z`-pure. -/
theorem exists_tensorState_applyEdgePhase {m n : ℕ} (φL : State m)
    (φR : State n) (iL : Fin m) (jR : Fin n) (p : ℂ)
    (h : p = 1 ∨
      IsZPureAt (tensorState φL φR) (Fin.castAdd n iL) ∨
        IsZPureAt (tensorState φL φR) (Fin.natAdd m jR))
    (hL : φL ≠ 0) (hR : φR ≠ 0) (hp : p ≠ 0) :
    ∃ φL' : State m, ∃ φR' : State n,
      φL' ≠ 0 ∧ φR' ≠ 0 ∧
        applyEdgePhase (Fin.castAdd n iL) (Fin.natAdd m jR) p
            (tensorState φL φR) = tensorState φL' φR' := by
  rcases h with rfl | hpure | hpure
  · exact ⟨φL, φR, hL, hR, applyEdgePhase_one _ _ _⟩
  · obtain ⟨b, hb⟩ := hpure
    exact ⟨φL, edgePhaseRightFactor φR jR p b, hL,
      edgePhaseRightFactor_ne_zero φR jR p b hp hR,
      applyEdgePhase_tensorState_of_zPureAt_left φL φR iL jR p hb⟩
  · obtain ⟨b, hb⟩ := hpure
    exact ⟨edgePhaseLeftFactor φL iL p b, φR,
      edgePhaseLeftFactor_ne_zero φL iL p b hp hL, hR,
      applyEdgePhase_tensorState_of_zPureAt φL φR iL jR p hb⟩

/-- The rank-one form of `exists_tensorState_applyEdgePhase`. -/
theorem isRankOneCut_applyEdgePhase {m n : ℕ} (φL : State m) (φR : State n)
    (iL : Fin m) (jR : Fin n) (p : ℂ)
    (h : p = 1 ∨
      IsZPureAt (tensorState φL φR) (Fin.castAdd n iL) ∨
        IsZPureAt (tensorState φL φR) (Fin.natAdd m jR))
    (hL : φL ≠ 0) (hR : φR ≠ 0) (hp : p ≠ 0) :
    IsRankOneCut
      (applyEdgePhase (Fin.castAdd n iL) (Fin.natAdd m jR) p
        (tensorState φL φR)) (leftBits m n) := by
  obtain ⟨φL', φR', hL', hR', heq⟩ :=
    exists_tensorState_applyEdgePhase φL φR iL jR p h hL hR hp
  rw [heq]
  exact isRankOneCut_tensorState φL' φR' hL' hR'

/-! ## 4. The mixed layer -/

/-- A **mixed layer**: a finite set of crossing edges, each with its own complex
phase. Instances: `CZ` (`p = -1`), `CPhase θ` (`p = e^{iθ}`), and the identity
(`p = 1`). -/
abbrev MixedLayer (n : ℕ) := Finset (Fin n × Fin n × ℂ)

/-- The diagonal phase of a mixed layer at the basis string `x`. -/
def mixedLayerPhase {n : ℕ} (L : MixedLayer n) (x : BitString n) : ℂ :=
  ∏ e ∈ L, (if x e.1 = true ∧ x e.2.1 = true then e.2.2 else 1)

/-- Apply a mixed layer: multiply each basis amplitude by the product of the
phases of the edges whose both endpoints are `true`. -/
def applyMixedLayer {n : ℕ} (L : MixedLayer n) (ψ : State n) : State n :=
  fun x => mixedLayerPhase L x * ψ x

lemma applyMixedLayer_empty {n : ℕ} (ψ : State n) :
    applyMixedLayer (∅ : MixedLayer n) ψ = ψ := by
  funext x
  simp [applyMixedLayer, mixedLayerPhase]

/-- **Inserting an edge** multiplies by that one edge phase first: the layer on
`insert e L` equals the layer on `L` applied after the gate `applyEdgePhase e.2.2
e.1 e.2.1`. -/
lemma applyMixedLayer_insert {n : ℕ} (L : MixedLayer n)
    (e : Fin n × Fin n × ℂ) (he : e ∉ L) (ψ : State n) :
    applyMixedLayer (insert e L) ψ =
      applyMixedLayer L (applyEdgePhase e.1 e.2.1 e.2.2 ψ) := by
  funext x
  unfold applyMixedLayer mixedLayerPhase applyEdgePhase
  rw [Finset.prod_insert he]
  by_cases h : x e.1 = true ∧ x e.2.1 = true
  · rw [ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h, one_mul]

/-- **P4.1 for a mixed `CZ`/`CPhase` layer.** If every edge of the layer crosses
the cut left-to-right, every phase is nonzero, and every edge either has phase
one or has at least one `Z`-pure endpoint at the input, then the layer output is
again a tensor product across the cut. -/
theorem exists_tensorState_applyMixedLayer {m n : ℕ}
    (L : MixedLayer (m + n)) (φL : State m) (φR : State n)
    (hcross : ∀ e ∈ L, e.1 ∈ leftBits m n ∧ e.2.1 ∉ leftBits m n)
    (hp : ∀ e ∈ L, e.2.2 ≠ 0)
    (hZ : ∀ e ∈ L,
      e.2.2 = 1 ∨
        IsZPureAt (tensorState φL φR) e.1 ∨
          IsZPureAt (tensorState φL φR) e.2.1)
    (hL : φL ≠ 0) (hR : φR ≠ 0) :
    ∃ φL' : State m, ∃ φR' : State n,
      φL' ≠ 0 ∧ φR' ≠ 0 ∧
        applyMixedLayer L (tensorState φL φR) = tensorState φL' φR' := by
  classical
  induction L using Finset.induction_on generalizing φL φR with
  | empty => exact ⟨φL, φR, hL, hR, applyMixedLayer_empty _⟩
  | insert e L he ih =>
      obtain ⟨i, j, p⟩ := e
      obtain ⟨hi, hj⟩ := hcross (i, j, p) (Finset.mem_insert_self _ L)
      obtain ⟨iL, rfl⟩ := exists_castAdd_of_mem_leftBits hi
      obtain ⟨jR, rfl⟩ := exists_natAdd_of_not_mem_leftBits hj
      have hcross' : ∀ f ∈ L, f.1 ∈ leftBits m n ∧ f.2.1 ∉ leftBits m n :=
        fun f hf => hcross f (Finset.mem_insert_of_mem hf)
      have hp' : ∀ f ∈ L, f.2.2 ≠ 0 :=
        fun f hf => hp f (Finset.mem_insert_of_mem hf)
      have hpE : p ≠ 0 := hp _ (Finset.mem_insert_self _ L)
      have hZe :
          p = 1 ∨
            IsZPureAt (tensorState φL φR) (Fin.castAdd n iL) ∨
              IsZPureAt (tensorState φL φR) (Fin.natAdd m jR) :=
        hZ (Fin.castAdd n iL, Fin.natAdd m jR, p) (Finset.mem_insert_self _ L)
      rw [applyMixedLayer_insert L (Fin.castAdd n iL, Fin.natAdd m jR, p) he]
      rcases hZe with hone | hpure | hpure
      · rw [hone, applyEdgePhase_one]
        exact ih φL φR hcross' hp'
          (fun f hf => hZ f (Finset.mem_insert_of_mem hf)) hL hR
      · obtain ⟨b, hb⟩ := hpure
        rw [applyEdgePhase_tensorState_of_zPureAt_left φL φR iL jR p hb]
        have hZ' : ∀ f ∈ L,
            f.2.2 = 1 ∨
              IsZPureAt (tensorState φL (edgePhaseRightFactor φR jR p b)) f.1 ∨
                IsZPureAt (tensorState φL (edgePhaseRightFactor φR jR p b)) f.2.1 := by
          intro f hf
          rcases hZ f (Finset.mem_insert_of_mem hf) with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (isZPureAt_tensorState_edgePhaseRightFactor h))
          · exact Or.inr (Or.inr (isZPureAt_tensorState_edgePhaseRightFactor h))
        exact ih φL (edgePhaseRightFactor φR jR p b) hcross' hp' hZ' hL
          (edgePhaseRightFactor_ne_zero φR jR p b hpE hR)
      · obtain ⟨b, hb⟩ := hpure
        rw [applyEdgePhase_tensorState_of_zPureAt φL φR iL jR p hb]
        have hZ' : ∀ f ∈ L,
            f.2.2 = 1 ∨
              IsZPureAt (tensorState (edgePhaseLeftFactor φL iL p b) φR) f.1 ∨
                IsZPureAt (tensorState (edgePhaseLeftFactor φL iL p b) φR) f.2.1 := by
          intro f hf
          rcases hZ f (Finset.mem_insert_of_mem hf) with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (isZPureAt_tensorState_edgePhaseLeftFactor h))
          · exact Or.inr (Or.inr (isZPureAt_tensorState_edgePhaseLeftFactor h))
        exact ih (edgePhaseLeftFactor φL iL p b) φR hcross' hp' hZ'
          (edgePhaseLeftFactor_ne_zero φL iL p b hpE hL) hR

/-- **P4.1 for a mixed `CZ`/`CPhase` layer, rank-one form.** -/
theorem isRankOneCut_mixedLayer {m n : ℕ}
    (L : MixedLayer (m + n)) (φL : State m) (φR : State n)
    (hcross : ∀ e ∈ L, e.1 ∈ leftBits m n ∧ e.2.1 ∉ leftBits m n)
    (hp : ∀ e ∈ L, e.2.2 ≠ 0)
    (hZ : ∀ e ∈ L,
      e.2.2 = 1 ∨
        IsZPureAt (tensorState φL φR) e.1 ∨
          IsZPureAt (tensorState φL φR) e.2.1)
    (hL : φL ≠ 0) (hR : φR ≠ 0) :
    IsRankOneCut (applyMixedLayer L (tensorState φL φR)) (leftBits m n) := by
  obtain ⟨φL', φR', hL', hR', heq⟩ :=
    exists_tensorState_applyMixedLayer L φL φR hcross hp hZ hL hR
  rw [heq]
  exact isRankOneCut_tensorState φL' φR' hL' hR'

/-! ## 5. `CZ` and `CPhase` layers as mixed layers -/

/-- A `CZ` layer as a mixed layer: every edge carries the phase `-1`. -/
def mixedLayerOfCZ {n : ℕ} (M : Finset (Fin n × Fin n)) : MixedLayer n :=
  M.image (fun e => (e.1, e.2, (-1 : ℂ)))

/-- A per-edge-angle `CPhase` layer as a mixed layer: the edge carries `e^{iθ_e}`. -/
def mixedLayerOfCPhase {n : ℕ} (M : Finset (Fin n × Fin n))
    (θ : Fin n × Fin n → ℝ) : MixedLayer n :=
  M.image (fun e => (e.1, e.2, Complex.exp ((θ e : ℂ) * Complex.I)))

lemma mixedLayerOfCZ_phase_injOn {n : ℕ} (M : Finset (Fin n × Fin n)) :
    Set.InjOn (fun e : Fin n × Fin n => (e.1, e.2, (-1 : ℂ))) M := by
  intro a _ b _ h
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [Prod.mk.injEq] at h
  rw [h.1, h.2.1]

lemma mixedLayerOfCPhase_phase_injOn {n : ℕ} (M : Finset (Fin n × Fin n))
    (θ : Fin n × Fin n → ℝ) :
    Set.InjOn (fun e : Fin n × Fin n =>
      (e.1, e.2, Complex.exp ((θ e : ℂ) * Complex.I))) M := by
  intro a _ b _ h
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [Prod.mk.injEq] at h
  rw [h.1, h.2.1]

/-- **The `CZ` layer is the mixed layer with phases `-1`.** -/
lemma applyMixedLayer_mixedLayerOfCZ {n : ℕ}
    (M : Finset (Fin n × Fin n)) (ψ : State n) :
    applyMixedLayer (mixedLayerOfCZ M) ψ = applyCZLayer M ψ := by
  funext x
  unfold applyMixedLayer mixedLayerPhase mixedLayerOfCZ applyCZLayer czPhase
  rw [Finset.prod_image (mixedLayerOfCZ_phase_injOn M)]

/-- **The per-edge-angle `CPhase` layer is the mixed layer with phases
`e^{iθ_e}`.** -/
lemma applyMixedLayer_mixedLayerOfCPhase {n : ℕ}
    (M : Finset (Fin n × Fin n)) (θ : Fin n × Fin n → ℝ) (ψ : State n) :
    applyMixedLayer (mixedLayerOfCPhase M θ) ψ = applyCPhaseLayerE M θ ψ := by
  funext x
  unfold applyMixedLayer mixedLayerPhase mixedLayerOfCPhase applyCPhaseLayerE
    applyDiagonalLayer cphaseLayerPhaseE
  rw [Finset.prod_image (mixedLayerOfCPhase_phase_injOn M θ)]

/-- The phases of `mixedLayerOfCZ M` are nonzero. -/
lemma mixedLayerOfCZ_phase_ne_zero {n : ℕ} (M : Finset (Fin n × Fin n)) :
    ∀ e ∈ mixedLayerOfCZ M, e.2.2 ≠ 0 := by
  intro e he
  obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
  norm_num

/-- The phases of `mixedLayerOfCPhase M θ` are nonzero. -/
lemma mixedLayerOfCPhase_phase_ne_zero {n : ℕ}
    (M : Finset (Fin n × Fin n)) (θ : Fin n × Fin n → ℝ) :
    ∀ e ∈ mixedLayerOfCPhase M θ, e.2.2 ≠ 0 := by
  intro e he
  obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
  exact Complex.exp_ne_zero _

/-- **C1 sufficiency for a whole `CZ` layer, as an instance of the mixed layer.**
This re-derives `isRankOneCut_applyCZLayer` from `isRankOneCut_mixedLayer`. -/
theorem isRankOneCut_applyCZLayer_via_mixedLayer {m n : ℕ}
    (M : Finset (Fin (m + n) × Fin (m + n))) (φL : State m) (φR : State n)
    (hcross : ∀ e ∈ M, e.1 ∈ leftBits m n ∧ e.2 ∉ leftBits m n)
    (hZ : ∀ e ∈ M,
      IsZPureAt (tensorState φL φR) e.1 ∨
        IsZPureAt (tensorState φL φR) e.2)
    (hL : φL ≠ 0) (hR : φR ≠ 0) :
    IsRankOneCut (applyCZLayer M (tensorState φL φR)) (leftBits m n) := by
  rw [← applyMixedLayer_mixedLayerOfCZ]
  refine isRankOneCut_mixedLayer (mixedLayerOfCZ M) φL φR ?_ ?_ ?_ hL hR
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    exact hcross e' he'
  · exact mixedLayerOfCZ_phase_ne_zero M
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    rcases hZ e' he' with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- **P4.1 for a whole `CPhase` layer, as an instance of the mixed layer.** This
re-derives `isRankOneCut_applyCPhaseLayerE` from `isRankOneCut_mixedLayer`. -/
theorem isRankOneCut_applyCPhaseLayerE_via_mixedLayer {m n : ℕ}
    (M : Finset (Fin (m + n) × Fin (m + n)))
    (θ : Fin (m + n) × Fin (m + n) → ℝ)
    (φL : State m) (φR : State n)
    (hcross : ∀ e ∈ M, e.1 ∈ leftBits m n ∧ e.2 ∉ leftBits m n)
    (hZ : ∀ e ∈ M,
      IsTrivialCPhaseAngle (θ e) ∨
        IsZPureAt (tensorState φL φR) e.1 ∨
          IsZPureAt (tensorState φL φR) e.2)
    (hL : φL ≠ 0) (hR : φR ≠ 0) :
    IsRankOneCut (applyCPhaseLayerE M θ (tensorState φL φR))
      (leftBits m n) := by
  rw [← applyMixedLayer_mixedLayerOfCPhase]
  refine isRankOneCut_mixedLayer (mixedLayerOfCPhase M θ) φL φR ?_ ?_ ?_ hL hR
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    exact hcross e' he'
  · exact mixedLayerOfCPhase_phase_ne_zero M θ
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    rcases hZ e' he' with h | h | h
    · exact Or.inl (exp_mul_I_eq_one_of_isTrivialCPhaseAngle h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-! ## 6. Consistency checks -/

/-- The one-bit `|1⟩` factor (a copy of `C1Sufficient.pinnedOne`). -/
def mixedPinnedOne : State 1 := fun b => if b 0 = true then 1 else 0

lemma mixedPinnedOne_ne_zero : mixedPinnedOne ≠ 0 := by
  intro h
  have := congrFun h (fun _ => true)
  simp [mixedPinnedOne] at this

lemma mixedPinnedOne_zPure :
    IsZPureAt
      (tensorState (fun _ : BitString 1 => (1 : ℂ)) mixedPinnedOne)
      (Fin.natAdd 1 0) := by
  refine ⟨true, fun x hx => ?_⟩
  unfold tensorState leftPart rightPart mixedPinnedOne
  rw [ite_eq_right (by simpa using hx)]
  ring

/-- A mixed layer with a `CZ` edge (`p = -1`) and a `CPhase π/2` edge
(`p = i`) on the same cut keeps the cut rank one, because both edges share the
`Z`-pure right endpoint. -/
example :
    IsRankOneCut
      (applyMixedLayer
        ({((0 : Fin 2), 1, (-1 : ℂ)), ((0 : Fin 2), 1, Complex.I)} :
          MixedLayer 2)
        (tensorState (fun _ : BitString 1 => (1 : ℂ)) mixedPinnedOne))
      (leftBits 1 1) := by
  refine isRankOneCut_mixedLayer _ _ _ ?_ ?_ ?_ constOne_ne_zero mixedPinnedOne_ne_zero
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;>
      exact ⟨by rw [mem_leftBits]; decide, by rw [mem_leftBits]; decide⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · norm_num
    · exact Complex.I_ne_zero
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact Or.inr (Or.inr mixedPinnedOne_zPure)

/-- The identity phase `p = 1` edge keeps the cut rank one. -/
example :
    IsRankOneCut
      (applyMixedLayer ({((0 : Fin 2), 1, (1 : ℂ))} : MixedLayer 2)
        (tensorState (fun _ : BitString 1 => (1 : ℂ)) mixedPinnedOne))
      (leftBits 1 1) := by
  have hid : applyMixedLayer ({((0 : Fin 2), 1, (1 : ℂ))} : MixedLayer 2)
      (tensorState (fun _ : BitString 1 => (1 : ℂ)) mixedPinnedOne) =
      tensorState (fun _ : BitString 1 => (1 : ℂ)) mixedPinnedOne := by
    rw [show ({((0 : Fin 2), 1, (1 : ℂ))} : MixedLayer 2) =
      insert ((0 : Fin 2), 1, (1 : ℂ)) ∅ from rfl]
    rw [applyMixedLayer_insert _ _ (by simp), applyEdgePhase_one, applyMixedLayer_empty]
  rw [hid]
  exact isRankOneCut_tensorState _ _ constOne_ne_zero mixedPinnedOne_ne_zero

end

end QuantumComplexityTheory.Shallow2DBoundary
