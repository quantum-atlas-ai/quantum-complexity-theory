/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ValtLayers
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The zero set of a nonzero polynomial has Lebesgue measure zero

Mathlib has no lemma saying that the zero set of a nonzero polynomial in several real variables has
Lebesgue measure zero.  This module proves it, by induction on the number of variables and Fubini's
theorem for the last variable.

* `inNone Q` reads `Q : MvPolynomial (Option ι) ℂ` as a polynomial in the variable `none`, with
  coefficients in `MvPolynomial ι ℂ`.  Along a line `t ↦ Option.rec t y` the evaluation of `Q` is the
  evaluation of a univariate polynomial (`eval_map_inNone`), and `inNone` does not kill a nonzero `Q`
  (`inNone_ne_zero`, by `MvPolynomial.funext`).
* **Step `ι → Option ι`** (`volume_zeroLocus_option`).  Fix a nonzero coefficient `c` of `inNone Q`.  By the
  induction hypothesis the set `N` of parameter points where `c` vanishes has measure zero.  Outside `N`,
  the line polynomial is nonzero, so it has finitely many real roots and its root set has measure zero.
  Fubini's theorem (`Measure.prod_apply`, after `Measure.pi_map_piOptionEquivProd`) writes the measure of
  the zero set as the integral over `y` of the measure of the root set on the line through `y`; the
  integrand vanishes almost everywhere, so the measure is zero.
* `Fin 0 → ℝ` is a single point and the zero set is empty (`volume_zeroLocus_fin_zero`); `Fin (d + 1)` is
  `Option (Fin d)` up to a measure-preserving change of coordinates (`volume_zeroLocus_fin_succ`).

Consequences for the line `P9.81` / `P38-3`: the rank-one parameter set of a polynomial matrix family that
takes a value of rank at least two somewhere has measure zero (`volume_rankOneSet_eq_zero`,
`rankOne_complete`); the core over a finite set of non-degenerate cuts has measure zero
(`volume_core_eq_zero`), which is the "`Z` has measure zero" of the source; and for the `V_alt` brickwork
circuit `volume_valt_core_eq_zero`.

A first attempt proved instead that the zero set is *countable*, via the identity theorem for analytic
functions.  That statement is false in two or more variables (the zero set of `y` is a line), and the
identity theorem in Mathlib that would have given it is for functions of one variable only; the attempt
was discarded.  Nothing of it is left here.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.PolynomialZeroMeasure

open scoped BigOperators
open MeasureTheory MvPolynomial
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.RankOneMeasureZero
open QuantumComplexityTheory.Shallow2DBoundary.GenericPromiseAlgorithm
open QuantumComplexityTheory.Shallow2DBoundary.GenericPointDecision
open QuantumComplexityTheory.Shallow2DBoundary.BrickworkSpecializes
open QuantumComplexityTheory.Shallow2DBoundary.ValtLayers

noncomputable section

variable {m a b : ℕ}

/-! ### Continuity of the evaluation -/

/-- The embedding of `ℝ` into `ℂ` is continuous. -/
lemma continuous_ofReal : Continuous (fun r : ℝ => (r : ℂ)) := by
  fun_prop

/-- Evaluating a polynomial at real parameters is continuous. -/
lemma continuous_evalAt' {ι : Type*} (Q : MvPolynomial ι ℂ) :
    Continuous (fun z : ι → ℝ => MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) Q) := by
  have hcast : Continuous (fun r : ℝ => (r : ℂ)) := continuous_ofReal
  have h1 : Continuous (fun x : ι → ℂ => MvPolynomial.eval x Q) := MvPolynomial.continuous_eval Q
  have h2 : Continuous (fun z : ι → ℝ => (fun i => ((z i : ℝ) : ℂ) : ι → ℂ)) :=
    continuous_pi fun i => hcast.comp (continuous_apply i)
  exact h1.comp h2

/-- The zero set of a polynomial is closed. -/
lemma isClosed_zeroLocus {ι : Type*} (Q : MvPolynomial ι ℂ) :
    IsClosed {z : ι → ℝ | MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) Q = 0} :=
  IsClosed.preimage (continuous_evalAt' Q) isClosed_singleton

/-! ### Reading a polynomial as a polynomial in the variable `none` -/

section Option

variable {ι : Type*}

/-- The variable `none` becomes the indeterminate, every other variable a constant. -/
def inNoneG (ι : Type*) : Option ι → Polynomial (MvPolynomial ι ℂ) :=
  Option.rec Polynomial.X (fun j : ι => Polynomial.C (MvPolynomial.X j))

/-- `Q` as a polynomial in the variable `none`, with coefficients in `MvPolynomial ι ℂ`. -/
def inNone (ι : Type*) : MvPolynomial (Option ι) ℂ →+* Polynomial (MvPolynomial ι ℂ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ)) (inNoneG ι)

/-- **Along a line**, the evaluation of `Q` is the evaluation of a univariate polynomial. -/
lemma eval_map_inNone (y : ι → ℂ) (t : ℂ) (Q : MvPolynomial (Option ι) ℂ) :
    Polynomial.eval t (Polynomial.map (MvPolynomial.eval y) (inNone ι Q)) =
      MvPolynomial.eval (Option.rec t y) Q := by
  have h1 : (inNone ι) Q = MvPolynomial.eval₂ (Polynomial.C.comp (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ))
      (inNoneG ι) Q :=
    congrFun (MvPolynomial.coe_eval₂Hom _ _) Q
  have hfun : (fun i => (Polynomial.eval₂RingHom (MvPolynomial.eval y) t) (inNoneG ι i)) =
      Option.rec t y := by
    funext i
    cases i with
    | none => simp [inNoneG]
    | some j => simp [inNoneG]
  have h2 : (Polynomial.eval₂RingHom (MvPolynomial.eval y) t).comp
      (Polynomial.C.comp (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ)) = RingHom.id ℂ :=
    RingHom.ext fun r => by simp
  rw [Polynomial.eval_map]
  show (Polynomial.eval₂RingHom (MvPolynomial.eval y) t) (inNone ι Q) = _
  rw [h1, MvPolynomial.hom_eval₂, h2, hfun]
  exact MvPolynomial.eval₂_id Q

/-- The inverse reading: the indeterminate becomes the variable `none`, and the constants are read
through `rename some`. -/
def outNone (ι : Type*) : Polynomial (MvPolynomial ι ℂ) →+* MvPolynomial (Option ι) ℂ :=
  Polynomial.eval₂RingHom
    (↑(MvPolynomial.rename (R := ℂ) (Option.some : ι → Option ι)) :
      MvPolynomial ι ℂ →+* MvPolynomial (Option ι) ℂ) (MvPolynomial.X none)

/-- `outNone` is a left inverse of `inNone`: the two ring homs `outNone ∘ inNone` and the identity agree
on constants and on every variable. -/
lemma outNone_inNone (Q : MvPolynomial (Option ι) ℂ) : outNone ι (inNone ι Q) = Q := by
  have hcomp : (outNone ι).comp (inNone ι) = RingHom.id (MvPolynomial (Option ι) ℂ) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      simp [inNone, outNone]
    · intro i
      cases i with
      | none => simp [inNone, outNone, inNoneG]
      | some j => simp [inNone, outNone, inNoneG]
  have := congrArg (fun h => h Q) hcomp
  rwa [RingHom.comp_apply, RingHom.id_apply] at this

/-- Reading `Q` as a polynomial in the variable `none` is injective, so it does not kill a nonzero
polynomial. -/
lemma inNone_injective : Function.Injective (inNone ι) :=
  Function.LeftInverse.injective (outNone_inNone (ι := ι))

/-- Reading `Q` as a polynomial in the variable `none` does not kill a nonzero polynomial. -/
lemma inNone_ne_zero {Q : MvPolynomial (Option ι) ℂ} (hQ : Q ≠ 0) : inNone ι Q ≠ 0 :=
  (inNone_injective (ι := ι)).ne hQ

/-- **Induction step**: the measure-zero statement for `ι` gives it for `Option ι`. -/
theorem volume_zeroLocus_option [Fintype ι]
    (IH : ∀ Q : MvPolynomial ι ℂ, Q ≠ 0 → volume {y : ι → ℝ | MvPolynomial.eval (fun i => (y i : ℂ)) Q = 0} = 0)
    {Q : MvPolynomial (Option ι) ℂ} (hQ : Q ≠ 0) :
    volume {z : Option ι → ℝ | MvPolynomial.eval (fun i => (z i : ℂ)) Q = 0} = 0 := by
  classical
  -- a nonzero coefficient of `inNone Q`
  have hR : inNone ι Q ≠ 0 := inNone_ne_zero hQ
  have hsup : (inNone ι Q).support ≠ ∅ := fun h => hR (Polynomial.support_eq_empty.mp h)
  obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hsup
  have hcoeff : (inNone ι Q).coeff k ≠ 0 := (Polynomial.mem_support_iff).mp hk
  set c : MvPolynomial ι ℂ := (inNone ι Q).coeff k with hc
  have hN : volume {y : ι → ℝ | MvPolynomial.eval (fun i => (y i : ℂ)) c = 0} = 0 := IH c hcoeff
  -- the change of coordinates
  set E := MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => ℝ) with hE
  have hsymm : ∀ p : (ι → ℝ) × ℝ, (E.symm : (ι → ℝ) × ℝ → Option ι → ℝ) p = Option.rec p.2 p.1 := by
    rintro ⟨y, t⟩
    funext i
    cases i with
    | none => rfl
    | some j => rfl
  have hmap : volume = Measure.map (E.symm : (ι → ℝ) × ℝ → Option ι → ℝ) (volume.prod volume) := by
    rw [volume_pi]
    exact (Measure.pi_map_piOptionEquivProd (fun _ : Option ι => (volume : Measure ℝ))).symm
  have hZmeas : MeasurableSet {z : Option ι → ℝ | MvPolynomial.eval (fun i => (z i : ℂ)) Q = 0} :=
    (isClosed_zeroLocus Q).measurableSet
  rw [hmap, Measure.map_apply (MeasurableEquiv.measurable E.symm) hZmeas,
    Measure.prod_apply (E.symm.measurableSet_preimage.mpr hZmeas)]
  -- outside `N` the slice is the finite root set of a nonzero univariate polynomial
  have hslice : ∀ y : ι → ℝ, y ∉ {y : ι → ℝ | MvPolynomial.eval (fun i => (y i : ℂ)) c = 0} →
      volume (Prod.mk y ⁻¹' ((E.symm : (ι → ℝ) × ℝ → Option ι → ℝ) ⁻¹'
        {z : Option ι → ℝ | MvPolynomial.eval (fun i => (z i : ℂ)) Q = 0})) = 0 := by
    intro y hy
    have hsliceeq : Prod.mk y ⁻¹' ((E.symm : (ι → ℝ) × ℝ → Option ι → ℝ) ⁻¹'
        {z : Option ι → ℝ | MvPolynomial.eval (fun i => (z i : ℂ)) Q = 0}) =
        {t : ℝ | Polynomial.eval ((t : ℝ) : ℂ)
          (Polynomial.map (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ))) (inNone ι Q)) = 0} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [hsymm (y, t), eval_map_inNone]
      refine iff_of_eq (congrArg (fun v : ℂ => v = 0)
        (congrArg (fun f : Option ι → ℂ => MvPolynomial.eval f Q) ?_))
      funext i
      cases i with
      | none => rfl
      | some j => rfl
    rw [hsliceeq]
    have hp : Polynomial.map (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ))) (inNone ι Q) ≠ 0 := by
      intro h0
      apply hy
      have h1 : (Polynomial.map (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ))) (inNone ι Q)).coeff k = 0 := by
        rw [h0]
        simp
      rw [Polynomial.coeff_map, ← hc] at h1
      exact h1
    have hfin : {t : ℝ | Polynomial.eval ((t : ℝ) : ℂ)
        (Polynomial.map (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ))) (inNone ι Q)) = 0}.Finite := by
      exact (Polynomial.finite_setOfPred_isRoot hp).preimage Complex.ofReal_injective.injOn
    exact hfin.measure_zero volume
  -- the integrand vanishes almost everywhere: outside the null set of `c`
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [(MeasureTheory.compl_mem_ae_iff (μ := (volume : Measure (ι → ℝ)))).mpr hN] with y hy
  rw [hslice y hy]
  rfl

end Option

/-! ### Induction on `Fin d` -/

/-- Base case: a polynomial in no variables is a constant, and the zero set of a nonzero constant is
empty. -/
theorem volume_zeroLocus_fin_zero {Q : MvPolynomial (Fin 0) ℂ} (hQ : Q ≠ 0) :
    volume {x : Fin 0 → ℝ | MvPolynomial.eval (fun i => (x i : ℂ)) Q = 0} = 0 := by
  have hQ' : Q = MvPolynomial.monomial (0 : Fin 0 →₀ ℕ) (Q.coeff 0) := by
    have hsum : Q = ∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d) := MvPolynomial.as_sum Q
    conv_lhs => rw [hsum]
    symm
    refine (Finset.sum_eq_single (s := Q.support) (f := fun d : Fin 0 →₀ ℕ => MvPolynomial.monomial d (Q.coeff d))
      (0 : Fin 0 →₀ ℕ) ?_ ?_).symm
    · intro (d : Fin 0 →₀ ℕ) _ hd
      exact absurd (Finsupp.ext (fun i : Fin 0 => Fin.elim0 i)) hd
    · intro h0
      rw [MvPolynomial.notMem_support_iff.mp h0]
      simp
  have hc : Q.coeff 0 ≠ 0 := by
    intro h
    exact hQ (by rw [hQ', h]; simp)
  have hempty : {x : Fin 0 → ℝ | MvPolynomial.eval (fun i => (x i : ℂ)) Q = 0} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have hconst : ∀ f : Fin 0 → ℂ,
        MvPolynomial.eval f (MvPolynomial.monomial (0 : Fin 0 →₀ ℕ) (Q.coeff 0)) = Q.coeff 0 := by
      intro f
      simp only [MvPolynomial.eval_monomial, Finsupp.prod_zero_index, mul_one]
    rw [hQ'] at h
    rw [hconst] at h
    exact hc h
  rw [hempty, measure_empty]

/-- Induction step: `Fin (d + 1)` is `Option (Fin d)` up to a measure-preserving change of coordinates. -/
theorem volume_zeroLocus_fin_succ (d : ℕ)
    (IH : ∀ Q : MvPolynomial (Fin d) ℂ, Q ≠ 0 →
      volume {y : Fin d → ℝ | MvPolynomial.eval (fun i => (y i : ℂ)) Q = 0} = 0)
    {Q : MvPolynomial (Fin (d + 1)) ℂ} (hQ : Q ≠ 0) :
    volume {x : Fin (d + 1) → ℝ | MvPolynomial.eval (fun i => (x i : ℂ)) Q = 0} = 0 := by
  classical
  set e := finSuccEquiv d with he
  set Q' := MvPolynomial.rename e Q with hQ'
  have hne : Q' ≠ 0 := by
    intro h
    exact hQ ((MvPolynomial.rename_injective e e.injective) (by simpa [hQ'] using h))
  have hopt := volume_zeroLocus_option IH hne
  set g := MeasurableEquiv.piCongrLeft (fun _ : Fin (d + 1) => ℝ) e.symm with hg
  have hpre : (g : (Option (Fin d) → ℝ) → (Fin (d + 1) → ℝ)) ⁻¹'
      {x : Fin (d + 1) → ℝ | MvPolynomial.eval (fun i => (x i : ℂ)) Q = 0} =
      {z : Option (Fin d) → ℝ | MvPolynomial.eval (fun i => (z i : ℂ)) Q' = 0} := by
    have hgz : ∀ (z : Option (Fin d) → ℝ) (j : Fin (d + 1)), g z j = z (e j) := by
      intro z j
      simp [hg, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hQ', MvPolynomial.eval_rename]
    have hfun : (fun i => ((g z i : ℝ) : ℂ)) = (fun i => ((z (e i) : ℝ) : ℂ)) := by
      funext j
      rw [hgz]
    rw [hfun]
    rfl
  have hmeas : MeasurableSet {x : Fin (d + 1) → ℝ | MvPolynomial.eval (fun i => (x i : ℂ)) Q = 0} :=
    (isClosed_zeroLocus Q).measurableSet
  have hpres := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (d + 1) => (volume : Measure ℝ)) e.symm
  rw [volume_pi, ← hpres.map_eq, Measure.map_apply (MeasurableEquiv.measurable g) hmeas, hpre]
  exact hopt

/-- **The zero set of a nonzero polynomial in `m` real variables has Lebesgue measure zero.** -/
theorem volume_zeroLocus_eq_zero {m : ℕ} (Q : MvPolynomial (Fin m) ℂ) (hQ : Q ≠ 0) :
    volume {x : Fin m → ℝ | evalAt x Q = 0} = 0 := by
  induction m with
  | zero => exact volume_zeroLocus_fin_zero hQ
  | succ d ih => exact volume_zeroLocus_fin_succ d (fun P hP => ih P hP) hQ

/-! ### The rank-one parameter set and the core -/

/-- **`P9.81`**: if the matrix takes a value of rank at least two somewhere, its minor set has Lebesgue
measure zero — it lies in the zero set of one `2 × 2` minor that does not vanish there. -/
theorem volume_minorSet_eq_zero (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (h : ∃ p : Fin m → ℝ, 2 ≤ (polyMat M p).rank) : volume (minorSet M) = 0 := by
  obtain ⟨p₀, hp₀⟩ := h
  have hnot : ¬ ∀ i k j l, evalAt p₀ (minor M i k j l) = 0 := by
    intro hall
    have hle := (rank_le_one_iff_minors_eval M p₀).mpr hall
    omega
  push Not at hnot
  obtain ⟨i, k, j, l, hne⟩ := hnot
  have hQ : minor M i k j l ≠ 0 := by
    intro h0
    exact hne (by rw [show evalAt p₀ (minor M i k j l) = MvPolynomial.eval (fun i => (p₀ i : ℂ)) (minor M i k j l) from rfl, h0]; rfl)
  refine measure_mono_null ?_ (volume_zeroLocus_eq_zero _ hQ)
  intro p hp
  exact hp i k j l

/-- **`P9.81`**: the rank-one parameter set has Lebesgue measure zero. -/
theorem volume_rankOneSet_eq_zero (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (h : ∃ p : Fin m → ℝ, 2 ≤ (polyMat M p).rank) : volume (rankOneSet M) = 0 :=
  measure_mono_null (rankOne_subset_minorSet M) (volume_minorSet_eq_zero M h)

/-- **`P9.81` (complete)**: if the matrix takes a value of rank at least two somewhere, the rank-one
parameter set has empty interior, lies in a proper real algebraic subset (the common zero set of the
`2 × 2` minors), and has Lebesgue measure zero. -/
theorem rankOne_complete (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (h : ∃ p : Fin m → ℝ, 2 ≤ (polyMat M p).rank) :
    interior (rankOneSet M) = ∅ ∧ minorSet M ≠ Set.univ ∧ rankOneSet M ⊆ minorSet M ∧
      volume (rankOneSet M) = 0 ∧ volume (minorSet M) = 0 :=
  ⟨(rankOne_emptyInterior_and_properAlgebraic M h).1, (rankOne_emptyInterior_and_properAlgebraic M h).2.1,
    (rankOne_emptyInterior_and_properAlgebraic M h).2.2, volume_rankOneSet_eq_zero M h,
    volume_minorSet_eq_zero M h⟩

/-- **`P38-3`: the core has Lebesgue measure zero** — it is a finite union of minor sets, each of measure
zero.  This is the "`Z` has measure zero" of the source. -/
theorem volume_core_eq_zero {ι : Type*} (B : ι → Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (t : Finset ι) (h : NonDegenerateOn B t) : volume (core B t) = 0 := by
  show volume (⋃ S ∈ t, minorSet (B S)) = 0
  exact (measure_biUnion_null_iff t.countable_toSet).2 fun S hS => volume_minorSet_eq_zero (B S) (h S hS)

/-! ### The `V_alt` circuit -/

/-- Every non-trivial cut is non-degenerate for the family of the `V_alt` circuit: at the point `p₀` its
cut matrix has the rank of the graph state, which is at least two. -/
theorem nonDegenerateOn_valt {W H : ℕ} (hW : 2 ≤ W) (hH : 2 ≤ H) :
    NonDegenerateOn (CircuitOverRing.cutFamily su2Poly (valtLayers W H)) nontrivialCuts := by
  intro S hS
  obtain ⟨_, _, _, hmem⟩ := (generic_point_decision_valt W H hW hH).1 S hS
  refine ⟨p₀, ?_⟩
  have hle : ¬ (polyMat (CircuitOverRing.cutFamily su2Poly (valtLayers W H) S) p₀).rank ≤ 1 := by
    intro hle
    exact hmem ((mem_rankOneLocus_iff _ S p₀).mpr hle)
  omega

/-- **`P38-3` for the `V_alt` circuit: the hard core has Lebesgue measure zero.** -/
theorem volume_valt_core_eq_zero {W H : ℕ} (hW : 2 ≤ W) (hH : 2 ≤ H) :
    volume (core (CircuitOverRing.cutFamily su2Poly (valtLayers W H)) nontrivialCuts) = 0 :=
  volume_core_eq_zero _ _ (nonDegenerateOn_valt hW hH)

end

end QuantumComplexityTheory.Shallow2DBoundary.PolynomialZeroMeasure
