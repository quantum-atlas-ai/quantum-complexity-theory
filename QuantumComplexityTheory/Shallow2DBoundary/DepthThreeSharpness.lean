/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.SubclassBlockSpectrum
import QuantumComplexityTheory.Shallow2DBoundary.ProductRhoExpectation
import QuantumComplexityTheory.Shallow2DBoundary.RankOnePureMarginal

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P40-S, sharpness: the gap factorisation fails for the depth-5 layout

Source: `DELTA2D5-P40.md` §4; inventory `P40-S` ("锐度：同布局换 depth-5 `H,V,H,V,H` 后因子化失败 … ⇒
depth-3 是本质的").

**The source's statement.** With the same layout and `W = 6`, replacing the three `CZ` layers
`H_even, V, H_odd` by five `H_even, V, H_odd, V, H_even` makes the gap factorisation fail (the source's
numbers are `4.1e-3` and `2.5e-3` for two random instances).

**What is formalised: an exact counterexample.** The instance is the depth-5 circuit on the `2 × 6`
strip with a Hadamard on every qubit in each of the six one-qubit layers (`depth5Gates`). For it,
`⟨Z_(0,0) Z_(4,0)⟩ = 1` while `⟨Z_(0,0)⟩ = 0` and `⟨Z_(4,0)⟩ = 0` (`depth5_ZZ`, `depth5_Z_left`,
`depth5_Z_right`): the connected correlation between column 0 and column 4 is 1, not 0. Since the
reduced state of columns 0 and ≥ 4 is a product only if every such expectation factorises
(`ProductRhoExpectation`), the factorisation of `P40-2` fails for this gate list (`depth5_not_factorized`),
for every cut set and every pair of factors.

**How.** `CliffordHeisenberg`: expectations of Pauli strings are pulled back through Hadamard and `CZ`
gates (`pauliExpectation_applyGate`), and through a whole gate list (`pauliExpectation_applyGates`), at
the cost of conjugating the Pauli string (`conjH`, `conjCZ`, with a sign) — the Heisenberg picture. In
the all-zero state a Pauli string has expectation `1` if it has no `X` and `0` otherwise
(`pauliExpectation_allZeroState`). The instance is then a finite computation, checked by `decide`
(`depth5_heis`): the pullback of `Z_(0,0) Z_(4,0)` is `Z_(0,0) Z_(2,0) Z_(3,1) Z_(4,0)`.

**Not formalised.** The source's numbers `4.1e-3`, `2.5e-3` (random one-qubit gates): the checker
A probe script reproduces them at the level of double arithmetic and also checks the exact
counterexample against a dense simulation. The bond spectrum `{1,2,4,8,16}` of the depth-5 layout.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.DepthThreeSharpness

open scoped BigOperators _root_.Matrix ComplexConjugate
open QuantumComplexityTheory.Shallow2DBoundary

/-! ### Signs and flips -/

/-- The sign `(-1)^b`. -/
def zsg (b : Bool) : ℂ := if b then -1 else 1

@[simp] lemma zsg_false : zsg false = 1 := rfl
@[simp] lemma zsg_true : zsg true = -1 := rfl

lemma star_zsg (b : Bool) : star (zsg b) = zsg b := by
  cases b <;> simp [zsg]

lemma zsg_not (b : Bool) : zsg (!b) = -zsg b := by
  cases b <;> simp

lemma zsg_mul_self (b : Bool) : zsg b * zsg b = 1 := by
  cases b <;> simp

/-- The product of the signs of the bits of `x` over a set of qubits. -/
def zprod {n : ℕ} (S : Finset (Fin n)) (x : BitString n) : ℂ := ∏ k ∈ S, zsg (x k)

lemma zprod_congr {n : ℕ} {S : Finset (Fin n)} {x y : BitString n} (h : ∀ k ∈ S, x k = y k) :
    zprod S x = zprod S y := Finset.prod_congr rfl fun k hk => by rw [h k hk]

lemma zprod_insert {n : ℕ} (S : Finset (Fin n)) {i : Fin n} (h : i ∉ S) (x : BitString n) :
    zprod (insert i S) x = zsg (x i) * zprod S x := Finset.prod_insert h

lemma zprod_eq_of_mem {n : ℕ} (S : Finset (Fin n)) {i : Fin n} (h : i ∈ S) (x : BitString n) :
    zprod S x = zsg (x i) * zprod (S \ {i}) x := by
  have h1 : insert i (S \ {i}) = S := by rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase h]
  have h2 : i ∉ S \ {i} := by simp
  calc zprod S x = zprod (insert i (S \ {i})) x := by rw [h1]
    _ = zsg (x i) * zprod (S \ {i}) x := Finset.prod_insert h2

/-- Flip the bit at `i`. -/
def flipb {n : ℕ} (i : Fin n) (x : BitString n) : BitString n := Function.update x i (!(x i))

lemma flipb_self {n : ℕ} (i : Fin n) (x : BitString n) : flipb i (flipb i x) = x := by
  funext k
  by_cases h : k = i
  · subst h
    simp [flipb]
  · simp [flipb, Function.update_of_ne h]

lemma flipb_ne {n : ℕ} (i : Fin n) {k : Fin n} (h : k ≠ i) (x : BitString n) :
    flipb i x k = x k := by
  simp [flipb, Function.update_of_ne h]

lemma flipb_self_apply {n : ℕ} (i : Fin n) (x : BitString n) : flipb i x i = !(x i) := by
  simp [flipb]

lemma flipb_of_false {n : ℕ} (i : Fin n) {x : BitString n} (h : x i = false) :
    flipb i x = Function.update x i true := by
  unfold flipb
  rw [h]
  rfl

lemma flipb_of_true {n : ℕ} (i : Fin n) {x : BitString n} (h : x i = true) :
    flipb i x = Function.update x i false := by
  unfold flipb
  rw [h]
  rfl

lemma zprod_flipb {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (x : BitString n) :
    zprod S (flipb i x) = if i ∈ S then -zprod S x else zprod S x := by
  by_cases h : i ∈ S
  · simp only [h, ite_true]
    rw [zprod_eq_of_mem S h, zprod_eq_of_mem S h]
    have hz : zprod (S \ {i}) (flipb i x) = zprod (S \ {i}) x := by
      refine zprod_congr fun k hk => ?_
      have hki : k ≠ i := (by simpa using hk : k ∈ S ∧ k ≠ i).2
      exact flipb_ne i hki x
    rw [hz, flipb_self_apply, zsg_not]
    ring
  · simp only [h, ite_false]
    exact zprod_congr fun k hk => flipb_ne i (fun e => h (e ▸ hk)) x

/-- Toggling the membership of `i`. -/
def toggle {n : ℕ} (i : Fin n) (s : Finset (Fin n)) : Finset (Fin n) :=
  if i ∈ s then s \ {i} else insert i s

lemma zprod_toggle {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (x : BitString n) :
    zprod (toggle i S) x = zprod S x * zsg (x i) := by
  unfold toggle
  by_cases h : i ∈ S
  · simp only [h, ite_true]
    rw [zprod_eq_of_mem S h]
    rw [show zsg (x i) * zprod (S \ {i}) x * zsg (x i) = zprod (S \ {i}) x * (zsg (x i) * zsg (x i)) from by
      ring, zsg_mul_self, mul_one]
  · simp only [h, ite_false]
    rw [zprod_insert S h]
    ring

/-! ### The Hadamard and `CZ`, and the Pauli strings in product form -/

lemma star_hadamard (a b : Fin 2) : star (hadamard a b) = hadamard b a := by
  fin_cases a <;> fin_cases b <;> simp [hadamard, hadamardScale_star]

lemma hadamard_symm (a b : Fin 2) : hadamard a b = hadamard b a := by
  fin_cases a <;> fin_cases b <;> simp [hadamard, and_comm]

lemma two_mul_hadamardScale_sq : 2 * (hadamardScale * hadamardScale) = 1 := by
  rw [hadamardScale_sq]
  norm_num

lemma two_mul_hadamardScale_sq' : hadamardScale * hadamardScale + hadamardScale * hadamardScale = 1 := by
  rw [hadamardScale_sq]
  norm_num

lemma hadamard_mul_self : hadamard * hadamard = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, hadamard, Fin.sum_univ_two, two_mul_hadamardScale_sq, two_mul_hadamardScale_sq']

lemma apply1q_hadamard_involutive {n : ℕ} (i : Fin n) (ψ : State n) :
    apply1q hadamard i (apply1q hadamard i ψ) = ψ := by
  rw [apply1q_mul, hadamard_mul_self, apply1q_one]

/-- The Hadamard on one qubit, in sign form. -/
lemma apply1q_hadamard_sign {n : ℕ} (i : Fin n) (ψ : State n) (x : BitString n) :
    apply1q hadamard i ψ x = hadamardScale * (zsg (x i) * ψ x + ψ (flipb i x)) := by
  cases hx : x i with
  | false =>
    rw [apply1q_hadamard_of_false i ψ hx, flipb_of_false i hx, zsg_false, one_mul]
  | true =>
    rw [apply1q_hadamard_of_true i ψ hx, flipb_of_true i hx, zsg_true]
    ring

/-- **The `2 × 2` Hadamard is self-adjoint on vectors indexed by `Bool`.** -/
lemma hadamard_bool_selfadjoint (u v : Bool → ℂ) :
    (∑ a : Bool, star (∑ b : Bool, hadamard (bitIdx a) (bitIdx b) * u b) * v a)
      = ∑ a : Bool, star (u a) * (∑ b : Bool, hadamard (bitIdx a) (bitIdx b) * v b) := by
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, star_hadamard]
  have hcomm : (∑ x : Bool, ∑ i : Bool, star (u i) * hadamard (bitIdx i) (bitIdx x) * v x)
      = ∑ i : Bool, ∑ x : Bool, star (u i) * hadamard (bitIdx i) (bitIdx x) * v x :=
    Finset.sum_comm
  rw [hcomm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

/-- **The Hadamard is self-adjoint for the inner product of the repository.** -/
lemma dotProduct_star_apply1q_hadamard {n : ℕ} (i : Fin n) (φ χ : State n) :
    star (apply1q hadamard i φ) ⬝ᵥ χ = star φ ⬝ᵥ (apply1q hadamard i χ) := by
  unfold dotProduct
  simp only [Pi.star_apply]
  have e1 : (∑ x, star (apply1q hadamard i φ x) * χ x)
      = ∑ p : Bool × BitStringOff i, star (apply1q hadamard i φ (joinBit i p)) * χ (joinBit i p) :=
    (Equiv.sum_comp (bitEquiv i).symm (fun x => star (apply1q hadamard i φ x) * χ x)).symm
  have e2 : (∑ x, star (φ x) * apply1q hadamard i χ x)
      = ∑ p : Bool × BitStringOff i, star (φ (joinBit i p)) * apply1q hadamard i χ (joinBit i p) :=
    (Equiv.sum_comp (bitEquiv i).symm (fun x => star (φ x) * apply1q hadamard i χ x)).symm
  rw [e1, e2, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [apply1q_joinBit]
  have hcommL : (∑ a : Bool, ∑ x : BitStringOff i,
        star (∑ b : Bool, hadamard (bitIdx a) (bitIdx b) * φ (joinBit i (b, x))) * χ (joinBit i (a, x)))
      = ∑ x : BitStringOff i, ∑ a : Bool,
        star (∑ b : Bool, hadamard (bitIdx a) (bitIdx b) * φ (joinBit i (b, x))) * χ (joinBit i (a, x)) :=
    Finset.sum_comm
  have hcommR : (∑ a : Bool, ∑ x : BitStringOff i,
        star (φ (joinBit i (a, x))) * (∑ b : Bool, hadamard (bitIdx a) (bitIdx b) * χ (joinBit i (b, x))))
      = ∑ x : BitStringOff i, ∑ a : Bool,
        star (φ (joinBit i (a, x))) * (∑ b : Bool, hadamard (bitIdx a) (bitIdx b) * χ (joinBit i (b, x))) :=
    Finset.sum_comm
  rw [hcommL, hcommR]
  exact Finset.sum_congr rfl fun x _ =>
    hadamard_bool_selfadjoint (fun b => φ (joinBit i (b, x))) (fun b => χ (joinBit i (b, x)))

/-- `CZ`, in sign form. -/
lemma applyCZ_sign {n : ℕ} (i j : Fin n) (ψ : State n) (x : BitString n) :
    applyCZ i j ψ x = zsg (x i && x j) * ψ x := by
  unfold applyCZ zsg
  by_cases h : x i = true ∧ x j = true
  · rw [h.1, h.2]
    simp
  · by_cases h1 : x i = true
    · rw [h1]
      by_cases h2 : x j = true
      · exact absurd ⟨h1, h2⟩ h
      · simp [h2]
    · by_cases h2 : x j = true
      · simp [h1]
      · simp [h1, h2]

/-- **`CZ` is self-adjoint for the inner product of the repository.** -/
lemma dotProduct_star_applyCZ {n : ℕ} (i j : Fin n) (φ χ : State n) :
    star (applyCZ i j φ) ⬝ᵥ χ = star φ ⬝ᵥ (applyCZ i j χ) := by
  unfold dotProduct
  refine Finset.sum_congr rfl fun x _ => ?_
  show star (applyCZ i j φ x) * χ x = star (φ x) * applyCZ i j χ x
  rw [applyCZ_sign, applyCZ_sign, star_mul, star_zsg]
  ring

/-- A Pauli string in product form: the `Z` signs, then the flip. -/
lemma pauliApply_prod {n : ℕ} (P : PauliString n) (ψ : State n) (x : BitString n) :
    pauliApply P ψ x = zprod P.zset x * ψ (pauliFlip P x) := by
  unfold pauliApply zprod zsg
  congr 1
  symm
  rw [← Finset.prod_filter, Finset.prod_const]

lemma pauliFlip_self_apply {n : ℕ} (P : PauliString n) (x : BitString n) (k : Fin n) :
    pauliFlip P x k = if k ∈ P.xset then !(x k) else x k := rfl

lemma pauliFlip_comm {n : ℕ} (P : PauliString n) (i : Fin n) (x : BitString n) :
    pauliFlip P (flipb i x) = flipb i (pauliFlip P x) := by
  funext k
  by_cases h : k = i
  · subst h
    simp only [pauliFlip, flipb, Function.update_self]
    by_cases h₁ : k ∈ P.xset <;> simp [h₁]
  · simp only [pauliFlip, flipb, Function.update_of_ne h]

/-- Flipping the membership of `i` in the `X` set adds a flip of the bit `i`. -/
lemma pauliFlip_toggle {n : ℕ} (P : PauliString n) (i : Fin n) (Z : Finset (Fin n)) (x : BitString n) :
    pauliFlip ⟨toggle i P.xset, Z⟩ x = flipb i (pauliFlip P x) := by
  funext k
  by_cases h : k = i
  · subst h
    rw [pauliFlip_self_apply, flipb_self_apply, pauliFlip_self_apply]
    unfold toggle
    by_cases h₁ : k ∈ P.xset <;> simp [h₁]
  · simp only [pauliFlip, flipb, Function.update_of_ne h]
    unfold toggle
    by_cases h₁ : i ∈ P.xset
    · simp only [h₁, ite_true, Finset.mem_sdiff, Finset.mem_singleton, and_iff_left h]
    · simp only [h₁, ite_false, Finset.mem_insert, or_iff_right h]


/-! ### Conjugation of Pauli strings by the Hadamard and by `CZ` -/

lemma hadamardScale_pow_two : hadamardScale ^ 2 = 1 / 2 := by
  rw [pow_two]
  exact hadamardScale_sq

lemma zsg_pow_two (b : Bool) : zsg b ^ 2 = 1 := by
  rw [pow_two]
  exact zsg_mul_self b

/-- Conjugation by the Hadamard on qubit `i`: `X ↔ Z` on `i` when exactly one of them sits there,
nothing when both or neither do. -/
def conjH {n : ℕ} (i : Fin n) (P : PauliString n) : PauliString n :=
  if i ∈ P.xset ∧ i ∈ P.zset then P
  else if i ∈ P.xset ∨ i ∈ P.zset then ⟨toggle i P.xset, toggle i P.zset⟩ else P

lemma conjH_both {n : ℕ} {i : Fin n} {P : PauliString n} (hα : i ∈ P.xset) (hε : i ∈ P.zset) :
    conjH i P = P := by
  simp [conjH, hα, hε]

lemma conjH_left {n : ℕ} {i : Fin n} {P : PauliString n} (hα : i ∈ P.xset) (hε : i ∉ P.zset) :
    conjH i P = ⟨toggle i P.xset, toggle i P.zset⟩ := by
  simp [conjH, hα, hε]

lemma conjH_right {n : ℕ} {i : Fin n} {P : PauliString n} (hα : i ∉ P.xset) (hε : i ∈ P.zset) :
    conjH i P = ⟨toggle i P.xset, toggle i P.zset⟩ := by
  simp [conjH, hα, hε]

lemma conjH_none {n : ℕ} {i : Fin n} {P : PauliString n} (hα : i ∉ P.xset) (hε : i ∉ P.zset) :
    conjH i P = P := by
  simp [conjH, hα, hε]

/-- **Conjugation by the Hadamard.** -/
theorem apply1q_hadamard_pauliApply_conj {n : ℕ} (i : Fin n) (P : PauliString n) (φ : State n) :
    apply1q hadamard i (pauliApply P (apply1q hadamard i φ))
      = (if i ∈ P.xset ∧ i ∈ P.zset then (-1 : ℂ) else 1) • pauliApply (conjH i P) φ := by
  funext x
  simp only [apply1q_hadamard_sign, pauliApply_prod, pauliFlip_comm, Pi.smul_apply, smul_eq_mul]
  rw [flipb_self_apply, zsg_not, pauliFlip_self_apply, flipb_self, zprod_flipb]
  by_cases hα : i ∈ P.xset
  · by_cases hε : i ∈ P.zset
    · simp only [hα, hε, and_true, ite_true, zsg_not, conjH_both hα hε]
      ring_nf
      rw [hadamardScale_pow_two, zsg_pow_two]
      ring
    · simp only [conjH_left hα hε, hα, hε, and_false, ite_true, ite_false, zsg_not]
      rw [zprod_toggle, pauliFlip_toggle]
      ring_nf
      rw [hadamardScale_pow_two, zsg_pow_two]
      ring
  · by_cases hε : i ∈ P.zset
    · simp only [conjH_right hα hε, hα, hε, false_and, ite_true, ite_false]
      rw [zprod_toggle, pauliFlip_toggle]
      ring_nf
      rw [hadamardScale_pow_two, zsg_pow_two]
      ring
    · simp only [hα, hε, false_and, ite_false, conjH_none hα hε]
      ring_nf
      rw [hadamardScale_pow_two, zsg_pow_two]
      ring

/-- The `Z` set after conjugation by `CZ (i, j)`. -/
def czZ {n : ℕ} (i j : Fin n) (X Z : Finset (Fin n)) : Finset (Fin n) :=
  if j ∈ X then toggle i Z else Z

/-- Conjugation by `CZ (i, j)`: an `X` on `i` gains a `Z` on `j`, an `X` on `j` gains a `Z` on `i`. -/
def conjCZ {n : ℕ} (i j : Fin n) (P : PauliString n) : PauliString n :=
  ⟨P.xset, if i ∈ P.xset then toggle j (czZ i j P.xset P.zset) else czZ i j P.xset P.zset⟩

lemma pauliFlip_conjCZ {n : ℕ} (i j : Fin n) (P : PauliString n) (x : BitString n) :
    pauliFlip (conjCZ i j P) x = pauliFlip P x := rfl

lemma zprod_conjCZ {n : ℕ} (i j : Fin n) (P : PauliString n) (x : BitString n) :
    zprod (conjCZ i j P).zset x
      = zprod P.zset x * (if j ∈ P.xset then zsg (x i) else 1) * (if i ∈ P.xset then zsg (x j) else 1) := by
  unfold conjCZ czZ
  by_cases h1 : i ∈ P.xset
  · by_cases h2 : j ∈ P.xset
    · simp only [h1, h2, ite_true]
      rw [zprod_toggle, zprod_toggle]
    · simp only [h1, h2, ite_false, ite_true]
      rw [zprod_toggle]
      ring
  · by_cases h2 : j ∈ P.xset
    · simp only [h1, h2, ite_false, ite_true]
      rw [zprod_toggle]
      ring
    · simp only [h1, h2, ite_false]
      ring

lemma cz_sign_mul (p q : Bool) (r s : Prop) [Decidable r] [Decidable s] :
    zsg (p && q) * zsg ((if r then !p else p) && (if s then !q else q))
      = (if r ∧ s then (-1 : ℂ) else 1) * (if s then zsg p else 1) * (if r then zsg q else 1) := by
  cases p <;> cases q <;> by_cases hr : r <;> by_cases hs : s <;> simp [zsg, hr, hs]

/-- **Conjugation by `CZ`.** -/
theorem applyCZ_pauliApply_conj {n : ℕ} (i j : Fin n) (P : PauliString n) (φ : State n) :
    applyCZ i j (pauliApply P (applyCZ i j φ))
      = (if i ∈ P.xset ∧ j ∈ P.xset then (-1 : ℂ) else 1) • pauliApply (conjCZ i j P) φ := by
  funext x
  simp only [applyCZ_sign, pauliApply_prod, Pi.smul_apply, smul_eq_mul]
  simp only [pauliFlip_self_apply]
  have hrearr : zsg (x i && x j) *
        (zprod P.zset x *
          (zsg ((if i ∈ P.xset then !x i else x i) && (if j ∈ P.xset then !x j else x j)) *
            φ (pauliFlip P x)))
      = (zsg (x i && x j) *
          zsg ((if i ∈ P.xset then !x i else x i) && (if j ∈ P.xset then !x j else x j))) *
        (zprod P.zset x * φ (pauliFlip P x)) := by
    ring
  rw [hrearr, cz_sign_mul, zprod_conjCZ, pauliFlip_conjCZ]
  ring

/-! ### Expectations pulled back through gates (the Heisenberg picture) -/

/-- Pauli strings have decidable equality: field by field. -/
instance PauliString.decidableEq {n : ℕ} : DecidableEq (PauliString n) := fun P Q =>
  decidable_of_iff (P.xset = Q.xset ∧ P.zset = Q.zset)
    (by
      constructor
      · intro h
        cases P
        cases Q
        simpa using h
      · intro h
        cases h
        exact ⟨rfl, rfl⟩)

/-- The sign of a Boolean: `true` is a minus sign. -/
def signOf (b : Bool) : ℂ := if b then -1 else 1

lemma signOf_xor (a b : Bool) : signOf (Bool.xor a b) = signOf a * signOf b := by
  cases a <;> cases b <;> simp [signOf]

lemma signOf_decide (p : Prop) [Decidable p] : signOf (decide p) = if p then (-1 : ℂ) else 1 := by
  by_cases h : p <;> simp [signOf, h]

/-- Pull an expectation back through a gate that is self-adjoint and conjugates the Pauli string. -/
lemma pauliExpectation_pull {n : ℕ} (G : State n → State n) (P P' : PauliString n) (c : ℂ) (ψ : State n)
    (hadj : ∀ φ χ, star (G φ) ⬝ᵥ χ = star φ ⬝ᵥ (G χ))
    (hconj : ∀ φ, G (pauliApply P (G φ)) = c • pauliApply P' φ) :
    pauliExpectation (G ψ) P = c * pauliExpectation ψ P' := by
  have h : pauliExpectation (G ψ) P = star ψ ⬝ᵥ (c • pauliApply P' ψ) := by
    show (star (G ψ) ⬝ᵥ pauliApply P (G ψ)) = _
    rw [hadj ψ (pauliApply P (G ψ)), hconj ψ]
  rw [h, dotProduct_smul, smul_eq_mul]
  rfl

/-- A gate of which the Heisenberg pullback is implemented: a Hadamard or a `CZ`. -/
def IsCliffordGate {n : ℕ} (g : Gate n) : Prop :=
  ∃ i : Fin n, g = Gate.H i ∨ ∃ j k : Fin n, g = Gate.CZ j k

/-- The sign a gate contributes when it conjugates `Q`, and the conjugated string. -/
def heisSign {n : ℕ} : Gate n → PauliString n → Bool
  | Gate.H i, Q => decide (i ∈ Q.xset ∧ i ∈ Q.zset)
  | Gate.CZ i j, Q => decide (i ∈ Q.xset ∧ j ∈ Q.xset)
  | _, _ => false

def heisStr {n : ℕ} : Gate n → PauliString n → PauliString n
  | Gate.H i, Q => conjH i Q
  | Gate.CZ i j, Q => conjCZ i j Q
  | _, Q => Q

/-- The Heisenberg pullback through a list of gates, the first gate first. -/
def heisList {n : ℕ} : List (Gate n) → PauliString n → Bool × PauliString n
  | [], Q => (false, Q)
  | g :: gs, Q =>
    match heisList gs (heisStr g Q) with
    | (b, Q') => (Bool.xor (heisSign g Q) b, Q')

lemma heisList_cons {n : ℕ} (g : Gate n) (gs : List (Gate n)) (Q : PauliString n) :
    heisList (g :: gs) Q
      = (Bool.xor (heisSign g Q) (heisList gs (heisStr g Q)).1, (heisList gs (heisStr g Q)).2) := by
  simp only [heisList]

/-- **One Clifford gate**: the expectation is pulled back at the cost of conjugating the string. -/
lemma pauliExpectation_applyGate_of_clifford {n : ℕ} {g : Gate n} (hg : IsCliffordGate g)
    (ψ : State n) (Q : PauliString n) :
    pauliExpectation (applyGate g ψ) Q
      = signOf (heisSign g Q) * pauliExpectation ψ (heisStr g Q) := by
  obtain ⟨i, hi | hi⟩ := hg
  · subst hi
    rw [heisSign, heisStr, signOf_decide]
    exact pauliExpectation_pull (apply1q hadamard i) Q (conjH i Q) _ ψ
      (fun φ χ => dotProduct_star_apply1q_hadamard i φ χ)
      (fun φ => apply1q_hadamard_pauliApply_conj i Q φ)
  · obtain ⟨j, k, hk⟩ := hi
    subst hk
    rw [heisSign, heisStr, signOf_decide]
    exact pauliExpectation_pull (applyCZ j k) Q (conjCZ j k Q) _ ψ
      (fun φ χ => dotProduct_star_applyCZ j k φ χ)
      (fun φ => applyCZ_pauliApply_conj j k Q φ)

/-- **A list of Clifford gates** (the Heisenberg picture): the expectation in the evolved state is
`signOf b` times the expectation of the pulled-back string in the original state. -/
theorem pauliExpectation_applyGates {n : ℕ} (gs : List (Gate n)) (hgs : ∀ g ∈ gs, IsCliffordGate g)
    (ψ : State n) (Q : PauliString n) :
    pauliExpectation (applyGates gs ψ) Q
      = signOf (heisList gs Q).1 * pauliExpectation ψ (heisList gs Q).2 := by
  induction gs generalizing Q with
  | nil => simp [heisList, applyGates, signOf]
  | cons g gs ih =>
    rw [heisList_cons]
    change pauliExpectation (applyGate g (applyGates gs ψ)) Q = _
    rw [pauliExpectation_applyGate_of_clifford (hgs g (List.mem_cons_self ..)),
      ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) (heisStr g Q), signOf_xor]
    show signOf (heisSign g Q) * (signOf (heisList gs (heisStr g Q)).1 *
        pauliExpectation ψ (heisList gs (heisStr g Q)).2)
      = signOf (heisSign g Q) * signOf (heisList gs (heisStr g Q)).1 *
        pauliExpectation ψ (heisList gs (heisStr g Q)).2
    ring

/-! ### Pauli expectation in the all-zero state -/

/-- **In the all-zero state**, a Pauli string has expectation `1` if it has no `X`, and `0` otherwise. -/
theorem pauliExpectation_allZeroState {n : ℕ} (P : PauliString n) :
    pauliExpectation (allZeroState n) P = if P.xset = ∅ then 1 else 0 := by
  classical
  obtain ⟨X, Z⟩ := P
  unfold pauliExpectation allZeroState
  by_cases hx : X = ∅
  · subst hx
    have hflip : ∀ b : BitString n, pauliFlip ⟨∅, Z⟩ b = b := by
      intro b
      funext q
      simp [pauliFlip]
    rw [Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _) (fun b _ hb => by
      obtain ⟨q, hq⟩ := Function.ne_iff.mp hb
      have hne : ¬ ∀ q, b q = false := fun h => hq (h q)
      rw [pauliApply_apply, hflip b, ite_eq_right hne]
      simp)]
    simp [pauliApply_apply, hflip (fun _ => false)]
  · obtain ⟨q, hq⟩ := Finset.nonempty_of_ne_empty hx
    rw [ite_eq_right hx]
    rw [Finset.sum_eq_zero (fun b _ => by
      by_cases hb : b = (fun _ => false)
      · subst hb
        have hf : pauliFlip ⟨X, Z⟩ (fun _ => false) q = true := pauliFlip_of_mem _ _ hq
        have hne : ¬ ∀ q', pauliFlip ⟨X, Z⟩ (fun _ => false) q' = false := fun h => by
          rw [h q] at hf
          exact Bool.noConfusion hf
        rw [pauliApply_apply]
        rw [ite_eq_right hne]
        simp
      · obtain ⟨q', hq'⟩ := Function.ne_iff.mp hb
        have hne : ¬ ∀ q', b q' = false := fun h => hq' (h q')
        rw [ite_eq_right hne]
        simp)]


/-! ### The depth-5 instance -/

/-- The sites `0, …, k-1` of a strip of `n` sites, by recursion on `k`. -/
def siteList (n : ℕ) : (k : ℕ) → (hk : k ≤ n) → List (Fin n)
  | 0, _ => []
  | k + 1, hk => siteList n k (Nat.le_trans (Nat.le_succ k) hk) ++ [⟨k, hk⟩]

/-- The Hadamard layer on a list of qubits. -/
def hGates {n : ℕ} (l : List (Fin n)) : List (Gate n) := l.map Gate.H

/-- The `CZ` layer on a list of edges `(i, j)`. -/
def czGates {n : ℕ} (E : List (Fin n × Fin n)) : List (Gate n) :=
  E.map fun e => Gate.CZ e.1 e.2

/-- The horizontal edge from column `w` to column `w+1` on row `h` of the `2 × W` strip. -/
def hEdge (W : ℕ) (w : Fin W) (hw : w.val + 1 < W) (h : Fin 2) : Fin (W * 2) × Fin (W * 2) :=
  (ConeSeparation.site W w h, ConeSeparation.site W ⟨w.val + 1, hw⟩ h)

/-- The vertical edge of column `w` of the `2 × W` strip. -/
def vEdge (W : ℕ) (w : Fin W) : Fin (W * 2) × Fin (W * 2) :=
  (ConeSeparation.site W w 0, ConeSeparation.site W w 1)

/-- All twelve sites of the `2 × 6` strip. -/
def allSites : List (Fin 12) := siteList 12 12 (by decide)

/-- The `CZ` layer `H_even`: the horizontal edges of the even boundaries of the `2 × 6` strip. -/
def evenEdges : List (Fin 12 × Fin 12) :=
  [hEdge 6 ⟨0, by decide⟩ (by decide) 0, hEdge 6 ⟨0, by decide⟩ (by decide) 1,
    hEdge 6 ⟨2, by decide⟩ (by decide) 0, hEdge 6 ⟨2, by decide⟩ (by decide) 1,
    hEdge 6 ⟨4, by decide⟩ (by decide) 0, hEdge 6 ⟨4, by decide⟩ (by decide) 1]

/-- The `CZ` layer `H_odd`: the horizontal edges of the odd boundaries of the `2 × 6` strip. -/
def oddEdges : List (Fin 12 × Fin 12) :=
  [hEdge 6 ⟨1, by decide⟩ (by decide) 0, hEdge 6 ⟨1, by decide⟩ (by decide) 1,
    hEdge 6 ⟨3, by decide⟩ (by decide) 0, hEdge 6 ⟨3, by decide⟩ (by decide) 1]

/-- The `CZ` layer `V`: the vertical edges of the `2 × 6` strip. -/
def vertEdges : List (Fin 12 × Fin 12) :=
  [vEdge 6 ⟨0, by decide⟩, vEdge 6 ⟨1, by decide⟩, vEdge 6 ⟨2, by decide⟩, vEdge 6 ⟨3, by decide⟩,
    vEdge 6 ⟨4, by decide⟩, vEdge 6 ⟨5, by decide⟩]

/-- **The depth-5 gate list on the `2 × 6` strip**: a Hadamard on every qubit, then the `CZ` layers
`H_even, V, H_odd, V, H_even`, each followed by a Hadamard on every qubit. -/
def depth5Gates : List (Gate 12) :=
  hGates allSites ++ czGates evenEdges ++ hGates allSites ++ czGates vertEdges ++ hGates allSites ++
    czGates oddEdges ++ hGates allSites ++ czGates vertEdges ++ hGates allSites ++
    czGates evenEdges ++ hGates allSites

lemma isCliffordGate_hGates {n : ℕ} (l : List (Fin n)) : ∀ g ∈ hGates l, IsCliffordGate g := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  exact ⟨i, Or.inl rfl⟩

lemma isCliffordGate_czGates {n : ℕ} (E : List (Fin n × Fin n)) : ∀ g ∈ czGates E, IsCliffordGate g := by
  intro g hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
  exact ⟨e.1, Or.inr ⟨e.1, e.2, rfl⟩⟩

lemma isCliffordGate_append {n : ℕ} {l₁ l₂ : List (Gate n)} (h₁ : ∀ g ∈ l₁, IsCliffordGate g)
    (h₂ : ∀ g ∈ l₂, IsCliffordGate g) : ∀ g ∈ l₁ ++ l₂, IsCliffordGate g := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact h₁ g h
  · exact h₂ g h

lemma depth5_clifford : ∀ g ∈ depth5Gates, IsCliffordGate g := by
  unfold depth5Gates
  repeat refine isCliffordGate_append ?_ ?_
  all_goals first
    | exact isCliffordGate_hGates _
    | exact isCliffordGate_czGates _

/-- A single `Z` on qubit `q`. -/
def zOn (q : Fin 12) : PauliString 12 := ⟨∅, {q}⟩

/-- `Z` on two qubits. -/
def zzOn (q r : Fin 12) : PauliString 12 := ⟨∅, {q, r}⟩

/-- The site `(0, 0)` of the strip. -/
def q00 : Fin 12 := ConeSeparation.site 6 ⟨0, by decide⟩ 0

/-- The site `(4, 0)` of the strip. -/
def q40 : Fin 12 := ConeSeparation.site 6 ⟨4, by decide⟩ 0

set_option maxRecDepth 10000 in
/-- **The Heisenberg pullback through the depth-5 circuit** of `Z_(0,0) Z_(4,0)` is
`Z_(0,0) Z_(2,0) Z_(3,1) Z_(4,0)`, with no sign: a finite computation. -/
lemma heis_depth5_ZZ :
    heisList depth5Gates (zzOn q00 q40) = (false, ⟨∅, {0, 4, 7, 8}⟩) := by
  decide

set_option maxRecDepth 10000 in
/-- The pullback of `Z_(0,0)`: it has `X` factors on `(2,1)` and `(3,0)`. -/
lemma heis_depth5_Z_left :
    heisList depth5Gates (zOn q00) = (false, ⟨{5, 6}, {0, 4}⟩) := by
  decide

set_option maxRecDepth 10000 in
/-- The pullback of `Z_(4,0)`: it has `X` factors on `(2,1)` and `(3,0)`. -/
lemma heis_depth5_Z_right :
    heisList depth5Gates (zOn q40) = (false, ⟨{5, 6}, {7, 8}⟩) := by
  decide

/-- The state produced by the depth-5 circuit from the all-zero state. -/
noncomputable def depth5State : State 12 := applyGates depth5Gates (allZeroState 12)

/-- **The two-site correlation of the depth-5 instance is exactly `1`.** -/
theorem depth5_ZZ : pauliExpectation depth5State (zzOn q00 q40) = 1 := by
  unfold depth5State
  rw [pauliExpectation_applyGates depth5Gates depth5_clifford (allZeroState 12) (zzOn q00 q40),
    heis_depth5_ZZ, pauliExpectation_allZeroState]
  simp [signOf]

/-- **The single-site expectations are exactly `0`.** -/
theorem depth5_Z_left : pauliExpectation depth5State (zOn q00) = 0 := by
  unfold depth5State
  rw [pauliExpectation_applyGates depth5Gates depth5_clifford (allZeroState 12) (zOn q00),
    heis_depth5_Z_left, pauliExpectation_allZeroState]
  simp [signOf]

theorem depth5_Z_right : pauliExpectation depth5State (zOn q40) = 0 := by
  unfold depth5State
  rw [pauliExpectation_applyGates depth5Gates depth5_clifford (allZeroState 12) (zOn q40),
    heis_depth5_Z_right, pauliExpectation_allZeroState]
  simp [signOf]

set_option maxRecDepth 2000 in
/-- **The connected correlation between column 0 and column 4 is `1`, not `0`.** -/
theorem depth5_connected :
    pauliExpectation depth5State (zzOn q00 q40)
      - pauliExpectation depth5State (zOn q00) * pauliExpectation depth5State (zOn q40) = 1 := by
  rw [depth5_ZZ, depth5_Z_left, depth5_Z_right]
  ring

/-! ### The gap factorisation fails -/

lemma pauliMul_zOn : pauliMul (zOn q00) (zOn q40) = zzOn q00 q40 := by
  decide

lemma support_zOn_left : pauliSupport (zOn q00) ⊆ ConeSeparation.leftRegion 6 1 := by
  simp [pauliSupport, zOn, q00, ConeSeparation.leftRegion, ConeSeparation.col_site]

lemma support_zOn_right : pauliSupport (zOn q40) ⊆ ConeSeparation.rightRegion 6 1 := by
  simp [pauliSupport, zOn, q40, ConeSeparation.rightRegion, ConeSeparation.col_site]

lemma normSq_depth5State : normSq depth5State = 1 := by
  unfold depth5State
  exact (normSq_applyGates depth5Gates (allZeroState 12)).trans (normSq_allZeroState 12)

/-- **The gap factorisation of `P40-2` fails for the depth-5 layout.** For the depth-5 instance, the
reduced state on the union of column 0 and of the columns `≥ 4` is not the tensor product of its two
marginals: whatever the cut set and the two factors. -/
theorem depth5_not_factorized (S : Finset (Fin 12)) (hA : ConeSeparation.leftRegion 6 1 ⊆ S)
    (hB : ConeSeparation.rightRegion 6 1 ⊆ complFinset S)
    (hdisj : Disjoint (ConeSeparation.leftRegion 6 1) (ConeSeparation.rightRegion 6 1))
    (X : Matrix (↥(ConeSeparation.leftRegion 6 1) → Bool) (↥(ConeSeparation.leftRegion 6 1) → Bool) ℂ)
    (Y : Matrix (↥(ConeSeparation.rightRegion 6 1) → Bool) (↥(ConeSeparation.rightRegion 6 1) → Bool) ℂ) :
    rhoUnionSplit depth5State S (ConeSeparation.leftRegion 6 1) (ConeSeparation.rightRegion 6 1) hA hB hdisj
      ≠ kron X Y := by
  intro h
  have hfact := pauliExpectation_pauliMul_of_rhoUnionSplit_eq_kron (ψ := depth5State) (S := S) hA hB hdisj
    (zOn q00) (zOn q40) support_zOn_left support_zOn_right X Y h
    (trace_rho_eq_one_of_normalized _ normSq_depth5State)
  rw [pauliMul_zOn, depth5_ZZ, depth5_Z_left, depth5_Z_right] at hfact
  norm_num at hfact
end QuantumComplexityTheory.Shallow2DBoundary.DepthThreeSharpness
