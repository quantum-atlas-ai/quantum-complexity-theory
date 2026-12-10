import QuantumComplexityTheory.BQPPH.OracleComplexityModelsModel
import Qatlib.Concepts.WalshMoment.Forrelation.UniformMean
import QuantumComplexityTheory.BQPPH.ExplicitScore
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.WalshMoment.Forrelation

/-!
适用边界：旧模型诊断与真实 Forrelation 有限统计；g4 不证明标准 oracle 或非相对化分离。
完整陈述以各定理的类型为准；与旧 Prop 的类型兼容性另行判断。
-/

/-!
# G9：Raz–Tal 经典 oracle 分离四条款

Raz–Tal 经典 oracle 分离四条款的证明。逐条款：
* (1) 零均值 + `ocPhi = normalizedScore` 分数桥；
* (2) 精确二阶矩 `E[Φ²] = 2^{-n}`（Walsh 字符正交 + 符号表对合翻转）与 Markov 尾界；
* (3) `OcForrelatedDist` 假设集的纯条件展开；
* (4) 无条件存在性：bent（内积二次型）yes 块 Φ = 1、全零 no 块、
  BQP 侧空线路直读输入位、PH 侧冻结机器语义只依赖输入位 0。
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumComplexityTheory.OracleComplexityModels


open QuantumComplexityTheory.BQPPH

/-! ## 工具：奇偶符号 `g4Char` 与 Walsh 点积 -/

/-- 奇偶符号 `(-1)^k` 的 if 形式。 -/
def g4Char (k : ℕ) : ℝ := if k % 2 = 0 then 1 else -1

theorem g4Char_zero : g4Char 0 = 1 := rfl

theorem g4Char_add (a b : ℕ) : g4Char (a + b) = g4Char a * g4Char b := by
  unfold g4Char
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · rw [ite_eq_left (by omega : (a + b) % 2 = 0), ite_eq_left ha, ite_eq_left hb]
      norm_num
    · rw [ite_eq_right (by omega : ¬(a + b) % 2 = 0), ite_eq_left ha, ite_eq_right (by omega : ¬b % 2 = 0)]
      norm_num
  · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · rw [ite_eq_right (by omega : ¬(a + b) % 2 = 0), ite_eq_right (by omega : ¬a % 2 = 0), ite_eq_left hb]
      norm_num
    · rw [ite_eq_left (by omega : (a + b) % 2 = 0), ite_eq_right (by omega : ¬a % 2 = 0),
        ite_eq_right (by omega : ¬b % 2 = 0)]
      norm_num

theorem g4Char_ext {a b : ℕ} (h : a % 2 = b % 2) : g4Char a = g4Char b := by
  unfold g4Char
  rw [h]

theorem g4Char_mul_self (k : ℕ) : g4Char k * g4Char k = 1 := by
  unfold g4Char
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [ite_eq_left h]; norm_num
  · rw [ite_eq_right (by omega : ¬k % 2 = 0)]; norm_num

theorem g4Char_one : g4Char 1 = -1 := rfl

/-- `g4Char` 把 `∑`（在 `+` 上）映成 `∏`（在 `*` 上）。 -/
theorem g4Char_sum {ι : Type} [Fintype ι] (f : ι → ℕ) :
    g4Char (∑ i, f i) = ∏ i, g4Char (f i) := by
  classical
  have main : ∀ s : Finset ι, g4Char (∑ i ∈ s, f i) = ∏ i ∈ s, g4Char (f i) := by
    intro s
    induction s using Finset.induction with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, g4Char_add, ih]
  exact main Finset.univ

/-- `n` 位 Walsh 点积（`ocWalshChar` 的指数）。 -/
def g4Dot {n : ℕ} (x y : OcBits n) : ℕ := ∑ i, if x i && y i then 1 else 0

theorem g4WalshChar_eq {n : ℕ} (x y : OcBits n) : ocWalshChar n x y = g4Char (g4Dot x y) := rfl

theorem g4RealSign_eq_char (b : Bool) : ocRealSign b = g4Char (if b then 1 else 0) := by
  cases b <;> rfl

theorem g4RealSign_not (b : Bool) : ocRealSign (Bool.not b) = -ocRealSign b := by
  cases b <;> simp [ocRealSign]

theorem g4RealSign_mul_self (b : Bool) : ocRealSign b * ocRealSign b = 1 := by
  cases b <;> simp [ocRealSign]

/-! ## 基数 -/

theorem g4CardBits (n : ℕ) : Fintype.card (OcBits n) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem g4CardTables (n : ℕ) :
    Fintype.card (OcBits n → Bool) = 2 ^ (2 ^ n) := by
  rw [Fintype.card_fun, Fintype.card_bool, g4CardBits]

/-! ## 对合求和引理 -/

theorem g4SumInvol {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → ι)
    (hinvol : Function.Involutive g) (f : ι → ℝ) (hf : ∀ i, f (g i) = -f i) :
    (∑ i, f i) = 0 := by
  have hbi : Function.Bijective g := hinvol.bijective
  have h1 : (∑ i, f i) = ∑ i, f (g i) :=
    Fintype.sum_bijective g hbi f (fun i => f (g i)) (fun x => by
      show f x = f (g (g x))
      rw [hinvol x])
  have h2 : (∑ i, f (g i)) = ∑ i, -f i := Finset.sum_congr rfl fun i _ => hf i
  have key : (∑ i, f i) = -(∑ i, f i) := by
    calc (∑ i, f i) = ∑ i, f (g i) := h1
      _ = ∑ i, -f i := h2
      _ = -(∑ i, f i) := Finset.sum_neg_distrib f
  linarith

/-! ## 符号表正交：`∑_V Ũ(x) Ũ(x') = T·[x = x']` -/

theorem g4SumTableSign {n : ℕ} (x x' : OcBits n) :
    (∑ V : OcBits n → Bool, ocRealSign (V x) * ocRealSign (V x'))
      = if x = x' then (Fintype.card (OcBits n → Bool) : ℝ) else 0 := by
  classical
  by_cases hxx : x = x'
  · subst hxx
    have hterm : ∀ V : OcBits n → Bool,
        ocRealSign (V x) * ocRealSign (V x) = 1 := fun V => g4RealSign_mul_self _
    rw [Finset.sum_congr rfl fun V _ => hterm V, ite_eq_left rfl]
    rw [Finset.sum_const, Finset.card_univ, Nat.smul_one_eq_cast]
  · -- 翻转 V 在点 x 处的值的对合
    let g : (OcBits n → Bool) → (OcBits n → Bool) :=
      fun V z => if z = x then Bool.not (V z) else V z
    have hinvol : Function.Involutive g := by
      intro V
      funext z
      by_cases hz : z = x <;> simp [g, hz, Bool.not_not]
    have hf : ∀ V : OcBits n → Bool,
        ocRealSign (g V x) * ocRealSign (g V x') = -(ocRealSign (V x) * ocRealSign (V x')) := by
      intro V
      have h1 : g V x = Bool.not (V x) := by simp [g]
      have h2 : g V x' = V x' := by
        simp only [g]
        exact ite_eq_right (fun h => hxx h.symm)
      rw [h1, h2, g4RealSign_not, neg_mul]
    rw [ite_eq_right hxx]
    exact g4SumInvol g hinvol _ hf

/-! ## Walsh 字符正交：`∑_x χ(x,y) χ(x,y') = N·[y = y']` -/

/-- 点积在第二宗量的逐点 XOR 上乘性分解。 -/
theorem g4CharDotXor {n : ℕ} (x y z : OcBits n) :
    g4Char (g4Dot x y) * g4Char (g4Dot x z)
      = g4Char (g4Dot x (fun i => y i ^^ z i)) := by
  have hprod : ∀ w : OcBits n, g4Char (g4Dot x w) = ∏ i, g4Char (if x i && w i then 1 else 0) := by
    intro w
    rw [g4Dot]
    exact g4Char_sum _
  rw [hprod y, hprod z, hprod (fun i => y i ^^ z i), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hterm : g4Char ((if x i && y i then 1 else 0) + (if x i && z i then 1 else 0))
      = g4Char (if x i && (y i ^^ z i) then 1 else 0) := by
    apply g4Char_ext
    cases x i <;> cases y i <;> cases z i <;> decide
  rw [← hterm, g4Char_add]

/-- 字符和：`∑_x (-1)^{x·a} = N·[a = 0]`。 -/
theorem g4CharSum {n : ℕ} (a : OcBits n) :
    (∑ x : OcBits n, g4Char (g4Dot x a))
      = if a = (fun _ => false) then (Fintype.card (OcBits n) : ℝ) else 0 := by
  classical
  by_cases h0 : a = fun _ => false
  · subst h0
    have hterm : ∀ x : OcBits n, g4Char (g4Dot x (fun _ => false)) = 1 := by
      intro x
      have hz : g4Dot x (fun _ => false) = 0 := by
        unfold g4Dot
        exact Finset.sum_eq_zero fun i _ => by simp
      rw [hz, g4Char_zero]
    rw [Finset.sum_congr rfl fun x _ => hterm x, ite_eq_left rfl]
    rw [Finset.sum_const, Finset.card_univ, Nat.smul_one_eq_cast]
  · have ha : ∃ i₀ : Fin n, a i₀ = true := by
      by_contra hc
      simp only [not_exists] at hc
      apply h0
      funext i
      cases h : a i
      · rfl
      · exact absurd h (hc i)
    obtain ⟨i₀, hi₀⟩ := ha
    let g : OcBits n → OcBits n := fun x z => if z = i₀ then Bool.not (x z) else x z
    have hinvol : Function.Involutive g := by
      intro x
      funext z
      by_cases hz : z = i₀ <;> simp [g, hz, Bool.not_not]
    -- 把 g4Char (g4Dot u a) 裂解成 i₀ 点与其余的积
    have hsplit : ∀ (u : OcBits n),
        g4Char (g4Dot u a)
          = g4Char (if u i₀ && a i₀ then 1 else 0)
            * ∏ j ∈ Finset.univ.erase i₀, g4Char (if u j && a j then 1 else 0) := by
      intro u
      unfold g4Dot
      rw [g4Char_sum (fun j => if u j && a j then 1 else 0)]
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
        (fun j => g4Char (if u j && a j then 1 else 0)) (Finset.mem_univ i₀)]
    have hf : ∀ x : OcBits n,
        g4Char (g4Dot (g x) a) = -(g4Char (g4Dot x a)) := by
      intro x
      rw [hsplit (g x), hsplit x]
      have hrest : ∀ j ∈ Finset.univ.erase i₀, g x j = x j := by
        intro j hj
        have hjne : j ≠ i₀ := fun h => absurd h (Finset.mem_erase.mp hj).1
        simp [g, hjne]
      rw [Finset.prod_congr rfl fun j hj => by rw [hrest j hj]]
      have hgi : g x i₀ = Bool.not (x i₀) := by simp [g]
      rw [hgi, hi₀]
      cases h : x i₀
      · simp only [Bool.not_false, Bool.true_and, ite_true]
        norm_num [g4Char]
      · simp only [Bool.not_true, Bool.false_and]
        norm_num [g4Char]
    rw [ite_eq_right h0]
    exact g4SumInvol g hinvol _ hf

/-- Walsh 字符正交性主引理。 -/
theorem g4WalshOrth {n : ℕ} (y y' : OcBits n) :
    (∑ x : OcBits n, ocWalshChar n x y * ocWalshChar n x y')
      = if y = y' then (Fintype.card (OcBits n) : ℝ) else 0 := by
  classical
  by_cases hyy : y = y'
  · subst hyy
    have hterm : ∀ x : OcBits n,
        ocWalshChar n x y * ocWalshChar n x y = 1 := by
      intro x
      rw [g4WalshChar_eq, g4Char_mul_self]
    rw [Finset.sum_congr rfl fun x _ => hterm x, ite_eq_left rfl]
    rw [Finset.sum_const, Finset.card_univ, Nat.smul_one_eq_cast]
  · have hxor : (fun i => y i ^^ y' i) ≠ fun _ => false := by
      intro h
      exact hyy (funext fun i => by
        have h1 := congrFun h i
        simpa using h1)
    have key : ∀ x : OcBits n,
        ocWalshChar n x y * ocWalshChar n x y' = g4Char (g4Dot x (fun i => y i ^^ y' i)) := by
      intro x
      rw [g4WalshChar_eq, g4WalshChar_eq, ← g4CharDotXor]
    calc (∑ x, ocWalshChar n x y * ocWalshChar n x y')
        = ∑ x, g4Char (g4Dot x (fun i => y i ^^ y' i)) :=
          Finset.sum_congr rfl fun x _ => key x
      _ = 0 := by rw [g4CharSum, ite_eq_right hxor]
      _ = if y = y' then (Fintype.card (OcBits n) : ℝ) else 0 := by rw [ite_eq_right hyy]

/-! ## 条款 (1)：零均值与分数桥 -/

theorem g4CastNegOnePow (k : ℕ) : ((-1 : ℝ) ^ k) = g4Char k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, g4Char_add, g4Char_one]

theorem g4IntSignCast (b : Bool) : ((intSign b : ℤ) : ℝ) = ocRealSign b := by
  cases b <;> simp [intSign, ocRealSign]

theorem g4WalshSignCast {n : ℕ} (x y : OcBits n) :
    ((walshSign x y : ℤ) : ℝ) = ocWalshChar n x y := by
  have h1 : ((walshSign x y : ℤ) : ℝ)
      = ((-1 : ℤ) : ℝ) ^ (g4Dot x y) := by
    rw [walshSign, Int.cast_pow, g4Dot]
  have h2 : ((-1 : ℤ) : ℝ) = (-1 : ℝ) := by norm_num
  rw [h1, h2, g4CastNegOnePow, g4WalshChar_eq]

/-- 模型双和 `g4A`：`ocPhi` 的未归一化分子。 -/
def g4A {n : ℕ} (U V : OcBits n → Bool) : ℝ :=
  ∑ x, ∑ y, ocRealSign (U x) * ocWalshChar n x y * ocRealSign (V y)

theorem g4NumeratorCast {n : ℕ} (f g : OcBits n → Bool) :
    ((numerator f g : ℤ) : ℝ) = g4A f g := by
  have h1 : ∀ x y : OcBits n,
      ((intSign (f x) : ℤ) : ℝ) * ((walshSign x y : ℤ) : ℝ) * ((intSign (g y) : ℤ) : ℝ)
        = ocRealSign (f x) * ocWalshChar n x y * ocRealSign (g y) := by
    intro x y
    rw [g4IntSignCast (f x), g4IntSignCast (g y), g4WalshSignCast x y]
  have step : ((numerator f g : ℤ) : ℝ)
      = ∑ x, ∑ y, ocRealSign (f x) * ocWalshChar n x y * ocRealSign (g y) := by
    simp only [numerator]
    rw [Int.cast_sum]
    have hx : ∀ x : OcBits n,
        ((∑ y, intSign (f x) * walshSign x y * intSign (g y) : ℤ) : ℝ)
          = ∑ y, ocRealSign (f x) * ocWalshChar n x y * ocRealSign (g y) := by
      intro x
      rw [Int.cast_sum]
      exact Finset.sum_congr rfl fun y _ => by
        push_cast
        exact h1 x y
    exact Finset.sum_congr rfl fun x _ => hx x
  rw [step]
  rfl

theorem g4PhiEq {n : ℕ} (U V : OcBits n → Bool) :
    ocPhi n U V = g4A U V / (Real.sqrt ((2 : ℝ) ^ n) * (2 : ℝ) ^ n) := by
  have hterm : ∀ x y : OcBits n,
      ocRealSign (U x) * (ocWalshChar n x y / Real.sqrt ((2 : ℝ) ^ n)) * ocRealSign (V y)
        = ocRealSign (U x) * ocWalshChar n x y * ocRealSign (V y)
          / Real.sqrt ((2 : ℝ) ^ n) := by
    intro x y; ring
  have s1 : ∀ x : OcBits n,
      (∑ y, ocRealSign (U x) * ocWalshChar n x y * ocRealSign (V y)
          / Real.sqrt ((2 : ℝ) ^ n))
        = (∑ y, ocRealSign (U x) * ocWalshChar n x y * ocRealSign (V y))
          / Real.sqrt ((2 : ℝ) ^ n) :=
    fun x => (Finset.sum_div Finset.univ _ _).symm
  have s2 : (∑ x : OcBits n, (∑ y, ocRealSign (U x) * ocWalshChar n x y * ocRealSign (V y))
        / Real.sqrt ((2 : ℝ) ^ n))
      = (∑ x, ∑ y, ocRealSign (U x) * ocWalshChar n x y * ocRealSign (V y))
          / Real.sqrt ((2 : ℝ) ^ n) :=
    (Finset.sum_div Finset.univ _ _).symm
  unfold ocPhi g4A ocWalshKernel
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y,
    Finset.sum_congr rfl fun x _ => s1 x, s2, div_div]

theorem g4Bridge {n : ℕ} (f g : OcBits n → Bool) :
    ocPhi n f g = normalizedScore f g := by
  rw [g4PhiEq, normalizedScore, g4NumeratorCast]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-! ## 条款 (1)：零均值与分数桥（完整形式） -/

theorem g4Clause1 : ∀ (I : Type) (hI : Fintype I) (H : I → I → ℝ),
    @uniformScoreMean I hI H = 0
    ∧ ∀ (n : ℕ),
        uniformScoreMean (ocWalshKernel n) = 0
        ∧ ocUniformPhiMean n = 0
        ∧ ∀ (f g : OcBits n → Bool), ocPhi n f g = normalizedScore f g := by
  intro I hI H
  refine ⟨uniformScoreMean_eq_zero H, fun n => ⟨uniformScoreMean_eq_zero _, ?_, fun f g => g4Bridge f g⟩⟩
  rw [ocUniformPhiMean_eq_uniformScoreMean]
  exact uniformScoreMean_eq_zero _

/-! ## 条款 (2)：精确二阶矩与 Markov 尾界 -/

/-- 对角压缩引理：`∑_{x,x'} f(x,x')·[x=x']·c = c·∑_x f(x,x)`。 -/
theorem g4Diag {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (f : ι → ι → ℝ) :
    (∑ x, ∑ x', f x x' * (if x = x' then c else 0)) = c * ∑ x, f x x := by
  classical
  have h1 : ∀ x x' : ι,
      f x x' * (if x = x' then c else 0) = if x' = x then f x x' * c else 0 := by
    intro x x'
    by_cases h : x = x'
    · subst h
      simp
    · rw [ite_eq_right h, mul_zero, ite_eq_right (fun hh : x' = x => h hh.symm)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc (∑ x', f x x' * (if x = x' then c else 0))
      = ∑ x', (if x' = x then f x x' * c else 0) :=
        Finset.sum_congr rfl fun x' _ => h1 x x'
    _ = f x x * c := by
        rw [Finset.sum_ite_eq']
        simp
    _ = c * f x x := mul_comm _ _

/-- `g4B`：U 侧单和。 -/
def g4B {n : ℕ} (U : OcBits n → Bool) (y : OcBits n) : ℝ :=
  ∑ x, ocRealSign (U x) * ocWalshChar n x y

theorem g4A_eq {n : ℕ} (U V : OcBits n → Bool) :
    g4A U V = ∑ y, ocRealSign (V y) * g4B U y := by
  simp only [g4A, g4B]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

theorem g4SumVA2 {n : ℕ} (U : OcBits n → Bool) :
    (∑ V : OcBits n → Bool, (g4A U V) ^ 2)
      = (Fintype.card (OcBits n → Bool) : ℝ) * ∑ y, (g4B U y) ^ 2 := by
  classical
  have hsq : ∀ V : OcBits n → Bool, (g4A U V) ^ 2
      = ∑ y, ∑ y', (ocRealSign (V y) * g4B U y) * (ocRealSign (V y') * g4B U y') := by
    intro V
    rw [pow_two, g4A_eq, Finset.sum_mul_sum]
  have hswap : (∑ V : OcBits n → Bool, ∑ y, ∑ y',
        (ocRealSign (V y) * g4B U y) * (ocRealSign (V y') * g4B U y'))
      = ∑ y, ∑ y', (g4B U y * g4B U y')
          * (∑ V : OcBits n → Bool, ocRealSign (V y) * ocRealSign (V y')) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun V _ => by ring
  calc (∑ V, (g4A U V) ^ 2)
      = ∑ V, ∑ y, ∑ y', (ocRealSign (V y) * g4B U y) * (ocRealSign (V y') * g4B U y') :=
        Finset.sum_congr rfl fun V _ => hsq V
    _ = ∑ y, ∑ y', (g4B U y * g4B U y')
          * (if y = y' then (Fintype.card (OcBits n → Bool) : ℝ) else 0) := by
        rw [hswap]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by
          rw [g4SumTableSign y y']
    _ = (Fintype.card (OcBits n → Bool) : ℝ) * ∑ y, g4B U y * g4B U y :=
        g4Diag _ (fun y y' => g4B U y * g4B U y')
    _ = (Fintype.card (OcBits n → Bool) : ℝ) * ∑ y, (g4B U y) ^ 2 := by
        refine congrArg (HMul.hMul _) ?_
        exact Finset.sum_congr rfl fun y _ => (pow_two _).symm

theorem g4SumUB2 {n : ℕ} (y : OcBits n) :
    (∑ U : OcBits n → Bool, (g4B U y) ^ 2)
      = (Fintype.card (OcBits n → Bool) : ℝ) * (Fintype.card (OcBits n) : ℝ) := by
  classical
  have hsq : ∀ U : OcBits n → Bool, (g4B U y) ^ 2
      = ∑ x, ∑ x', (ocRealSign (U x) * ocWalshChar n x y)
          * (ocRealSign (U x') * ocWalshChar n x' y) := by
    intro U
    rw [pow_two]
    simp only [g4B]
    rw [Finset.sum_mul_sum]
  have hswap : (∑ U : OcBits n → Bool, ∑ x, ∑ x',
        (ocRealSign (U x) * ocWalshChar n x y)
          * (ocRealSign (U x') * ocWalshChar n x' y))
      = ∑ x, ∑ x', (ocWalshChar n x y * ocWalshChar n x' y)
          * (∑ U : OcBits n → Bool, ocRealSign (U x) * ocRealSign (U x')) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun U _ => by ring
  have h1 : ∀ x : OcBits n, ocWalshChar n x y * ocWalshChar n x y = 1 := by
    intro x
    rw [g4WalshChar_eq, g4Char_mul_self]
  calc (∑ U, (g4B U y) ^ 2)
      = ∑ U, ∑ x, ∑ x', (ocRealSign (U x) * ocWalshChar n x y)
          * (ocRealSign (U x') * ocWalshChar n x' y) :=
        Finset.sum_congr rfl fun U _ => hsq U
    _ = ∑ x, ∑ x', (ocWalshChar n x y * ocWalshChar n x' y)
          * (if x = x' then (Fintype.card (OcBits n → Bool) : ℝ) else 0) := by
        rw [hswap]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by
          rw [g4SumTableSign x x']
    _ = (Fintype.card (OcBits n → Bool) : ℝ) * ∑ x, ocWalshChar n x y * ocWalshChar n x y :=
        g4Diag _ (fun x x' => ocWalshChar n x y * ocWalshChar n x' y)
    _ = (Fintype.card (OcBits n → Bool) : ℝ) * (Fintype.card (OcBits n) : ℝ) := by
        rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, Finset.card_univ,
          Nat.smul_one_eq_cast]

theorem g4SumA2 {n : ℕ} :
    (∑ U : OcBits n → Bool, ∑ V : OcBits n → Bool, (g4A U V) ^ 2)
      = (Fintype.card (OcBits n → Bool) : ℝ) ^ 2 * (Fintype.card (OcBits n) : ℝ) ^ 2 := by
  classical
  calc (∑ U, ∑ V, (g4A U V) ^ 2)
      = ∑ U, ((Fintype.card (OcBits n → Bool) : ℝ) * ∑ y, (g4B U y) ^ 2) :=
        Finset.sum_congr rfl fun U _ => g4SumVA2 U
    _ = (Fintype.card (OcBits n → Bool) : ℝ) * ∑ U, ∑ y, (g4B U y) ^ 2 :=
        (Finset.mul_sum (Finset.univ : Finset (OcBits n → Bool))
          (fun U => ∑ y, (g4B U y) ^ 2) _).symm
    _ = (Fintype.card (OcBits n → Bool) : ℝ) * ∑ y, ∑ U, (g4B U y) ^ 2 := by
        rw [Finset.sum_comm]
    _ = (Fintype.card (OcBits n → Bool) : ℝ)
          * ∑ y, (Fintype.card (OcBits n → Bool) : ℝ) * (Fintype.card (OcBits n) : ℝ) := by
        refine congrArg (HMul.hMul _) ?_
        exact Finset.sum_congr rfl fun y _ => g4SumUB2 y
    _ = (Fintype.card (OcBits n → Bool) : ℝ) ^ 2 * (Fintype.card (OcBits n) : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        ring

/-- oracle 对 ↔ 表对 的显式等价。 -/
def g4OracleEquiv (n : ℕ) : OcOracle n ≃ ((OcBits n → Bool) × (OcBits n → Bool)) where
  toFun O := (O.U, O.V)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem g4SumOracle {n : ℕ} (f : OcOracle n → ℝ) :
    (∑ O : OcOracle n, f O) = ∑ U, ∑ V, f ⟨U, V⟩ := by
  rw [Fintype.sum_equiv (g4OracleEquiv n) f (fun p => f ⟨p.1, p.2⟩) (fun O => rfl)]
  rw [Fintype.sum_prod_type]

theorem g4CardOracle (n : ℕ) :
    Fintype.card (OcOracle n) = (Fintype.card (OcBits n → Bool)) ^ 2 := by
  calc Fintype.card (OcOracle n)
      = Fintype.card ((OcBits n → Bool) × (OcBits n → Bool)) :=
        Fintype.card_congr (g4OracleEquiv n)
    _ = (Fintype.card (OcBits n → Bool)) ^ 2 := by
        rw [Fintype.card_prod, ← sq]


theorem g4TablesNeZero (n : ℕ) :
    ((Fintype.card (OcBits n → Bool) : ℝ)) ^ 2 ≠ 0 := by
  have h1 : Fintype.card (OcBits n → Bool) ≠ 0 := Fintype.card_ne_zero
  exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr h1)

theorem g4PhiSq {n : ℕ} (U V : OcBits n → Bool) :
    (ocPhi n U V) ^ 2 = (g4A U V) ^ 2 / ((2 : ℝ) ^ n) ^ 3 := by
  rw [g4PhiEq, div_pow]
  have h1 : (Real.sqrt ((2 : ℝ) ^ n) * (2 : ℝ) ^ n) ^ 2 = ((2 : ℝ) ^ n) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [h1]

theorem g4SecondMoment (n : ℕ) : ocUniformPhiSecondMoment n = ((2 : ℝ) ^ n)⁻¹ := by
  have hN : (Fintype.card (OcBits n) : ℝ) = (2 : ℝ) ^ n := by
    rw [g4CardBits n, ocCastTwoPow n]
  have h2n : ((2 : ℝ) ^ n) ^ 3 ≠ 0 := by positivity
  have hT2 := g4TablesNeZero n
  unfold ocUniformPhiSecondMoment
  rw [Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => g4PhiSq U V]
  have hsplit : (∑ U : OcBits n → Bool, ∑ V : OcBits n → Bool,
        (g4A U V) ^ 2 / ((2 : ℝ) ^ n) ^ 3)
      = (∑ U : OcBits n → Bool, ∑ V : OcBits n → Bool, (g4A U V) ^ 2) / ((2 : ℝ) ^ n) ^ 3 := by
    have h1 : ∀ U : OcBits n → Bool,
        (∑ V : OcBits n → Bool, (g4A U V) ^ 2 / ((2 : ℝ) ^ n) ^ 3)
          = (∑ V : OcBits n → Bool, (g4A U V) ^ 2) / ((2 : ℝ) ^ n) ^ 3 :=
      fun U => (Finset.sum_div _ _ _).symm
    rw [Finset.sum_congr rfl fun U _ => h1 U]
    exact (Finset.sum_div _ _ _).symm
  rw [hsplit, g4SumA2, hN]
  field_simp

theorem g4Markov (n : ℕ) :
    ocDistPr (ocUniformDist n) (fun O => 3 / 5 ≤ |ocOraclePhi O|)
      ≤ 25 / 9 * ((2 : ℝ) ^ n) ⁻¹ := by
  have hC : (0 : ℝ) < (Fintype.card (OcOracle n) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero Fintype.card_ne_zero)
  -- 逐点 Markov 不等式
  have hpt : ∀ O : OcOracle n,
      (if 3 / 5 ≤ |ocOraclePhi O| then (1 : ℝ) else 0)
        ≤ 25 / 9 * (ocOraclePhi O) ^ 2 := by
    intro O
    by_cases hO : 3 / 5 ≤ |ocOraclePhi O|
    · rw [ite_eq_left hO]
      have h4 : (9 / 25 : ℝ) ≤ (ocOraclePhi O) ^ 2 := by
        rw [← sq_abs, pow_two]
        have h5 : (3 / 5 : ℝ) * (3 / 5) = 9 / 25 := by norm_num
        rw [← h5]
        exact mul_le_mul hO hO (by norm_num) (abs_nonneg _)
      have h6 : (25 / 9 : ℝ) * (9 / 25) = 1 := by norm_num
      calc (1 : ℝ) = 25 / 9 * (9 / 25) := h6.symm
        _ ≤ 25 / 9 * (ocOraclePhi O) ^ 2 :=
          mul_le_mul_of_nonneg_left h4 (by norm_num)
    · rw [ite_eq_right hO]
      positivity
  have hsum : (∑ O : OcOracle n, if 3 / 5 ≤ |ocOraclePhi O| then (1 : ℝ) else 0)
      ≤ 25 / 9 * (∑ O : OcOracle n, (ocOraclePhi O) ^ 2) := by
    calc (∑ O : OcOracle n, if 3 / 5 ≤ |ocOraclePhi O| then (1 : ℝ) else 0)
        ≤ ∑ O : OcOracle n, 25 / 9 * (ocOraclePhi O) ^ 2 :=
          Finset.sum_le_sum fun O _ => hpt O
      _ = 25 / 9 * ∑ O : OcOracle n, (ocOraclePhi O) ^ 2 :=
          (Finset.mul_sum Finset.univ _ _).symm
  have h2 : (∑ O : OcOracle n, (ocOraclePhi O) ^ 2)
      = (Fintype.card (OcOracle n) : ℝ) * ocUniformPhiSecondMoment n := by
    have hT2 := g4TablesNeZero n
    rw [g4SumOracle (fun O => (ocOraclePhi O) ^ 2), g4CardOracle, Nat.cast_pow]
    simp only [ocOraclePhi]
    unfold ocUniformPhiSecondMoment
    field_simp
  have key : ((∑ O : OcOracle n, if 3 / 5 ≤ |ocOraclePhi O| then (1 : ℝ) else 0)
      / (Fintype.card (OcOracle n) : ℝ)) ≤ 25 / 9 * ocUniformPhiSecondMoment n := by
    rw [div_le_iff₀ hC]
    nlinarith [hsum, h2]
  simp only [ocDistPr, ocUniformDist]
  refine le_trans key ?_
  rw [g4SecondMoment]

theorem g4Clause2 : ∀ (n : ℕ),
    ocUniformPhiSecondMoment n = ((2 : ℝ) ^ n)⁻¹
      ∧ ocDistPr (ocUniformDist n) (fun O => 3 / 5 ≤ |ocOraclePhi O|)
          ≤ 25 / 9 * ((2 : ℝ) ^ n)⁻¹ := by
  intro n
  exact ⟨g4SecondMoment n, g4Markov n⟩

/-! ## 条款 (3)：假设集的纯条件展开 -/

theorem g4Clause3 : ∀ (k q t n : ℕ) (D : OcDist n),
    OcForrelatedDist D k q t →
    100 * (Nat.log2 (t + 2) + 1) ≤ n →
    ∀ (m : ℕ) (wstar : OcBits m) (F₀ : OcOracleFamily m n)
      (g : OcOracleFamily m n → Prop),
      OcSigmaAcceptFun m n k q t wstar g →
      |ocDistPr D (fun O => g (ocFamilyUpdate F₀ wstar O))
        - ocDistPr (ocUniformDist n) (fun O => g (ocFamilyUpdate F₀ wstar O))|
        ≤ 1 / 100 := by
  intro k q t n D hD _ m wstar F₀ g hg
  exact hD.2.2 m wstar F₀ g hg

/-! ## 条款 (4)：分离存在性 ——半分、bent 表、极化族与两侧机器 -/

/-! ### 4.1 半分、bent 表与 Walsh 点态变换 -/

theorem g4Dot_comm {n : ℕ} (x y : OcBits n) : g4Dot x y = g4Dot y x := by
  unfold g4Dot
  exact Finset.sum_congr rfl fun i _ => by cases x i <;> cases y i <;> rfl

/-- 左半投影。 -/
def g4Left {k : ℕ} (y : OcBits (k + k)) : OcBits k := fun i => y (Fin.castAdd k i)

/-- 右半投影。 -/
def g4Right {k : ℕ} (y : OcBits (k + k)) : OcBits k := fun i => y (Fin.natAdd k i)

theorem g4Dot_split {k : ℕ} (x y : OcBits (k + k)) :
    g4Dot x y = g4Dot (g4Left x) (g4Left y) + g4Dot (g4Right x) (g4Right y) := by
  unfold g4Dot g4Left g4Right
  exact Fin.sum_univ_add _

theorem g4CharDot_split {k : ℕ} (x y : OcBits (k + k)) :
    g4Char (g4Dot x y)
      = g4Char (g4Dot (g4Left x) (g4Left y)) * g4Char (g4Dot (g4Right x) (g4Right y)) := by
  rw [g4Dot_split, g4Char_add]

/-- `OcBits (k+k) ≃ OcBits k × OcBits k` 的显式等价。 -/
def g4SplitEquiv (k : ℕ) : OcBits (k + k) ≃ (OcBits k × OcBits k) where
  toFun y := (fun i => y (Fin.castAdd k i), fun i => y (Fin.natAdd k i))
  invFun p j := if h : j.val < k then p.1 ⟨j.val, h⟩ else p.2 ⟨j.val - k, by omega⟩
  left_inv y := by
    funext j
    by_cases h : j.val < k
    · simp only [h, dite_true]
      exact congrArg y (Fin.ext rfl)
    · simp only [h, dite_false]
      refine congrArg y (Fin.ext ?_)
      show k + (j.val - k) = j.val
      omega
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext i
      have hi : ((Fin.castAdd k i).val < k) := i.isLt
      simp only [hi, dite_true]
      exact congrArg p.1 (Fin.ext rfl)
    · funext i
      have hi : ¬((Fin.natAdd k i).val < k) := by
        show ¬(k + i.val < k); omega
      simp only [hi, dite_false]
      refine congrArg p.2 (Fin.ext ?_)
      show k + i.val - k = i.val
      omega

theorem g4Left_symm {k : ℕ} (p : OcBits k × OcBits k) :
    g4Left ((g4SplitEquiv k).symm p) = p.1 :=
  congrArg Prod.fst ((g4SplitEquiv k).right_inv p)

theorem g4Right_symm {k : ℕ} (p : OcBits k × OcBits k) :
    g4Right ((g4SplitEquiv k).symm p) = p.2 :=
  congrArg Prod.snd ((g4SplitEquiv k).right_inv p)

theorem g4Sum_split {k : ℕ} (f : OcBits (k + k) → ℝ) :
    (∑ x : OcBits (k + k), f x)
      = ∑ xL : OcBits k, ∑ xR : OcBits k, f ((g4SplitEquiv k).symm (xL, xR)) := by
  rw [Fintype.sum_equiv (g4SplitEquiv k) f
        (fun p => f ((g4SplitEquiv k).symm p)) (fun x => by simp),
    Fintype.sum_prod_type]

theorem g4XorEqZero {k : ℕ} (a b : OcBits k) :
    (fun i => a i ^^ b i) = (fun _ => false) ↔ a = b := by
  constructor
  · intro h
    funext i
    have hfi := congrFun h i
    by_cases ha : a i <;> by_cases hb : b i <;> simp [ha, hb] at hfi ⊢
  · intro h
    subst h
    funext i
    cases a i <;> rfl

/-- 内积 bent 表：左半与右半的布尔内积为奇。 -/
def g4BentTable {k : ℕ} (y : OcBits (k + k)) : Bool :=
  decide (g4Dot (g4Left y) (g4Right y) % 2 = 1)

theorem g4Sign_bent {k : ℕ} (y : OcBits (k + k)) :
    ocRealSign (g4BentTable y) = g4Char (g4Dot (g4Left y) (g4Right y)) := by
  rcases Nat.mod_two_eq_zero_or_one (g4Dot (g4Left y) (g4Right y)) with h | h
  · simp [g4BentTable, g4Char, ocRealSign, h]
  · simp [g4BentTable, g4Char, ocRealSign, h]

/-- bent 表的 Walsh 点态变换：`∑_x (-1)^{x_L·x_R} (-1)^{x·y} = 2^k (-1)^{y_L·y_R}`。 -/
theorem g4BentWalsh (k : ℕ) (y : OcBits (k + k)) :
    (∑ x : OcBits (k + k),
        g4Char (g4Dot (g4Left x) (g4Right x)) * g4Char (g4Dot x y))
      = (Fintype.card (OcBits k) : ℝ) * g4Char (g4Dot (g4Left y) (g4Right y)) := by
  have hsummand : ∀ x : OcBits (k + k),
      g4Char (g4Dot (g4Left x) (g4Right x)) * g4Char (g4Dot x y)
        = g4Char (g4Dot (g4Left x) (g4Right x))
            * (g4Char (g4Dot (g4Left x) (g4Left y)) * g4Char (g4Dot (g4Right x) (g4Right y))) := by
    intro x
    rw [g4CharDot_split x y]
  rw [Finset.sum_congr rfl fun x _ => hsummand x, g4Sum_split]
  simp only [g4Left_symm, g4Right_symm]
  have hinner : ∀ (xL : OcBits k),
      (∑ xR : OcBits k,
          g4Char (g4Dot xL xR)
            * (g4Char (g4Dot xL (g4Left y)) * g4Char (g4Dot xR (g4Right y))))
        = g4Char (g4Dot xL (g4Left y))
            * (if xL = g4Right y then (Fintype.card (OcBits k) : ℝ) else 0) := by
    intro xL
    have hre : ∀ xR : OcBits k,
        g4Char (g4Dot xL xR) * (g4Char (g4Dot xL (g4Left y)) * g4Char (g4Dot xR (g4Right y)))
          = g4Char (g4Dot xL (g4Left y)) * (g4Char (g4Dot xR xL) * g4Char (g4Dot xR (g4Right y))) := by
      intro xR
      rw [g4Dot_comm xL xR]
      ring
    have hfac : (∑ xR : OcBits k,
          g4Char (g4Dot xL (g4Left y)) * (g4Char (g4Dot xR xL) * g4Char (g4Dot xR (g4Right y))))
        = g4Char (g4Dot xL (g4Left y))
            * (∑ xR : OcBits k, g4Char (g4Dot xR xL) * g4Char (g4Dot xR (g4Right y))) :=
      (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl fun xR _ => hre xR, hfac]
    refine congrArg (HMul.hMul _) ?_
    have hxo : ∀ xR : OcBits k,
        g4Char (g4Dot xR xL) * g4Char (g4Dot xR (g4Right y))
          = g4Char (g4Dot xR (fun i => xL i ^^ g4Right y i)) := by
      intro xR
      exact g4CharDotXor xR xL (g4Right y)
    rw [Finset.sum_congr rfl fun xR _ => hxo xR, g4CharSum]
    simp only [g4XorEqZero]
  rw [Finset.sum_congr rfl fun xL _ => hinner xL]
  have hdiag : (∑ xL : OcBits k,
        g4Char (g4Dot xL (g4Left y))
          * (if xL = g4Right y then (Fintype.card (OcBits k) : ℝ) else 0))
      = g4Char (g4Dot (g4Right y) (g4Left y)) * (Fintype.card (OcBits k) : ℝ) := by
    have hm : ∀ xL : OcBits k,
        g4Char (g4Dot xL (g4Left y))
            * (if xL = g4Right y then (Fintype.card (OcBits k) : ℝ) else 0)
          = if xL = g4Right y then g4Char (g4Dot xL (g4Left y)) * (Fintype.card (OcBits k) : ℝ) else 0 := by
      intro xL
      by_cases h : xL = g4Right y <;> simp [h]
    rw [Finset.sum_congr rfl fun xL _ => hm xL, Finset.sum_ite_eq']
    simp
  rw [hdiag]
  rw [g4Dot_comm]
  ring

/-! ### 4.2 bent 块与全零块的 `Φ` 值 -/

/-- bent 自配对的双和：`g4A = ((2:ℝ)^k)^3`。 -/
theorem g4A_bent (k : ℕ) :
    g4A (g4BentTable (k := k)) (g4BentTable (k := k)) = ((2 : ℝ) ^ k) ^ 3 := by
  have hterm : ∀ x y : OcBits (k + k),
      ocRealSign (g4BentTable x) * ocWalshChar (k + k) x y * ocRealSign (g4BentTable y)
        = g4Char (g4Dot (g4Left y) (g4Right y))
            * (g4Char (g4Dot (g4Left x) (g4Right x)) * g4Char (g4Dot x y)) := by
    intro x y
    rw [g4Sign_bent x, g4WalshChar_eq, g4Sign_bent y]
    ring
  have hswap : (∑ x : OcBits (k + k), ∑ y : OcBits (k + k),
        ocRealSign (g4BentTable x) * ocWalshChar (k + k) x y * ocRealSign (g4BentTable y))
      = ∑ y : OcBits (k + k), ∑ x : OcBits (k + k),
          g4Char (g4Dot (g4Left y) (g4Right y))
            * (g4Char (g4Dot (g4Left x) (g4Right x)) * g4Char (g4Dot x y)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hterm x y
  have hcardk : (Fintype.card (OcBits k) : ℝ) = (2 : ℝ) ^ k := by
    rw [g4CardBits, ocCastTwoPow]
  have hcardkk : (Fintype.card (OcBits (k + k)) : ℝ) = ((2 : ℝ) ^ k) ^ 2 := by
    rw [g4CardBits, ocCastTwoPow]
    rw [pow_add, pow_two]
  have hy : ∀ y : OcBits (k + k),
      (∑ x : OcBits (k + k),
          g4Char (g4Dot (g4Left y) (g4Right y))
            * (g4Char (g4Dot (g4Left x) (g4Right x)) * g4Char (g4Dot x y)))
        = (Fintype.card (OcBits k) : ℝ) := by
    intro y
    have hfac : (∑ x : OcBits (k + k),
          g4Char (g4Dot (g4Left y) (g4Right y))
            * (g4Char (g4Dot (g4Left x) (g4Right x)) * g4Char (g4Dot x y)))
        = g4Char (g4Dot (g4Left y) (g4Right y))
            * (∑ x : OcBits (k + k),
                g4Char (g4Dot (g4Left x) (g4Right x)) * g4Char (g4Dot x y)) :=
      (Finset.mul_sum _ _ _).symm
    rw [hfac, g4BentWalsh]
    have hs := g4Char_mul_self (g4Dot (g4Left y) (g4Right y))
    rw [mul_left_comm, hs, mul_one]
  unfold g4A
  rw [hswap, Finset.sum_congr rfl fun y _ => hy y]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hcardkk, hcardk]
  ring

/-- bent 自配对的 `Φ = 1`（超过 yes 阈值 `3/5`）。 -/
theorem g4PhiBent (k : ℕ) : ocPhi (k + k) g4BentTable g4BentTable = 1 := by
  rw [g4PhiEq, g4A_bent]
  have h1 : ((2 : ℝ) ^ (k + k)) = ((2 : ℝ) ^ k) ^ 2 := by rw [pow_add, pow_two]
  have hden : Real.sqrt ((2 : ℝ) ^ (k + k)) * (2 : ℝ) ^ (k + k) = ((2 : ℝ) ^ k) ^ 3 := by
    rw [h1, Real.sqrt_sq (by positivity)]
    ring
  rw [hden]
  exact div_self (by positivity)

/-- 全零块的 `Φ = (2^k)⁻¹ = 2^{-n/2}`（`k ≥ 7` 时低于 no 阈值 `1/100`）。 -/
theorem g4PhiZero (k : ℕ) :
    ocPhi (k + k) (fun _ => false) (fun _ => false) = ((2 : ℝ) ^ k)⁻¹ := by
  have hsign : ∀ x y : OcBits (k + k),
      ocRealSign ((fun _ => false : OcBits (k + k) → Bool) x)
          * ocWalshChar (k + k) x y
          * ocRealSign ((fun _ => false : OcBits (k + k) → Bool) y)
        = ocWalshChar (k + k) x y := by
    intro x y
    simp [ocRealSign]
  have hinner : ∀ x : OcBits (k + k),
      (∑ y : OcBits (k + k),
          ocRealSign ((fun _ => false : OcBits (k + k) → Bool) x)
            * ocWalshChar (k + k) x y
            * ocRealSign ((fun _ => false : OcBits (k + k) → Bool) y))
        = if x = (fun _ => false) then (Fintype.card (OcBits (k + k)) : ℝ) else 0 := by
    intro x
    rw [Finset.sum_congr rfl fun y _ => hsign x y]
    have hcom : (∑ y : OcBits (k + k), ocWalshChar (k + k) x y)
        = ∑ y : OcBits (k + k), g4Char (g4Dot y x) :=
      Finset.sum_congr rfl fun y _ => by rw [g4WalshChar_eq, g4Dot_comm]
    rw [hcom, g4CharSum]
  have hA : g4A (fun _ => false : OcBits (k + k) → Bool) (fun _ => false)
      = ((2 : ℝ) ^ k) ^ 2 := by
    unfold g4A
    rw [Finset.sum_congr rfl fun x _ => hinner x]
    rw [Finset.sum_ite_eq']
    simp
    rw [pow_add, pow_two]
  rw [g4PhiEq, hA]
  have h1 : ((2 : ℝ) ^ (k + k)) = ((2 : ℝ) ^ k) ^ 2 := by rw [pow_add, pow_two]
  have hden : Real.sqrt ((2 : ℝ) ^ (k + k)) * (2 : ℝ) ^ (k + k) = ((2 : ℝ) ^ k) ^ 3 := by
    rw [h1, Real.sqrt_sq (by positivity)]
    ring
  rw [hden]
  have hx : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  rw [div_eq_iff (pow_ne_zero 3 hx)]
  have h3 : ((2 : ℝ) ^ k) ^ 3 = ((2 : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ k := by ring
  rw [h3, mul_comm ((2 : ℝ) ^ k)⁻¹ _, mul_assoc, mul_inv_cancel₀ hx, mul_one]

/-! ### 4.3 极化族、语言与 BQP 侧 -/

/-- 极化族：`w 1 = true` 给 bent yes 块，否则全零 no 块。 -/
def g4Family (k : ℕ) : OcOracleFamily 2 (k + k) where
  pair := fun w => if w 1 then ⟨g4BentTable, g4BentTable⟩
    else ⟨fun _ => false, fun _ => false⟩

theorem g4Pair_true (k : ℕ) (w : OcBits 2) (h : w 1 = true) :
    (g4Family k).pair w = (⟨g4BentTable, g4BentTable⟩ : OcOracle (k + k)) := by
  simp [g4Family, h]

theorem g4Pair_false (k : ℕ) (w : OcBits 2) (h : w 1 = false) :
    (g4Family k).pair w = (⟨fun _ => false, fun _ => false⟩ : OcOracle (k + k)) := by
  simp [g4Family, h]

theorem g4OraclePhi_bent (k : ℕ) :
    ocOraclePhi (⟨g4BentTable, g4BentTable⟩ : OcOracle (k + k)) = 1 :=
  g4PhiBent k

theorem g4OraclePhi_zero (k : ℕ) :
    ocOraclePhi (⟨fun _ => false, fun _ => false⟩ : OcOracle (k + k)) = ((2 : ℝ) ^ k)⁻¹ :=
  g4PhiZero k

/-- 语言恰由 `w 1` 决定（`k ≥ 1` 保证 no 块低于 `3/5`）。 -/
theorem g4Lang (k : ℕ) (hk : 1 ≤ k) (w : OcBits 2) :
    ocLanguage (g4Family k) w ↔ w 1 = true := by
  cases h1 : w 1 with
  | true =>
    have this : ocLanguage (g4Family k) w := by
      unfold ocLanguage
      rw [g4Pair_true _ _ h1, g4OraclePhi_bent]
      norm_num
    exact ⟨fun _ => rfl, fun _ => this⟩
  | false =>
    have this : ¬ ocLanguage (g4Family k) w := by
      unfold ocLanguage
      rw [g4Pair_false _ _ h1, g4OraclePhi_zero]
      intro h2
      have hpow1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by rwa [pow_one] at hpow1
      have hinv : ((2 : ℝ) ^ k)⁻¹ ≤ (2 : ℝ)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by norm_num)).mpr hpow
      have h3 : ((2 : ℝ)⁻¹ : ℝ) < 3 / 5 := by norm_num
      linarith
    exact ⟨fun h => absurd h this, fun h => Bool.noConfusion h⟩

/-- 族极化：每块要么 yes 要么 `|Φ| ≤ 1/100`（`k ≥ 7`）。 -/
theorem g4Polarized (k : ℕ) (hk : 7 ≤ k) : ocPolarized (g4Family k) := by
  intro w
  cases h1 : w 1 with
  | true =>
    exact Or.inl ((g4Lang k (by omega) w).mpr h1)
  | false =>
    apply Or.inr
    rw [g4Pair_false _ _ h1, g4OraclePhi_zero]
    have hpow : (100 : ℝ) ≤ (2 : ℝ) ^ k :=
      le_trans (by norm_num : (100:ℝ) ≤ (2:ℝ)^7)
        (pow_le_pow_right₀ (by norm_num) hk)
    have hpos : 0 < (2 : ℝ) ^ k := by positivity
    have hinv : ((2 : ℝ) ^ k)⁻¹ ≤ (100 : ℝ)⁻¹ :=
      (inv_le_inv₀ hpos (by norm_num)).mpr hpow
    have habs : |((2 : ℝ) ^ k)⁻¹| = ((2 : ℝ) ^ k)⁻¹ :=
      abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))
    rw [habs]
    have h100 : ((100 : ℝ)⁻¹ : ℝ) = 1 / 100 := by norm_num
    rw [← h100]
    exact hinv

theorem g4MeasureProb_ket {α : Type} [Fintype α] [DecidableEq α] (i p : α) :
    Qatlib.Foundations.PureStateMath.MeasureProb (Qatlib.Foundations.PureStateMath.Ket i) {p} = if i = p then (1 : ℝ) else 0 := by
  unfold Qatlib.Foundations.PureStateMath.MeasureProb
  rw [Finset.sum_singleton, bornProb_ket]
  by_cases h : p = i
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h hh.symm)]

/-- BQP 侧：空线路直读输入位 `w 1`。 -/
def g4Machine (k : ℕ) : OcBqpMachine 2 (k + k) Bool where
  circuit := []
  start := fun w => (false, w 1)
  accept := {(false, true)}
  label := fun _ => fun _ => false
  addr := fun _ => (false, fun _ => false)

theorem g4AcceptProb (k : ℕ) (w : OcBits 2) :
    ocBqpAcceptProb 2 (k + k) (g4Machine k) (ocFamilyFun (g4Family k)) w
      = if w 1 then (1 : ℝ) else 0 := by
  unfold ocBqpAcceptProb
  simp only [g4Machine, run_nil, g4MeasureProb_ket]
  cases w 1 <;> simp

theorem g4BqpDecides (k : ℕ) (hk : 1 ≤ k) :
    OcBqpDecides 2 (k + k) (g4Machine k) (g4Family k) := by
  constructor
  · intro w hw
    have h1 : w 1 = true := (g4Lang k hk w).mp hw
    rw [g4AcceptProb, h1]
    norm_num
  · intro w hw
    by_cases h1 : w 1 = true
    · exact absurd ((g4Lang k hk w).mpr h1) hw
    · have h2 : w 1 = false := Bool.eq_false_iff.mpr h1
      rw [g4AcceptProb, h2]
      norm_num

/-! ### 4.4 PH 侧：冻结指令机读不到输入位 `w 1` -/

/-- 陷阱指令（不推进控制态，机器卡死）。 -/
def g4IsTrap (ins : OcInstr) : Bool :=
  match ins with
  | OcInstr.left | OcInstr.right | OcInstr.write _ | OcInstr.qleft | OcInstr.qright
  | OcInstr.qwrite _ => true
  | _ => false

theorem g4Cost_trap (ins : OcInstr) (c : OcCfg) (h : g4IsTrap ins = true) :
    ocInstrCost ins c = 1 := by
  cases ins <;> simp [g4IsTrap, ocInstrCost] at h ⊢

/-- 配置等价：控制态/当前位/答案位/查询带一致（工作带可以不同）。 -/
def g4CfgEqv (c d : OcCfg) : Prop :=
  c.ctrl = d.ctrl ∧ c.cur = d.cur ∧ c.ans = d.ans
    ∧ c.qlft = d.qlft ∧ c.qcur = d.qcur ∧ c.qrgt = d.qrgt

theorem g4CfgEqv_symm {c d : OcCfg} (h : g4CfgEqv c d) : g4CfgEqv d c :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

/-- 单步结果关系：同答案停机、等价续行、或双方同在陷阱态。 -/
inductive g4ResRel (M : OcProgram) : OcCfg ⊕ Bool → OcCfg ⊕ Bool → Prop
  | halt (b : Bool) : g4ResRel M (Sum.inr b) (Sum.inr b)
  | cont {c d : OcCfg} (h : g4CfgEqv c d) : g4ResRel M (Sum.inl c) (Sum.inl d)
  | trap {c d : OcCfg} (hctrl : c.ctrl = d.ctrl) (hc : g4IsTrap (M c.ctrl) = true) :
      g4ResRel M (Sum.inl c) (Sum.inl d)

theorem g4Step_trap {m n : ℕ} (M : OcProgram) (A : OcBits m × Bool × OcBits n → Bool)
    (c : OcCfg) (h : g4IsTrap (M c.ctrl) = true) :
    ∃ d : OcCfg, ocStep m n M A c = Sum.inl d ∧ d.ctrl = c.ctrl := by
  rcases hc : M c.ctrl with _|_|b|s|s|_|_|b|_|s|_|_
  · refine ⟨{c with cur := ocHead c.lft, lft := ocTail c.lft, rgt := c.cur :: c.rgt}, ?_, rfl⟩
    simp [ocStep, hc]
  · refine ⟨{c with cur := ocHead c.rgt, rgt := ocTail c.rgt, lft := c.cur :: c.lft}, ?_, rfl⟩
    simp [ocStep, hc]
  · refine ⟨{c with cur := b}, ?_, rfl⟩
    simp [ocStep, hc]
  · simp [g4IsTrap, hc] at h
  · simp [g4IsTrap, hc] at h
  · refine ⟨{c with qcur := ocHead c.qlft, qlft := ocTail c.qlft, qrgt := c.qcur :: c.qrgt}, ?_, rfl⟩
    simp [ocStep, hc]
  · refine ⟨{c with qcur := ocHead c.qrgt, qrgt := ocTail c.qrgt, qlft := c.qcur :: c.qlft}, ?_, rfl⟩
    simp [ocStep, hc]
  · refine ⟨{c with qcur := b}, ?_, rfl⟩
    simp [ocStep, hc]
  · simp [g4IsTrap, hc] at h
  · simp [g4IsTrap, hc] at h
  · simp [g4IsTrap, hc] at h
  · simp [g4IsTrap, hc] at h

theorem g4Step_rel {m n : ℕ} (M : OcProgram) (A : OcBits m × Bool × OcBits n → Bool)
    {c d : OcCfg} (h : g4CfgEqv c d) :
    g4ResRel M (ocStep m n M A c) (ocStep m n M A d) := by
  have hsym : d.ctrl = c.ctrl := h.1.symm
  rcases hc : M c.ctrl with _|_|b|s|s|_|_|b|_|s|_|_
  · simp only [ocStep, hc, hsym]
    exact g4ResRel.trap rfl (by simp [g4IsTrap, hc])
  · simp only [ocStep, hc, hsym]
    exact g4ResRel.trap rfl (by simp [g4IsTrap, hc])
  · simp only [ocStep, hc, hsym]
    exact g4ResRel.cont ⟨rfl, rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · simp only [ocStep, hc, hsym]
    exact g4ResRel.cont ⟨by rw [h.2.1], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · simp only [ocStep, hc, hsym]
    exact g4ResRel.cont ⟨rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · simp only [ocStep, hc, hsym]
    exact g4ResRel.cont ⟨rfl, h.2.1, h.2.2.1, by rw [h.2.2.2.1], by rw [h.2.2.2.1],
      by rw [h.2.2.2.2.1, h.2.2.2.2.2]⟩
  · simp only [ocStep, hc, hsym]
    exact g4ResRel.cont ⟨rfl, h.2.1, h.2.2.1, by rw [h.2.2.2.2.1, h.2.2.2.1],
      by rw [h.2.2.2.2.2], by rw [h.2.2.2.2.2]⟩
  · simp only [ocStep, hc, hsym]
    exact g4ResRel.cont ⟨rfl, h.2.1, h.2.2.1, h.2.2.2.1, rfl, h.2.2.2.2.2⟩
  · simp only [ocStep, hc, hsym]
    exact g4ResRel.cont ⟨rfl, h.2.1,
      congrArg (ocAnswer m n A) (by simp only [ocQueryList, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]),
      h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · simp only [ocStep, hc, hsym]
    exact g4ResRel.cont ⟨by rw [h.2.2.1], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · simp only [ocStep, hc, hsym]
    exact g4ResRel.halt true
  · simp only [ocStep, hc, hsym]
    exact g4ResRel.halt false

theorem g4Cost_rel (M : OcProgram) {c d : OcCfg} (e : g4CfgEqv c d) :
    ocInstrCost (M c.ctrl) c = ocInstrCost (M d.ctrl) d := by
  rcases e with ⟨e1, e2, e3, e4, e5, e6⟩
  rw [e1]
  rcases hc : M d.ctrl with _|_|_|_|_|_|_|_|_|_|_|_
  all_goals simp [ocInstrCost, e4, e6]

theorem g4Queries_rel (M : OcProgram) {c d : OcCfg} (e : g4CfgEqv c d) :
    ocInstrQueries (M c.ctrl) = ocInstrQueries (M d.ctrl) := by
  rw [e.1]

/-- 逐步对应主引理：等价初态的运行逐点同答案、同时间、同查询数。 -/
theorem g4Run_rel {m n : ℕ} (M : OcProgram) (A : OcBits m × Bool × OcBits n → Bool)
    (c d : OcCfg) (h : g4CfgEqv c d) (s : ℕ) :
    g4ResRel M (ocRun m n M A c s) (ocRun m n M A d s)
      ∧ ocTime m n M A c s = ocTime m n M A d s
      ∧ ocQueries m n M A c s = ocQueries m n M A d s := by
  induction s with
  | zero => exact ⟨g4ResRel.cont h, rfl, rfl⟩
  | succ s ih =>
    obtain ⟨hrel, htm, hq⟩ := ih
    rcases hc : ocRun m n M A c s with c₁ | b <;> rcases hd : ocRun m n M A d s with d₁ | b'
    · have hrel' : g4ResRel M (Sum.inl c₁) (Sum.inl d₁) := by rw [← hc, ← hd]; exact hrel
      have hstep : g4ResRel M (ocStep m n M A c₁) (ocStep m n M A d₁) := by
        cases hrel' with
        | cont e => exact g4Step_rel M A e
        | trap hctrl htrap =>
          obtain ⟨dc, hdc, hdcctrl⟩ := g4Step_trap M A c₁ htrap
          obtain ⟨dd, hdd, hddctrl⟩ := g4Step_trap M A d₁ (by rw [← hctrl]; exact htrap)
          rw [hdc, hdd]
          refine g4ResRel.trap ?_ ?_
          · rw [hdcctrl, hddctrl]; exact hctrl
          · rw [hdcctrl]; exact htrap
      have hcost : ocInstrCost (M c₁.ctrl) c₁ = ocInstrCost (M d₁.ctrl) d₁ := by
        cases hrel' with
        | cont e => exact g4Cost_rel M e
        | trap hctrl htrap =>
          have h1 : ocInstrCost (M c₁.ctrl) c₁ = 1 := g4Cost_trap (M c₁.ctrl) c₁ htrap
          have h2 : ocInstrCost (M d₁.ctrl) d₁ = 1 := by
            rw [← hctrl]; exact g4Cost_trap (M c₁.ctrl) d₁ htrap
          rw [h1, h2]
      have hq' : ocInstrQueries (M c₁.ctrl) = ocInstrQueries (M d₁.ctrl) := by
        cases hrel' with
        | cont e => exact g4Queries_rel M e
        | trap hctrl _ => rw [hctrl]
      have hrunC : ocRun m n M A c (s + 1) = ocStep m n M A c₁ := by simp only [ocRun, hc]
      have hrunD : ocRun m n M A d (s + 1) = ocStep m n M A d₁ := by simp only [ocRun, hd]
      refine ⟨by rw [hrunC, hrunD]; exact hstep, ?_, ?_⟩
      · simp only [ocTime, hc, hd]
        rw [htm, hcost]
      · simp only [ocQueries, hc, hd]
        rw [hq, hq']
    · exfalso
      rw [hc, hd] at hrel
      cases hrel
    · exfalso
      rw [hc, hd] at hrel
      cases hrel
    · have hrel' : g4ResRel M (Sum.inr b) (Sum.inr b') := by rw [← hc, ← hd]; exact hrel
      cases hrel'
      have hrunC : ocRun m n M A c (s + 1) = Sum.inr b := by simp only [ocRun, hc]
      have hrunD : ocRun m n M A d (s + 1) = Sum.inr b := by simp only [ocRun, hd]
      refine ⟨by rw [hrunC, hrunD]; exact g4ResRel.halt b, ?_, ?_⟩
      · simp only [ocTime, hc, hd, htm]
      · simp only [ocQueries, hc, hd, hq]

/-- 等价初态的限时接受行为一致。 -/
theorem g4Accept_eq {m n : ℕ} (M : OcProgram) (A : OcBits m × Bool × OcBits n → Bool)
    {c d : OcCfg} (h : g4CfgEqv c d) (T : ℕ) :
    OcAcceptWithinTime m n M A c T ↔ OcAcceptWithinTime m n M A d T := by
  constructor <;> rintro ⟨s, hrun, htm⟩
  · have ⟨hrel, hte, _⟩ := g4Run_rel M A c d h s
    rw [hrun] at hrel
    rcases hd : ocRun m n M A d s with d₁ | b'
    · rw [hd] at hrel; cases hrel
    · rw [hd] at hrel
      cases hrel
      exact ⟨s, hd, by rw [← hte]; exact htm⟩
  · have ⟨hrel, hte, _⟩ := g4Run_rel M A d c (g4CfgEqv_symm h) s
    rw [hrun] at hrel
    rcases hd : ocRun m n M A c s with c₁ | b'
    · rw [hd] at hrel; cases hrel
    · rw [hd] at hrel
      cases hrel
      exact ⟨s, hd, by rw [← hte]; exact htm⟩

/-- `m = 2` 初始配置的等价：只看输入第 0 位。 -/
theorem g4InitEqv2 (w w' : OcBits 2) (hww : w 0 = w' 0) (ws ws' : List (List Bool)) :
    g4CfgEqv (ocInitCfg (ocInputBits 2 w ++ ocConcat ws))
      (ocInitCfg (ocInputBits 2 w' ++ ocConcat ws')) := by
  have hhead : ∀ (u : OcBits 2) (us : List (List Bool)),
      (ocInitCfg (ocInputBits 2 u ++ ocConcat us)).cur = u 0 := by
    intro u us
    have h : (List.finRange 2).map u = [u 0, u 1] := by
      rw [show (List.finRange 2 : List (Fin 2)) = [0, 1] from by decide]
      rfl
    simp [ocInitCfg, ocInputBits, ocHead, h]
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
  rw [hhead, hhead, hww]

/-- `OcAltAccept` 在逐点等价下同真值。 -/
theorem g4Alt_congr (k : ℕ) : ∀ (ext : Bool) (Lw : ℕ) (V V' : List (List Bool) → Prop),
    (∀ ws, V ws ↔ V' ws) → (OcAltAccept ext k Lw V ↔ OcAltAccept ext k Lw V') := by
  induction k with
  | zero => intro ext Lw V V' h; cases ext <;> exact h []
  | succ k ih =>
    intro ext Lw V V' h
    cases ext with
    | true =>
      simp [OcAltAccept]
      constructor
      · rintro ⟨b, hb, hh⟩
        exact ⟨b, hb, (ih false Lw _ _ (fun ws => h (b :: ws))).mp hh⟩
      · rintro ⟨b, hb, hh⟩
        exact ⟨b, hb, (ih false Lw _ _ (fun ws => h (b :: ws))).mpr hh⟩
    | false =>
      simp [OcAltAccept]
      constructor
      · intro hh b hb
        exact (ih true Lw _ _ (fun ws => h (b :: ws))).mp (hh b hb)
      · intro hh b hb
        exact (ih true Lw _ _ (fun ws => h (b :: ws))).mpr (hh b hb)

/-- `OcAltAccept` 作用于常值谓词即该谓词。 -/
theorem g4AltConst (k : ℕ) : ∀ (ext : Bool) (Lw : ℕ) (P : Prop),
    OcAltAccept ext k Lw (fun _ => P) ↔ P := by
  induction k with
  | zero =>
    intro ext Lw P
    cases ext <;> rfl
  | succ k ih =>
    intro ext Lw P
    cases ext with
    | true =>
      have h := ih false Lw P
      simp [OcAltAccept, h]
      exact fun _ => ⟨[], by simp⟩
    | false =>
      have h := ih true Lw P
      simp [OcAltAccept, h]
      constructor
      · intro hh; exact hh [] (by simp)
      · exact fun hp _ _ => hp

/-- PH 侧核心：`m = 2` 时任何冻结程序的 Σ_k 判定都失败（读不到 `w 1`）。 -/
theorem g4NoSigmaDecides (half phk t : ℕ) (hh : 1 ≤ half) (M : OcProgram) (Lw : ℕ) :
    ¬ OcSigmaDecides 2 (half + half) phk M (ocFamilyFun (g4Family half)) Lw t
        (ocLanguage (g4Family half)) := by
  intro h
  let w0 : OcBits 2 := fun _ => false
  let w1 : OcBits 2 := fun i => decide (i = 1)
  have hw0 : w0 0 = w1 0 := by simp [w0, w1]
  have happ : OcAcceptWithinTime 2 (half + half) M (ocFamilyFun (g4Family half))
        (ocInitCfg (ocInputBits 2 w0 ++ ocConcat [])) t
      ↔ OcAcceptWithinTime 2 (half + half) M (ocFamilyFun (g4Family half))
        (ocInitCfg (ocInputBits 2 w1 ++ ocConcat [])) t :=
    g4Accept_eq M (ocFamilyFun (g4Family half)) (g4InitEqv2 w0 w1 hw0 [] []) t
  have hacc0 : ∀ ws, (fun ws : List (List Bool) =>
        OcAcceptWithinTime 2 (half + half) M (ocFamilyFun (g4Family half))
          (ocInitCfg (ocInputBits 2 w0 ++ ocConcat ws)) t) ws
        ↔ OcAcceptWithinTime 2 (half + half) M (ocFamilyFun (g4Family half))
          (ocInitCfg (ocInputBits 2 w0 ++ ocConcat [])) t := by
    intro ws
    exact g4Accept_eq M (ocFamilyFun (g4Family half)) (g4InitEqv2 w0 w0 rfl ws []) t
  have hacc1 : ∀ ws, (fun ws : List (List Bool) =>
        OcAcceptWithinTime 2 (half + half) M (ocFamilyFun (g4Family half))
          (ocInitCfg (ocInputBits 2 w1 ++ ocConcat ws)) t) ws
        ↔ OcAcceptWithinTime 2 (half + half) M (ocFamilyFun (g4Family half))
          (ocInitCfg (ocInputBits 2 w1 ++ ocConcat [])) t := by
    intro ws
    exact g4Accept_eq M (ocFamilyFun (g4Family half)) (g4InitEqv2 w1 w1 rfl ws []) t
  have hA0 : OcAltAccept true phk Lw (fun ws : List (List Bool) =>
        OcAcceptWithinTime 2 (half + half) M (ocFamilyFun (g4Family half))
          (ocInitCfg (ocInputBits 2 w0 ++ ocConcat ws)) t)
      ↔ OcAcceptWithinTime 2 (half + half) M (ocFamilyFun (g4Family half))
        (ocInitCfg (ocInputBits 2 w0 ++ ocConcat [])) t := by
    rw [g4Alt_congr phk true Lw _ _ (hacc0)]
    exact g4AltConst phk true Lw _
  have hA1 : OcAltAccept true phk Lw (fun ws : List (List Bool) =>
        OcAcceptWithinTime 2 (half + half) M (ocFamilyFun (g4Family half))
          (ocInitCfg (ocInputBits 2 w1 ++ ocConcat ws)) t)
      ↔ OcAcceptWithinTime 2 (half + half) M (ocFamilyFun (g4Family half))
        (ocInitCfg (ocInputBits 2 w1 ++ ocConcat [])) t := by
    rw [g4Alt_congr phk true Lw _ _ (hacc1)]
    exact g4AltConst phk true Lw _
  have hw01 : w0 1 = false := by simp [w0]
  have hw11 : w1 1 = true := by simp [w1]
  have hL0 : ¬ ocLanguage (g4Family half) w0 := by
    rw [g4Lang half hh w0, hw01]
    intro hc
    exact Bool.noConfusion hc
  have hL1 : ocLanguage (g4Family half) w1 := by
    rw [g4Lang half hh w1, hw11]
  have hs0 := h w0
  have hs1 := h w1
  rw [hA0] at hs0
  rw [hA1] at hs1
  have hacc : OcAcceptWithinTime 2 (half + half) M (ocFamilyFun (g4Family half))
      (ocInitCfg (ocInputBits 2 w0 ++ ocConcat [])) t :=
    happ.mpr (hs1.mpr hL1)
  exact hL0 (hs0.mp hacc)

/-! ### 4.5 条款 (4) 与完整定理 -/

theorem g4Clause4 : ∀ (k q t : ℕ),
    ∃ (m n : ℕ) (F : OcOracleFamily m n),
      100 * (Nat.log2 (t + 2) + 1) ≤ n
      ∧ ocPolarized F
      ∧ (∃ (I : Type) (hI : Fintype I) (hI' : DecidableEq I)
          (M : @OcBqpMachine m n I hI hI'),
          @OcBqpDecides m n I hI hI' M F
          ∧ QueryCount M.circuit ≤ 6
          ∧ Size M.circuit ≤ 30)
      ∧ (∀ (M : OcProgram) (Lw : ℕ),
          OcFamilyBounded m n M q t →
          ¬ OcSigmaDecides m n k M (ocFamilyFun F) Lw t (ocLanguage F)) := by
  intro k q t
  set half := 50 * (Nat.log2 (t + 2) + 1) with hhalf
  have hh1 : 1 ≤ half := by
    have h1 : 1 ≤ Nat.log2 (t + 2) + 1 := Nat.succ_le_succ (Nat.zero_le _)
    calc 1 ≤ 50 * 1 := by norm_num
      _ ≤ 50 * (Nat.log2 (t + 2) + 1) := Nat.mul_le_mul_left 50 h1
  have hh7 : 7 ≤ half := by
    have h1 : 1 ≤ Nat.log2 (t + 2) + 1 := Nat.succ_le_succ (Nat.zero_le _)
    calc 7 ≤ 50 * 1 := by norm_num
      _ ≤ 50 * (Nat.log2 (t + 2) + 1) := Nat.mul_le_mul_left 50 h1
  refine ⟨2, half + half, g4Family half, ?_, ?_, ?_, ?_⟩
  · show 100 * (Nat.log2 (t + 2) + 1) ≤ half + half
    rw [hhalf]
    have h1 : 100 * (Nat.log2 (t + 2) + 1)
        = 50 * (Nat.log2 (t + 2) + 1) + 50 * (Nat.log2 (t + 2) + 1) := by
      set x := Nat.log2 (t + 2) + 1 with hx
      omega
    exact le_of_eq h1
  · exact g4Polarized half hh7
  · refine ⟨Bool, inferInstance, inferInstance, g4Machine half, ?_, ?_, ?_⟩
    · exact g4BqpDecides half hh1
    · simp [g4Machine]
    · simp [g4Machine]
  · intro M Lw _
    exact g4NoSigmaDecides half k t hh1 M Lw

/-- G9 完整冻结类型。 -/
theorem g4 :
  (∀ (I : Type) (hI : Fintype I) (H : I → I → ℝ), @uniformScoreMean I hI H = 0
    ∧ ∀ (n : ℕ),
        uniformScoreMean (ocWalshKernel n) = 0
        ∧ ocUniformPhiMean n = 0
        ∧ ∀ (f g : OcBits n → Bool), ocPhi n f g = normalizedScore f g)
  ∧ (∀ (n : ℕ),
      ocUniformPhiSecondMoment n = ((2 : ℝ) ^ n)⁻¹
        ∧ ocDistPr (ocUniformDist n) (fun O => 3 / 5 ≤ |ocOraclePhi O|)
          ≤ 25 / 9 * ((2 : ℝ) ^ n)⁻¹)
  ∧ (∀ (k q t n : ℕ) (D : OcDist n),
      OcForrelatedDist D k q t →
      100 * (Nat.log2 (t + 2) + 1) ≤ n →
      ∀ (m : ℕ) (wstar : OcBits m) (F₀ : OcOracleFamily m n)
        (g : OcOracleFamily m n → Prop),
        OcSigmaAcceptFun m n k q t wstar g →
        |ocDistPr D (fun O => g (ocFamilyUpdate F₀ wstar O))
          - ocDistPr (ocUniformDist n) (fun O => g (ocFamilyUpdate F₀ wstar O))|
          ≤ 1 / 100)
  ∧ (∀ (k q t : ℕ),
      ∃ (m n : ℕ) (F : OcOracleFamily m n),
        100 * (Nat.log2 (t + 2) + 1) ≤ n
        ∧ ocPolarized F
        ∧ (∃ (I : Type) (hI : Fintype I) (hI' : DecidableEq I)
            (M : @OcBqpMachine m n I hI hI'),
            @OcBqpDecides m n I hI hI' M F
            ∧ QueryCount M.circuit ≤ 6
            ∧ Size M.circuit ≤ 30)
        ∧ (∀ (M : OcProgram) (Lw : ℕ),
            OcFamilyBounded m n M q t →
            ¬ OcSigmaDecides m n k M (ocFamilyFun F) Lw t (ocLanguage F))) :=
  ⟨g4Clause1, g4Clause2, g4Clause3, g4Clause4⟩

end QuantumComplexityTheory.OracleComplexityModels
