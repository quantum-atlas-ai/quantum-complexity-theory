import Mathlib.Analysis.SpecialFunctions.Sqrt
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.QueryWordCore.QueryMachinery.Oracle
import Qatlib.Concepts.WalshMoment.Forrelation.Score
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.WalshMoment.Forrelation

/-!
适用边界：旧 ocStep 移动/写入不推进控制流，start 免费读输入；不能代表标准 BQP/PH oracle 机器。
完整陈述以各定理的类型为准；与旧 Prop 的类型兼容性另行判断。
-/

/-!
# 经典 oracle 分离的 BQP/PH 机器词汇（冻结模型）

为经典 oracle 分离（Raz–Tal ECCC TR18-107, Corollary 1.5：
存在经典 oracle A 使 BQP^A ⊄ PH^A）冻结的机器与分布词汇。本文件只给
定义与平凡引理，不含完整的分离命题。

词汇口径：

* **oracle**：成对布尔函数表 `OcOracle n`（两部分 `U`、`V`，同一 `n` 位
  定义域）；族 `OcOracleFamily m n` 给每个 `m` 位标签 `w` 一对表，查询
  地址统一为 `(标签, 侧面, 地址) : OcBits m × Bool × OcBits n`（侧面
  `true` 查 `U`、`false` 查 `V`）。
* **forrelation 泛函** `ocPhi`：标准 Aaronson–Ambainis 归一化
  `Φ(U,V) = 2^{-3n/2} Σ_{x,y} Ũ(x) (−1)^{x·y} Ṽ(y)`（`true ↦ −1` 编码，
  与已验收 `realSign`/`score`/`normalizedScore` 同一约定），阈值取
  yes `Φ ≥ 3/5` / no `|Φ| ≤ 1/100`（已验收 ExactThresholds 的口径）。
* **BQP^A 机器** `OcBqpMachine`：任意有限基空间 `I × Bool` 上的计数查询
  线路（复用 `Foundations.Query.Circuit` 的 `Run`/`QueryCount`/`Size`），
  oracle 为解码地址上的 `BitOracleOn`，一次查询计一次。
* **PH 机器** `OcProgram`：显式单带指令机（工作带 + 查询带 + 答案位），
  `ask` 指令把查询带内容交给 oracle 并按 `|查询串| + 2` 计时；`Σ_k` 语言
  由 `OcAltAccept` 的 ∃/∀ 交替见证前缀加时间受限验证器定义，精确判定、
  无误差。本机自足定义，不 import 同批并行新建的任何其他复杂度模型
  模块。
* **分布抽象** `OcDist`：oracle 对上的期望泛函（无测度论）；均匀分布
  `ocUniformDist` 是具体有限平均。forrelated 分布按显式假设集
  `OcForrelatedDist`（测度公理 + 信号性质 + RT §7 平滑性的机器级形式）
  条件冻结；Raz–Tal 的 Gauss 构造满足该假设集属于后续证明义务，不在本
  模型内。

边界：本模型只支撑相对同一经典 oracle 的分离表述，不给任何无 oracle 的
BQP/PH 包含或分离结论。
-/

namespace QuantumComplexityTheory.OracleComplexityModels



/-! ## 基本编码与 forrelation 泛函 -/

/-- `n` 位比特串（`false ↦ |0⟩`；与 `Reg n`、已验收 `Bits n` 同型）。 -/
abbrev OcBits (n : ℕ) := Fin n → Bool

/-- 一对 `n` 位布尔函数表：Raz–Tal 经典 oracle 的一个块。 -/
structure OcOracle (n : ℕ) where
  /-- 第一部分表 `U`。 -/
  U : OcBits n → Bool
  /-- 第二部分表 `V`。 -/
  V : OcBits n → Bool
  deriving Fintype, DecidableEq

instance (n : ℕ) : Nonempty (OcOracle n) := ⟨⟨fun _ => false, fun _ => false⟩⟩

/-- 布尔相位符号（`true ↦ −1`，与已验收 `realSign` 同一约定）。 -/
def ocRealSign (b : Bool) : ℝ := if b then -1 else 1

/-- Walsh 字符 `(−1)^{|x∧y|}` 的实数版本：按二元内积的奇偶性取号。 -/
def ocWalshChar (n : ℕ) (x y : OcBits n) : ℝ :=
  if (∑ i : Fin n, if x i && y i then 1 else 0) % 2 = 0 then 1 else -1

/-- 归一化实 Walsh 核 `2^{-n/2} (−1)^{x·y}`。 -/
noncomputable def ocWalshKernel (n : ℕ) (x y : OcBits n) : ℝ :=
  ocWalshChar n x y / Real.sqrt ((2 : ℝ) ^ n)

/-- 标准 forrelation 泛函
`Φ(U,V) = 2^{-3n/2} Σ_{x,y} Ũ(x) (−1)^{x·y} Ṽ(y)`：
核对 `U`、`V` 的 ±1 编码求显式双重和后除以 `2^n`（核内已含 `2^{-n/2}`）。 -/
noncomputable def ocPhi (n : ℕ) (U V : OcBits n → Bool) : ℝ :=
  (∑ x : OcBits n, ∑ y : OcBits n,
      ocRealSign (U x) * ocWalshKernel n x y * ocRealSign (V y)) / ((2 : ℝ) ^ n)

/-- 一对 oracle 表上的 forrelation 泛函 `Φ(O.U, O.V)`。 -/
noncomputable def ocOraclePhi {n : ℕ} (O : OcOracle n) : ℝ := ocPhi n O.U O.V

/-- 均匀独立符号表对上 `Φ` 的有限均值：直接取已验收 `uniformScoreMean`
在模型核上的值（同一有限平均，`score` 口径由 `ocPhi_eq_score` 桥接）。 -/
noncomputable def ocUniformPhiMean (n : ℕ) : ℝ :=
  uniformScoreMean (ocWalshKernel n)

/-- 均匀独立符号表对上 `Φ²` 的有限均值（精确二阶矩的载体）。 -/
noncomputable def ocUniformPhiSecondMoment (n : ℕ) : ℝ :=
  (∑ U : OcBits n → Bool, ∑ V : OcBits n → Bool, (ocPhi n U V) ^ 2)
    / ((Fintype.card (OcBits n → Bool) : ℝ) ^ 2)

/-- 模型符号与已验收 `realSign` 一致。 -/
theorem ocRealSign_eq_realSign (b : Bool) : ocRealSign b = realSign b := by
  cases b <;> simp [ocRealSign, realSign]

/-- 自然数幂的实数强转：`↑(2^n) = (2:ℝ)^n`。 -/
theorem ocCastTwoPow (n : ℕ) : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Nat.pow_succ, Nat.cast_mul, ih, pow_succ]
      norm_num

/-- `ocPhi` 就是已验收 `score` 在模型核下的取值（同一双重和与归一化）。 -/
theorem ocPhi_eq_score (n : ℕ) (U V : OcBits n → Bool) :
    ocPhi n U V = score (ocWalshKernel n) U V := by
  have hcard : Fintype.card (OcBits n) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsum : (∑ x : OcBits n, ∑ y : OcBits n,
      ocRealSign (U x) * ocWalshKernel n x y * ocRealSign (V y))
      = ∑ i : OcBits n, ∑ j : OcBits n,
          realSign (U i) * ocWalshKernel n i j * realSign (V j) := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [ocRealSign_eq_realSign, ocRealSign_eq_realSign]
  simp only [ocPhi, score]
  rw [hcard, hsum, ocCastTwoPow]

/-- 模型均值与已验收 `uniformScoreMean` 的桥（定义即取值）。 -/
theorem ocUniformPhiMean_eq_uniformScoreMean (n : ℕ) :
    ocUniformPhiMean n = uniformScoreMean (ocWalshKernel n) := rfl
/-! ## oracle 族、语言与极化 -/

/-- 经典 oracle 族：每个 `m` 位标签 `w` 索引一对 `n` 位表。 -/
structure OcOracleFamily (m n : ℕ) where
  /-- 标签 `w` 对应的表对。 -/
  pair : OcBits m → OcOracle n

/-- 族的一致查询函数：地址 `(w, true, x)` 查 `U_w(x)`，`(w, false, x)` 查 `V_w(x)`。 -/
def ocFamilyFun {m n : ℕ} (F : OcOracleFamily m n) :
    OcBits m × Bool × OcBits n → Bool :=
  fun p => if p.2.1 then (F.pair p.1).U p.2.2 else (F.pair p.1).V p.2.2

/-- 分离语言：`w ∈ L_F` 当且仅当第 `w` 块的 forrelation 分数达到 yes 阈值。 -/
def ocLanguage {m n : ℕ} (F : OcOracleFamily m n) (w : OcBits m) : Prop :=
  (3 / 5 : ℝ) ≤ ocOraclePhi (F.pair w)

/-- 族极化：每个标签的块要么 `Φ ≥ 3/5`（yes），要么 `|Φ| ≤ 1/100`（no）。 -/
def ocPolarized {m n : ℕ} (F : OcOracleFamily m n) : Prop :=
  ∀ w : OcBits m, ocLanguage F w ∨ |ocOraclePhi (F.pair w)| ≤ 1 / 100

/-- 把族 `F` 在标签 `wstar` 处的块替换为给定表对（分布提升用的块更新）。 -/
def ocFamilyUpdate {m n : ℕ} (F : OcOracleFamily m n) (wstar : OcBits m)
    (O : OcOracle n) : OcOracleFamily m n where
  pair := fun w => if w = wstar then O else F.pair w

/-! ## oracle 对上的分布抽象 -/

/-- oracle 对上的分布抽象：期望泛函（无测度论的有限概率律载体）。 -/
structure OcDist (n : ℕ) where
  /-- 期望算子 `E[f]`。 -/
  exp : (OcOracle n → ℝ) → ℝ

/-- 分布公理：归一且保非负（由此得 `0 ≤ E[f] ≤ 1` 对指示函数成立）。 -/
def OcIsDist {n : ℕ} (D : OcDist n) : Prop :=
  D.exp (fun _ => 1) = 1 ∧ ∀ f : OcOracle n → ℝ, (∀ O, 0 ≤ f O) → 0 ≤ D.exp f

/-- 均匀分布：全部表对的等权有限平均。 -/
noncomputable def ocUniformDist (n : ℕ) : OcDist n where
  exp f := (∑ O : OcOracle n, f O) / (Fintype.card (OcOracle n) : ℝ)

open Classical in
/-- 事件概率 `Pr_D[P]`：谓词指示函数的期望。 -/
noncomputable def ocDistPr {n : ℕ} (D : OcDist n) (P : OcOracle n → Prop) : ℝ :=
  D.exp (fun O => if P O then (1 : ℝ) else 0)

/-- 均匀分布满足分布公理。 -/
theorem ocUniformDist_isDist (n : ℕ) : OcIsDist (ocUniformDist n) := by
  refine ⟨?_, ?_⟩
  · simp only [ocUniformDist]
    rw [Finset.sum_const, Finset.card_univ, Nat.smul_one_eq_cast, div_self]
    positivity
  · intro f hf
    have hnn : 0 ≤ (∑ O : OcOracle n, f O) / (Fintype.card (OcOracle n) : ℝ) := by
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact Finset.sum_nonneg fun O _ => hf O
    exact hnn

/-! ## 显式 Σ_k oracle 指令机 -/

/-- Σ_k^O 机器的指令：唯一工作带（`left/right/write/ifBit`）、查询带
（`qleft/qright/qwrite`）、oracle 询问 `ask`（答案存入答案位，`ifAns`
分支）、无条件跳转与停机。 -/
inductive OcInstr : Type
  | left
  | right
  | write (b : Bool)
  | ifBit (s : ℕ)
  | jump (s : ℕ)
  | qleft
  | qright
  | qwrite (b : Bool)
  | ask
  | ifAns (s : ℕ)
  | acc
  | rej

/-- 程序即控制态 → 指令的函数。 -/
abbrev OcProgram := ℕ → OcInstr

/-- 机器配置：控制态、工作带（头左侧逆序/当前位/右侧）、查询带、答案位。 -/
structure OcCfg where
  /-- 控制态。 -/
  ctrl : ℕ
  /-- 工作带头左侧（远离头部方向，逆序）。 -/
  lft : List Bool
  /-- 工作带当前位。 -/
  cur : Bool
  /-- 工作带头右侧。 -/
  rgt : List Bool
  /-- 查询带头左侧（逆序）。 -/
  qlft : List Bool
  /-- 查询带当前位。 -/
  qcur : Bool
  /-- 查询带头右侧。 -/
  qrgt : List Bool
  /-- 最近一次 oracle 答案位。 -/
  ans : Bool

/-- 带表头（空带读 `false`）。 -/
def ocHead (l : List Bool) : Bool := match l with | [] => false | b :: _ => b

/-- 带表尾（空带尾为空）。 -/
def ocTail (l : List Bool) : List Bool := match l with | [] => [] | _ :: t => t

/-- 查询串：查询带从头到尾读出的完整位串。 -/
def ocQueryList (c : OcCfg) : List Bool := c.qlft.reverse ++ c.qcur :: c.qrgt

/-- 从查询串解码标签部分（越界补 `false`）。 -/
def ocQueryLabel (m : ℕ) (q : List Bool) : OcBits m := fun i => q.getD i false

/-- 从查询串解码侧面位（`true` 查 `U`，`false` 查 `V`）。 -/
def ocQuerySide (m : ℕ) (q : List Bool) : Bool := q.getD m false

/-- 从查询串解码地址部分（越界补 `false`）。 -/
def ocQueryAddr (m n : ℕ) (q : List Bool) : OcBits n :=
  fun i => q.getD (m + 1 + i) false

/-- oracle 对查询串的回答：解码 `(标签, 侧面, 地址)` 后查族函数。 -/
def ocAnswer (m n : ℕ) (A : OcBits m × Bool × OcBits n → Bool) (q : List Bool) :
    Bool :=
  A (ocQueryLabel m q, ocQuerySide m q, ocQueryAddr m n q)

/-- 单步：停机指令给出终答，其余按指令更新配置（控制态默认 `+1`）。 -/
def ocStep (m n : ℕ) (M : OcProgram) (A : OcBits m × Bool × OcBits n → Bool)
    (c : OcCfg) : OcCfg ⊕ Bool :=
  match M c.ctrl with
  | OcInstr.acc => Sum.inr true
  | OcInstr.rej => Sum.inr false
  | OcInstr.left =>
      Sum.inl { c with cur := ocHead c.lft, lft := ocTail c.lft, rgt := c.cur :: c.rgt }
  | OcInstr.right =>
      Sum.inl { c with cur := ocHead c.rgt, rgt := ocTail c.rgt, lft := c.cur :: c.lft }
  | OcInstr.write b => Sum.inl { c with cur := b }
  | OcInstr.ifBit s => Sum.inl { c with ctrl := if c.cur then s else c.ctrl + 1 }
  | OcInstr.jump s => Sum.inl { c with ctrl := s }
  | OcInstr.qleft =>
      Sum.inl { c with qcur := ocHead c.qlft, qlft := ocTail c.qlft, qrgt := c.qcur :: c.qrgt }
  | OcInstr.qright =>
      Sum.inl { c with qcur := ocHead c.qrgt, qrgt := ocTail c.qrgt, qlft := c.qcur :: c.qlft }
  | OcInstr.qwrite b => Sum.inl { c with qcur := b }
  | OcInstr.ask =>
      Sum.inl
        { c with ans := ocAnswer m n A (ocQueryList c), ctrl := c.ctrl + 1 }
  | OcInstr.ifAns s => Sum.inl { c with ctrl := if c.ans then s else c.ctrl + 1 }

/-- 逐步执行 `t` 步：停机后答案保持。 -/
def ocRun (m n : ℕ) (M : OcProgram) (A : OcBits m × Bool × OcBits n → Bool)
    (c : OcCfg) : ℕ → OcCfg ⊕ Bool
  | 0 => Sum.inl c
  | t + 1 =>
      match ocRun m n M A c t with
      | Sum.inr b => Sum.inr b
      | Sum.inl c' => ocStep m n M A c'

/-- 指令费用：`ask` 计 `|查询串| + 2`（地址读入与答案写出收费），其余计 1。 -/
def ocInstrCost (ins : OcInstr) (c : OcCfg) : ℕ :=
  match ins with
  | OcInstr.ask => (c.qlft.length + 1 + c.qrgt.length) + 2
  | _ => 1

/-- 指令查询计数：`ask` 计 1 次，其余 0。 -/
def ocInstrQueries (ins : OcInstr) : ℕ :=
  match ins with
  | OcInstr.ask => 1
  | _ => 0

/-- 前 `t` 步累计收费时间（停机后冻结）。 -/
def ocTime (m n : ℕ) (M : OcProgram) (A : OcBits m × Bool × OcBits n → Bool)
    (c : OcCfg) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
      match ocRun m n M A c t with
      | Sum.inr _ => ocTime m n M A c t
      | Sum.inl c' => ocTime m n M A c t + ocInstrCost (M c'.ctrl) c'

/-- 前 `t` 步累计 oracle 查询次数（停机后冻结）。 -/
def ocQueries (m n : ℕ) (M : OcProgram) (A : OcBits m × Bool × OcBits n → Bool)
    (c : OcCfg) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
      match ocRun m n M A c t with
      | Sum.inr _ => ocQueries m n M A c t
      | Sum.inl c' => ocQueries m n M A c t + ocInstrQueries (M c'.ctrl)

/-- 输入标签 `w` 的带编码。 -/
def ocInputBits (m : ℕ) (w : OcBits m) : List Bool := (List.finRange m).map w

/-- 见证位串串接（内层见证在前）。 -/
def ocConcat (ws : List (List Bool)) : List Bool := ws.foldr (· ++ ·) []

/-- 初始配置：输入与见证依序写上工作带，查询带为空，答案位 `false`。 -/
def ocInitCfg (tape : List Bool) : OcCfg where
  ctrl := 0
  lft := []
  cur := ocHead tape
  rgt := ocTail tape
  qlft := []
  qcur := false
  qrgt := []
  ans := false

/-- 自配置 `c` 出发在时间 `≤ T` 内停机（答案任意），查询数 `≤ q`。 -/
def OcHaltBounded (m n : ℕ) (M : OcProgram) (A : OcBits m × Bool × OcBits n → Bool)
    (c : OcCfg) (q T : ℕ) : Prop :=
  ∃ (b : Bool) (s : ℕ), ocRun m n M A c s = Sum.inr b
    ∧ ocTime m n M A c s ≤ T ∧ ocQueries m n M A c s ≤ q

/-- 自配置 `c` 出发在时间 `≤ T` 内停机接受。 -/
def OcAcceptWithinTime (m n : ℕ) (M : OcProgram)
    (A : OcBits m × Bool × OcBits n → Bool) (c : OcCfg) (T : ℕ) : Prop :=
  ∃ s : ℕ, ocRun m n M A c s = Sum.inr true ∧ ocTime m n M A c s ≤ T

/-- `k` 层交替见证前缀（`ext = true` 最外层为 ∃，即 Σ_k 型）：每层见证是
长度 `≤ L` 的位串，最内层谓词接收按内层到外层顺序的见证表。 -/
def OcAltAccept (ext : Bool) : ℕ → ℕ → (List (List Bool) → Prop) → Prop
  | 0, _, V => V []
  | k + 1, L, V =>
      if ext then
        ∃ b : List Bool, b.length ≤ L ∧ OcAltAccept (!ext) k L (fun ws => V (b :: ws))
      else
        ∀ b : List Bool, b.length ≤ L → OcAltAccept (!ext) k L (fun ws => V (b :: ws))

/-- 机器在一切 oracle 族、输入与见证下的 `(查询数, 时间)` 界。 -/
def OcFamilyBounded (m n : ℕ) (M : OcProgram) (q t : ℕ) : Prop :=
  ∀ (F : OcOracleFamily m n) (w : OcBits m) (ws : List (List Bool)),
    OcHaltBounded m n M (ocFamilyFun F)
      (ocInitCfg (ocInputBits m w ++ ocConcat ws)) q t

/-- Σ_k 可实现接受函数：族级机器 `M` 在界 `(q, t)` 内对输入 `wstar` 的
`Σ_k` 接受行为（作为 oracle 族的谓词）。 -/
def OcSigmaAcceptFun (m n k q t : ℕ) (wstar : OcBits m)
    (g : OcOracleFamily m n → Prop) : Prop :=
  ∃ (M : OcProgram) (Lw : ℕ),
    OcFamilyBounded m n M q t ∧
    ∀ F : OcOracleFamily m n,
      g F ↔ OcAltAccept true k Lw (fun ws =>
        OcAcceptWithinTime m n M (ocFamilyFun F)
          (ocInitCfg (ocInputBits m wstar ++ ocConcat ws)) t)

/-- `Σ_k^A` 精确判定语言 `L`：对每个输入，`Σ_k` 接受与 `L` 逐点等价。 -/
def OcSigmaDecides (m n k : ℕ) (M : OcProgram)
    (A : OcBits m × Bool × OcBits n → Bool) (Lw T : ℕ)
    (L : OcBits m → Prop) : Prop :=
  ∀ w : OcBits m,
    (OcAltAccept true k Lw (fun ws =>
      OcAcceptWithinTime m n M A
        (ocInitCfg (ocInputBits m w ++ ocConcat ws)) T)) ↔ L w

/-! ## forrelated 分布假设集（条件冻结） -/

open Classical in
/-- RT forrelated 分布的显式假设集（参数 `(k, q, t)`，`n` 由 `D` 携带）：

* 测度公理；
* 信号性质：`Pr_D[Φ ≥ 3/5] ≥ 9/10`（RT 的 Gauss 构造以高概率给出
  yes 块，此处取保守常数 `9/10`）；
* 平滑性质（RT §7 下界的机器级形式）：对每个 `Σ_k` 可实现接受函数，
  固定其余块后 `D` 与均匀分布在挑战块上的优势 `≤ 1/100`。

Raz–Tal 的 Gauss-阈值构造满足本假设集属于后续证明义务（研究残余）；
完整的分离命题只以本假设集为前提使用它，不在模型内断言其可实现。 -/
def OcForrelatedDist {n : ℕ} (D : OcDist n) (k q t : ℕ) : Prop :=
  OcIsDist D
  ∧ (9 / 10 : ℝ) ≤ ocDistPr D (fun O => 3 / 5 ≤ ocOraclePhi O)
  ∧ (∀ (m : ℕ) (wstar : OcBits m) (F₀ : OcOracleFamily m n)
      (g : OcOracleFamily m n → Prop),
      OcSigmaAcceptFun m n k q t wstar g →
      |ocDistPr D (fun O => g (ocFamilyUpdate F₀ wstar O))
        - ocDistPr (ocUniformDist n) (fun O => g (ocFamilyUpdate F₀ wstar O))|
        ≤ 1 / 100)

/-! ## BQP oracle 线路机 -/

/-- BQP^A 机器：基空间 `I × Bool` 上的计数查询线路，初始基态由输入 `w`
给出，接受集显式；`label/addr` 把基态解码为查询地址 `(标签, 侧面, 地址)`
（目标位是寄存器的 `Bool` 分量，由 `BitOracleOn` 翻转）。 -/
structure OcBqpMachine (m n : ℕ) (I : Type) [Fintype I] [DecidableEq I] where
  /-- 计数查询线路。 -/
  circuit : Circuit (I × Bool)
  /-- 输入 `w` 决定的初始基态。 -/
  start : OcBits m → (I × Bool)
  /-- 计算基测量下的接受集。 -/
  accept : Finset (I × Bool)
  /-- 基态的查询标签解码。 -/
  label : I → OcBits m
  /-- 基态的查询侧面与地址解码。 -/
  addr : I → Bool × OcBits n

/-- 机器视角的 oracle：解码地址上的 bit oracle（酉）。 -/
noncomputable def ocBqpOracle (m n : ℕ) {I : Type} [Fintype I] [DecidableEq I]
    (M : OcBqpMachine m n I) (A : OcBits m × Bool × OcBits n → Bool) :
    Matrix (I × Bool) (I × Bool) ℂ :=
  BitOracleOn (fun r => A (M.label r, (M.addr r).1, (M.addr r).2))

/-- 机器 oracle 是酉算子。 -/
theorem ocBqpOracle_unitary (m n : ℕ) {I : Type} [Fintype I] [DecidableEq I]
    (M : OcBqpMachine m n I) (A : OcBits m × Bool × OcBits n → Bool) :
    ocBqpOracle m n M A ∈ Matrix.unitaryGroup (I × Bool) ℂ :=
  bitOracleOn_unitary _

/-- 输入 `w` 下的接受概率：对机器 oracle 跑线路后测接受集。 -/
noncomputable def ocBqpAcceptProb (m n : ℕ) {I : Type} [Fintype I] [DecidableEq I]
    (M : OcBqpMachine m n I) (A : OcBits m × Bool × OcBits n → Bool)
    (w : OcBits m) : ℝ :=
  Qatlib.Foundations.PureStateMath.MeasureProb (Run (ocBqpOracle m n M A) M.circuit (Qatlib.Foundations.PureStateMath.Ket (M.start w))) M.accept

/-- BQP^A 双侧错误判定语言 `L_F`：yes 侧接受概率 `≥ 2/3`，no 侧 `≤ 1/3`。 -/
def OcBqpDecides (m n : ℕ) {I : Type} [Fintype I] [DecidableEq I]
    (M : OcBqpMachine m n I) (F : OcOracleFamily m n) : Prop :=
  (∀ w : OcBits m, ocLanguage F w → (2 / 3 : ℝ) ≤ ocBqpAcceptProb m n M (ocFamilyFun F) w)
  ∧ (∀ w : OcBits m, ¬ ocLanguage F w → ocBqpAcceptProb m n M (ocFamilyFun F) w ≤ 1 / 3)

end QuantumComplexityTheory.OracleComplexityModels
