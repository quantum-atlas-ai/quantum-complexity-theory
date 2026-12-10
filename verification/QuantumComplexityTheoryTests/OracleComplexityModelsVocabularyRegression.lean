import QuantumComplexityTheory.BQPPH.OracleComplexityModels
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.WalshMoment.Forrelation

/-!
经典 oracle 分离模型词汇的持久消费者：forrelation 符号与 Walsh 字符
的显式值、n=0 退化维的核与泛函、模型符号/泛函与已验收结果的桥定理消费、
oracle 族的查询/更新语义、显式指令机的 write/ask/acc 执行、计费与查询计数、
交替接受谓词端点、均匀分布公理与事件概率、BQP oracle 酉性定理、
m=0 族极化实例。
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumComplexityTheoryTests.OracleComplexityModelsVocabularyRegression

open QuantumComplexityTheory.OracleComplexityModels
open scoped Classical BigOperators

-- 相位符号与 Walsh 字符的显式值。
example : ocRealSign true = -1 := rfl

example : ocRealSign false = 1 := rfl

example : ocWalshChar 2 ![true, true] ![false, true] = -1 := rfl

example : ocWalshChar 2 ![true, false] ![true, true] = -1 := rfl

example : ocWalshChar 2 ![true, false] ![false, true] = 1 := rfl

-- n = 0 退化维：全空表对上泛函 Φ = 1（符号全 +、核为 1、归一化 1）。
example : ocPhi 0 (fun _ => false) (fun _ => false) = 1 := by
  simp [ocPhi, ocWalshKernel, ocWalshChar, ocRealSign]

-- 模型符号/幂/泛函与已验收口径的桥定理消费。
example (b : Bool) : ocRealSign b = Qatlib.Concepts.WalshMoment.Forrelation.realSign b :=
  ocRealSign_eq_realSign b

example : ((2 ^ 10 : ℕ) : ℝ) = (2 : ℝ) ^ 10 := by rw [ocCastTwoPow]

example (U V : OcBits 2 → Bool) : ocPhi 2 U V
    = Qatlib.Concepts.WalshMoment.Forrelation.score (ocWalshKernel 2) U V :=
  ocPhi_eq_score 2 U V

-- oracle 族查询：侧面位选择 U/V 分支。
example (U0 V0 : OcBits 2 → Bool) (w : OcBits 1) (x : OcBits 2) :
    ocFamilyFun (⟨fun _ => ⟨U0, V0⟩⟩ : OcOracleFamily 1 2) (w, true, x) = U0 x := by
  simp [ocFamilyFun]

example (U0 V0 : OcBits 2 → Bool) (w : OcBits 1) (x : OcBits 2) :
    ocFamilyFun (⟨fun _ => ⟨U0, V0⟩⟩ : OcOracleFamily 1 2) (w, false, x) = V0 x := by
  simp [ocFamilyFun]

-- 族更新在目标标签处给出新表对。
example (F : OcOracleFamily 2 2) (wstar : OcBits 2) (O : OcOracle 2) :
    (ocFamilyUpdate F wstar O).pair wstar = O := by
  simp [ocFamilyUpdate]

-- 显式指令机：jump/acc 两步程序（冻结语义下 write/left/right/qleft/qright/qwrite
-- 不推进控制态，可停机程序用 jump/ifBit/ask/acc 组合控制转移）。
def ocJumpAcc : OcProgram := fun s =>
  match s with
  | 0 => OcInstr.jump 1
  | _ => OcInstr.acc

example : ocRun 0 0 ocJumpAcc (fun _ => true) (ocInitCfg []) 2 = Sum.inr true := rfl

example : ocTime 0 0 ocJumpAcc (fun _ => true) (ocInitCfg []) 2 = 2 := rfl

example : ocQueries 0 0 ocJumpAcc (fun _ => true) (ocInitCfg []) 2 = 0 := rfl

-- ifBit 在当前位 false 时顺移控制态（else 支 +1），两步停机。
def ocIfBitAcc : OcProgram := fun s =>
  match s with
  | 0 => OcInstr.ifBit 5
  | _ => OcInstr.acc

example : ocRun 0 0 ocIfBitAcc (fun _ => true) (ocInitCfg []) 2 = Sum.inr true := rfl

example : ocTime 0 0 ocIfBitAcc (fun _ => true) (ocInitCfg []) 2 = 2 := rfl

-- write 不改控制态：固定 write 程序是配置不动点，百步后仍在同一配置
-- （冻结语义回归钉住）。
def ocWriteLoop : OcProgram := fun _ => OcInstr.write true

example : ocRun 0 0 ocWriteLoop (fun _ => true) (ocInitCfg []) 100 = Sum.inl
    { ctrl := 0, lft := [], cur := true, rgt := [], qlft := [], qcur := false, qrgt := [], ans := false } := rfl

example : ocTime 0 0 ocWriteLoop (fun _ => true) (ocInitCfg []) 100 = 100 := rfl

example : ocQueries 0 0 ocWriteLoop (fun _ => true) (ocInitCfg []) 100 = 0 := rfl

-- ask/acc 程序：查询计费 |查询串|+2、答案写入与查询计数。
def ocAskAcc : OcProgram := fun s =>
  match s with
  | 0 => OcInstr.ask
  | _ => OcInstr.acc

example : ocRun 0 0 ocAskAcc (fun _ => true) (ocInitCfg []) 2 = Sum.inr true := rfl

example : ocTime 0 0 ocAskAcc (fun _ => true) (ocInitCfg []) 2 = 4 := rfl

example : ocQueries 0 0 ocAskAcc (fun _ => true) (ocInitCfg []) 2 = 1 := rfl

-- 查询串与地址解码：侧面位选 U、地址越界补 false。
example : ocAnswer 1 1 (fun p => p.2.1) [true, true, false] = true := by decide

example : ocAnswer 1 1 (fun p => p.2.2 0) [true, false, false] = false := by decide

example : ocQueryList
    { ctrl := 0, lft := [], cur := false, rgt := [], qlft := [true], qcur := false,
      qrgt := [true], ans := false } = [true, false, true] := rfl

-- 交替接受谓词：一层 ∃ 的平凡真与全假端点。
example : OcAltAccept true 1 0 (fun _ => True) := by
  refine ⟨[], by simp, ?_⟩
  trivial

example : ¬ OcAltAccept true 1 0 (fun _ => False) := by
  intro h
  obtain ⟨_, _, h2⟩ := h
  exact h2

-- 均匀分布：公理成立（定理消费）、全事件概率为 1。
example (n : ℕ) : OcIsDist (ocUniformDist n) := ocUniformDist_isDist n

example (n : ℕ) : ocDistPr (ocUniformDist n) (fun _ => True) = 1 := by
  simp only [ocDistPr, ocUniformDist, ite_true]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  exact div_self (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero))

-- m = 0 族：唯一标签块 Φ = 1，极化条件的 yes 分支成立。
example : ocPolarized (⟨fun _ => ⟨fun _ => false, fun _ => false⟩⟩ : OcOracleFamily 0 0) := by
  intro w
  left
  simp only [ocLanguage, ocOraclePhi, ocPhi, ocWalshKernel, ocWalshChar, ocRealSign]
  norm_num

#print axioms ocRealSign_eq_realSign
#print axioms ocCastTwoPow
#print axioms ocPhi_eq_score
#print axioms ocUniformDist_isDist
#print axioms ocBqpOracle_unitary

end QuantumComplexityTheoryTests.OracleComplexityModelsVocabularyRegression
