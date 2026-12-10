import Qatlib.Concepts.QmaCompleteness.HistoryHam.QmaCompleteness
import QuantumComplexityTheory.BQPPH.OracleComplexityModels
import Qatlib.Concepts.QmaCompleteness.HistoryHam.QmaCompletenessCounterexamples
import Qatlib.Concepts.QmaCompleteness.HistoryHam.QmaCompletenessEnergy
import Qatlib.Concepts.QmaCompleteness.HistoryHam.QmaCompletenessVerifier
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QmaCompleteness.HistoryHam
open Qatlib.Concepts.WalshMoment.Forrelation

/-!
Strict consumers for the goals G7, G9, G13 and G16 of the quantum PCP and oracle
separation models; they are not statements about the original research endpoints.

G7/G9/G13/G16 below are complete literal Prop copies of the fixed statements;
only the declaration namespace changes.
G7/G13/G16 are NEGATIVE bindings: they diagnose defective legacy models.
G9 is an exact legacy-model positive binding ONLY: its PH machine cannot advance
past tape-motion/write instructions, and its BQP start map reads input for free.
Consequently it does not discharge the goal G9.
The finite rounded FK NO bound is a genuine positive auxiliary result.
-/


open QuantumComplexityTheory.OracleComplexityModels


open QuantumComplexityTheory.BQPPH

namespace Qatlib.Tests.Wave05QmaOracleAbsorption

set_option autoImplicit false

/- Complete proposition of goal G7. -/
def Expected.G7 : Prop :=
  -- (1) 通用均匀模型桥：任意 (2/3, 1/3) 验证者的保见证 MW 放大。
  (∀ (Lyes Lno : List Bool → Prop) (V : QmaVerifier),
      -- 完备性/可靠性 gap：yes 上 ∃ 见证 ≥ 2/3 接受，no 上 ∀ 见证 ≤ 1/3 接受。
      (∀ x : List Bool, Lyes x →
        ∃ ψ : Qatlib.Foundations.PureStateMath.QState (Reg (V.witnessQubits x.length)),
          Qatlib.Foundations.PureStateMath.Normalized ψ ∧ 2 / 3 ≤ qmaAcceptProb V x ψ) →
      (∀ x : List Bool, Lno x →
        ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg (V.witnessQubits x.length)), Qatlib.Foundations.PureStateMath.Normalized ψ →
          qmaAcceptProb V x ψ ≤ 1 / 3) →
      ∀ k : ℕ,
        ∃ V' : QmaVerifier,
          -- 同一 witness 寄存器（宽度逐输入长度一致；`V'` 读同一见证）。
          (∀ mₓ : ℕ, V'.witnessQubits mₓ = V.witnessQubits mₓ) ∧
          -- MW 结构：`V'` 的干净接受概率逐点等于 `V` 的交替测量二项尾形态
          -- （每轮两投影 P / P_init；`64k+64` 轮、阈值 `16k+16`）。
          (qmaMwRealizes V V' (64 * k + 64) (16 * k + 16)) ∧
          -- completeness：同一消息寄存器上存在见证，误差 ≤ 2^{-k}。
          (∀ x : List Bool, Lyes x →
            ∃ ψ : Qatlib.Foundations.PureStateMath.QState (Reg (V'.witnessQubits x.length)), Qatlib.Foundations.PureStateMath.Normalized ψ ∧
              1 - ((2 : ℝ)⁻¹) ^ k ≤ qmaCleanAcceptProb V' x ψ) ∧
          -- soundness：任意见证误差 ≤ 2^{-k}。
          (∀ x : List Bool, Lno x →
            ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg (V'.witnessQubits x.length)), Qatlib.Foundations.PureStateMath.Normalized ψ →
              qmaCleanAcceptProb V' x ψ ≤ ((2 : ℝ)⁻¹) ^ k) ∧
          -- 门数多项式计费（显式常数存在量词，`(k+1)^2 · poly`）。
          (∃ c : ℕ, ∀ x : List Bool,
            (V'.program x).length
              ≤ c * ((k + 1) ^ 2 * ((V.program x).length + V.auxQubits x.length + 16) + 1)) ∧
          -- bit-time 多项式计费（程序描述位长 × 寄存器规模）。
          (∃ c : ℕ, ∀ x : List Bool,
            qmaProgramBits V' x
              ≤ c * ((k + 1) ^ 2 * ((V.program x).length + V.auxQubits x.length + 16)
                * (qmaRegisterSize V x.length + 1) + 1)))
  -- (2) Forrelation 算子链在均匀模型中的实现（复用已验实例，不重发）。
  ∧ (∀ (n : ℕ) (S U : Reg n → Bool),
      ∃ (Vf : QmaVerifier) (c : ℕ) (hw : ∀ mₓ : ℕ, Vf.witnessQubits mₓ = n),
        -- 常数程序（S, U 硬编；规模界由 `QmaVerifier.sizeBound` 以 k = 0 满足）。
        (∀ x : List Bool, (Vf.program x).length ≤ c) ∧
        -- 接受概率逐点等于算子链的见证质量 `forrWitnessMass n S U ψ`。
        (∀ (x : List Bool) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)),
          qmaAcceptProbW Vf n hw x ψ = forrWitnessMass n S U ψ))

/- Complete proposition of goal G9. -/
def Expected.G9 : Prop :=
  -- (1) 零均值：一般核的已验收 Claim 6.1 + 模型核实例化 + 分数桥。
  (∀ (I : Type) (hI : Fintype I) (H : I → I → ℝ), @uniformScoreMean I hI H = 0
    ∧ ∀ (n : ℕ),
        uniformScoreMean (ocWalshKernel n) = 0
        ∧ ocUniformPhiMean n = 0
        ∧ ∀ (f g : OcBits n → Bool), ocPhi n f g = normalizedScore f g)
  -- (2) 精确二阶矩恒等式与 Markov 均匀尾界。
  ∧ (∀ (n : ℕ),
      ocUniformPhiSecondMoment n = ((2 : ℝ) ^ n)⁻¹
        ∧ ocDistPr (ocUniformDist n) (fun O => 3 / 5 ≤ |ocOraclePhi O|)
          ≤ 25 / 9 * ((2 : ℝ) ^ n)⁻¹)
  -- (3) 条件形式的 Σ_k 不可区分：显式假设集 + 资源-维数前提。
  ∧ (∀ (k q t n : ℕ) (D : OcDist n),
      OcForrelatedDist D k q t →
      100 * (Nat.log2 (t + 2) + 1) ≤ n →
      ∀ (m : ℕ) (wstar : OcBits m) (F₀ : OcOracleFamily m n)
        (g : OcOracleFamily m n → Prop),
        OcSigmaAcceptFun m n k q t wstar g →
        |ocDistPr D (fun O => g (ocFamilyUpdate F₀ wstar O))
          - ocDistPr (ocUniformDist n) (fun O => g (ocFamilyUpdate F₀ wstar O))|
          ≤ 1 / 100)
  -- (4) 无条件分离存在性：极化族上 BQP 判定、Σ_k 全体失败。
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
            ¬ OcSigmaDecides m n k M (ocFamilyFun F) Lw t (ocLanguage F)))

/- Complete proposition of goal G13. -/
def Expected.G13 : Prop :=
  ∀ C : QmaHistoryCircuit,
    -- (1) YES 向：接受见证 ⟹ 存在归一历史态使舍入哈密顿量能量
    --     ≤ (1-a)/(m+1) + 2^{-(n+m+2)}。
    (∀ a : ℝ,
      (∃ φ : Qatlib.Foundations.PureStateMath.QState (Reg C.qubits), QmaInitLegal C φ ∧ Qatlib.Foundations.PureStateMath.Normalized φ ∧
        a ≤ qmaHistoryAcceptProb C φ) →
      ∃ η : Qatlib.Foundations.PureStateMath.QState (Fin (C.gates.length + 1) × Reg C.qubits), Qatlib.Foundations.PureStateMath.Normalized η ∧
        qmaEnergy (qmaHistoryHamiltonian C
          (qmaRoundedGates C (3 * (C.qubits + C.gates.length) + 64))) η
          ≤ (1 - a) / (C.gates.length + 1)
            + qmaTiny (C.qubits + C.gates.length + 2))
    -- (2) NO 向：全拒绝裕度（唯一前提）⟹ 一切归一态能量
    --     ≥ (1-2ε)/(2^{10}(m+1)^3) - 2^{-(n+m+2)}。
    ∧ (∀ ε : ℝ,
      (∀ φ : Qatlib.Foundations.PureStateMath.QState (Reg C.qubits), QmaInitLegal C φ → Qatlib.Foundations.PureStateMath.Normalized φ →
        qmaHistoryAcceptProb C φ ≤ ε) →
      ∀ η : Qatlib.Foundations.PureStateMath.QState (Fin (C.gates.length + 1) × Reg C.qubits), Qatlib.Foundations.PureStateMath.Normalized η →
        (1 - 2 * ε) / (2 ^ 10 * (C.gates.length + 1) ^ 3)
          - qmaTiny (C.qubits + C.gates.length + 2)
          ≤ qmaEnergy (qmaHistoryHamiltonian C
              (qmaRoundedGates C (3 * (C.qubits + C.gates.length) + 64))) η)
    -- (3) 局域性：每项时钟腿 ≤ 2、工作腿 ≤ 2（门元数 ≤ 2，+2 为时钟腿），
    --     且支撑外恒等（`qmaActsOn`）。
    ∧ (∀ t ∈ qmaHistoryTerms C (qmaRoundedGates C (3 * (C.qubits + C.gates.length) + 64)),
        qmaActsOn C.qubits C.gates.length t.matrix t.clockSupport t.workSupport
          ∧ t.clockSupport.card ≤ 2 ∧ t.workSupport.card ≤ 2)
    -- (4) 项范数：逐矩阵元绝对值 ≤ 1（显式常数）。
    ∧ (∀ t ∈ qmaHistoryTerms C (qmaRoundedGates C (3 * (C.qubits + C.gates.length) + 64)),
        ∀ p : Fin (C.gates.length + 1) × Reg C.qubits,
          ∀ q : Fin (C.gates.length + 1) × Reg C.qubits, ‖t.matrix p q‖ ≤ 1)
    -- (5) 二进有限精度：全部项矩阵元为 `b+2` 位二进有理数（`b = 3(n+m)+64`）。
    ∧ (∀ t ∈ qmaHistoryTerms C (qmaRoundedGates C (3 * (C.qubits + C.gates.length) + 64)),
        ∀ p : Fin (C.gates.length + 1) × Reg C.qubits,
          ∀ q : Fin (C.gates.length + 1) × Reg C.qubits,
            qmaIsDyadic (3 * (C.qubits + C.gates.length) + 64 + 2) (t.matrix p q))
    -- (6) poly-size 输出计费：项数 ≤ m + n + 1（配合 (3)(5) 的局部描述）。
    ∧ (qmaHistoryTerms C (qmaRoundedGates C (3 * (C.qubits + C.gates.length) + 64))).length
        ≤ C.gates.length + C.qubits + 1

/- Complete proposition of goal G16. -/
def Expected.G16 : Prop :=
  -- (1) 成员性：3-local 逆多项式 gap 语言 ∈ promise-QMA（Hadamard-test 型）。
  InPromiseQMA (LhYesBits 3) (LhNoBits 3)
  -- (2) 硬度：任意 promise-QMA 语言多项式归约到同一语言。
  ∧ (∀ (Lyes Lno : List Bool → Prop), InPromiseQMA Lyes Lno →
      ∃ (red : List Bool → LhEncoding) (c : ℕ),
        -- 归约输出为合法 3-局部埃尔米特编码。
        (∀ x : List Bool, lhLocal 3 (red x) ∧ lhHermitian (red x)) ∧
        -- 输出规模与位宽多项式计费（显式常数与次数存在量词）。
        (∀ x : List Bool, (red x).terms.length ≤ c * (x.length + 1) ^ c + c) ∧
        (∀ x : List Bool, (red x).width ≤ c * (x.length + 1) ^ c + c) ∧
        -- 正确性：yes → 位串层 yes（λ_min ≤ 0），no → 位串层 no
        --（λ_min ≥ 1/(2^{20}·(N+1)^4)），与 (1) 的阈值匹配。
        (∀ x : List Bool, Lyes x → LhYesBits 3 (lhToBits (red x))) ∧
        (∀ x : List Bool, Lno x → LhNoBits 3 (lhToBits (red x))))

/- Negative contracts are not solved natural theorems. -/
example : ¬ Expected.G7 := clause1_clause_counter
theorem legacyG13Refuted : ¬ Expected.G13 := by
  intro h
  exact clause2_counter_clause5 (fun C => (((h C).2).2).2.2.1)

theorem legacyG16Refuted : ¬ Expected.G16 := by
  intro h
  exact clause3_counter_clause1 h.1

example : ¬ Expected.G13 := legacyG13Refuted
example : ¬ Expected.G16 := legacyG16Refuted

/- LEGACY-MODEL ONLY. This must not satisfy the natural Raz–Tal research goal. -/
example : Expected.G9 := g4

/- Concrete evidence that the frozen classical machine cannot execute right; acc.
After two charged steps it has moved twice, still at control state zero. -/
private def rightThenAccept : OcProgram
  | 0 => OcInstr.right
  | _ + 1 => OcInstr.acc

example : ocStep 2 2 rightThenAccept (fun _ => false) (ocInitCfg [false, true]) =
    Sum.inl { ctrl := 0, lft := [false], cur := true, rgt := [], qlft := [], qcur := false, qrgt := [], ans := false } := rfl

example : ocRun 2 2 rightThenAccept (fun _ => false) (ocInitCfg [false, true]) 2 =
    Sum.inl { ctrl := 0, lft := [true, false], cur := false, rgt := [], qlft := [], qcur := false, qrgt := [], ans := false } := rfl

example : ocTime 2 2 rightThenAccept (fun _ => false) (ocInitCfg [false, true]) 2 = 2 := rfl
example : ocQueries 2 2 rightThenAccept (fun _ => false) (ocInitCfg [false, true]) 2 = 0 := rfl

/- All six tape mutation instructions leave the control state unchanged.
These are semantic checks of the legacy model, not assertions about real PH. -/
example (c : OcCfg) : ocStep 2 2 (fun _ => OcInstr.write true) (fun _ => false) c =
    Sum.inl { c with cur := true } := rfl
example (c : OcCfg) : ocStep 2 2 (fun _ => OcInstr.qwrite true) (fun _ => false) c =
    Sum.inl { c with qcur := true } := rfl
example (c : OcCfg) : ocStep 2 2 (fun _ => OcInstr.left) (fun _ => false) c =
    Sum.inl { c with cur := ocHead c.lft, lft := ocTail c.lft, rgt := c.cur :: c.rgt } := rfl
example (c : OcCfg) : ocStep 2 2 (fun _ => OcInstr.qleft) (fun _ => false) c =
    Sum.inl { c with qcur := ocHead c.qlft, qlft := ocTail c.qlft, qrgt := c.qcur :: c.qrgt } := rfl
example (c : OcCfg) : ocStep 2 2 (fun _ => OcInstr.qright) (fun _ => false) c =
    Sum.inl { c with qcur := ocHead c.qrgt, qrgt := ocTail c.qrgt, qlft := c.qcur :: c.qlft } := rfl

/- In contrast, the alleged BQP side is a zero-gate, zero-query direct read of
input index 1 through its unrestricted start map. -/
example (k : ℕ) : (g4Machine k).circuit = [] := rfl
example (k : ℕ) : QueryCount (g4Machine k).circuit = 0 := rfl
example (k : ℕ) : Size (g4Machine k).circuit = 0 := rfl
example (k : ℕ) (w : OcBits 2) : (g4Machine k).start w = (false, w 1) := rfl

private def secondOnly : OcBits 2 := fun i => decide (i.val = 1)
example : ocBqpAcceptProb 2 (1 + 1) (g4Machine 1) (ocFamilyFun (g4Family 1))
    secondOnly = 1 := by
  rw [g4AcceptProb]
  rfl
example : ocBqpAcceptProb 2 (1 + 1) (g4Machine 1) (ocFamilyFun (g4Family 1))
    (fun _ => false) = 0 := by
  rw [g4AcceptProb]
  rfl

/- Exact full-type consumption of the PH indistinguishability artifact: the
initial relation ignores the second input bit and all witness-list differences. -/
example (w w' : OcBits 2) (hww : w 0 = w' 0) (ws ws' : List (List Bool)) :
    g4CfgEqv (ocInitCfg (ocInputBits 2 w ++ ocConcat ws))
      (ocInitCfg (ocInputBits 2 w' ++ ocConcat ws')) := g4InitEqv2 w w' hww ws ws'
example (half phk t : ℕ) (hh : 1 ≤ half) (M : OcProgram) (Lw : ℕ) :
    ¬ OcSigmaDecides 2 (half + half) phk M (ocFamilyFun (g4Family half)) Lw t
      (ocLanguage (g4Family half)) := g4NoSigmaDecides half phk t hh M Lw

/- Actual finite FK NO energy theorem, with the entire conclusion and only its
real circuit-soundness / normalized-state premises. No energy bound is assumed.
This does not prove the dyadic, locality-encoding, or complete natural G13 goal. -/
example (C : QmaHistoryCircuit) :
    ∀ ε : ℝ,
      (∀ φ : Qatlib.Foundations.PureStateMath.QState (Reg C.qubits), QmaInitLegal C φ → Qatlib.Foundations.PureStateMath.Normalized φ →
        qmaHistoryAcceptProb C φ ≤ ε) →
      ∀ η : Qatlib.Foundations.PureStateMath.QState (Fin (C.gates.length + 1) × Reg C.qubits), Qatlib.Foundations.PureStateMath.Normalized η →
        (1 - 2 * ε) / (2 ^ 10 * (C.gates.length + 1) ^ 3)
          - qmaTiny (C.qubits + C.gates.length + 2)
          ≤ qmaEnergy (qmaHistoryHamiltonian C
              (qmaRoundedGates C (3 * (C.qubits + C.gates.length) + 64))) η :=
  g2c2_clause2_frozen C

/- Genuine complex rounding estimate, not the false real-only dyadic predicate. -/
example (b : ℕ) (z : ℂ) : ‖qmaRoundC b z - z‖ ≤ 1 / (2 : ℝ) ^ b :=
  g13n_roundC_dist b z

/- Actual serialization collision and its resulting contradictory promise bits.
These refute this finite encoding, not Local Hamiltonian QMA-completeness. -/
example (len v : ℕ) :
    intToBits len ((v + 2 ^ len : ℕ) : ℤ) = intToBits len (v : ℤ) :=
  intToBits_add_pow len v
example : LhYesBits 3 (lhToBits clause3E1) ∧ LhNoBits 3 (lhToBits clause3E1) := clause3_overlap

#print axioms Qatlib.Concepts.QmaCompleteness.HistoryHam.clause1_clause_counter
#print axioms Qatlib.Tests.Wave05QmaOracleAbsorption.legacyG13Refuted
#print axioms Qatlib.Tests.Wave05QmaOracleAbsorption.legacyG16Refuted
#print axioms Qatlib.Concepts.QmaCompleteness.HistoryHam.g2c2_clause2_frozen
#print axioms Qatlib.Concepts.QmaCompleteness.HistoryHam.g13n_roundC_dist
#print axioms Qatlib.Concepts.QmaCompleteness.HistoryHam.clause3_overlap
#print axioms QuantumComplexityTheory.OracleComplexityModels.g4

end Qatlib.Tests.Wave05QmaOracleAbsorption


/-! Two new restricted positive G consumers only. Neither accepts any of the
nineteen original natural endpoints. No legacy complete g4 separation consumer. -/

open Qatlib QuantumComplexityTheory.OracleComplexityModels

namespace Qatlib.Tests.Wave05RestrictedPositive
set_option autoImplicit false

def Expected.G4 : Prop :=
  ∀ C : QmaHistoryCircuit,
    ∀ ε : ℝ,
      (∀ φ : Qatlib.Foundations.PureStateMath.QState (Reg C.qubits), QmaInitLegal C φ → Qatlib.Foundations.PureStateMath.Normalized φ →
        qmaHistoryAcceptProb C φ ≤ ε) →
      ∀ η : Qatlib.Foundations.PureStateMath.QState (Fin (C.gates.length + 1) × Reg C.qubits), Qatlib.Foundations.PureStateMath.Normalized η →
        (1 - 2 * ε) / (2 ^ 10 * (C.gates.length + 1) ^ 3)
          - qmaTiny (C.qubits + C.gates.length + 2)
          ≤ qmaEnergy (qmaHistoryHamiltonian C
              (qmaRoundedGates C (3 * (C.qubits + C.gates.length) + 64))) η

def Expected.G11 : Prop :=
  ∀ n : ℕ,
    ocUniformPhiSecondMoment n = ((2 : ℝ) ^ n)⁻¹
      ∧ ocDistPr (ocUniformDist n) (fun O => 3 / 5 ≤ |ocOraclePhi O|)
          ≤ 25 / 9 * ((2 : ℝ) ^ n)⁻¹

example : Expected.G4 := Qatlib.Concepts.QmaCompleteness.HistoryHam.g2c2_clause2_frozen
example : Expected.G11 := QuantumComplexityTheory.OracleComplexityModels.g4Clause2
example (n : ℕ) : ocUniformPhiSecondMoment n = ((2 : ℝ) ^ n)⁻¹ :=
  QuantumComplexityTheory.OracleComplexityModels.g4SecondMoment n
example (n : ℕ) :
    ocDistPr (ocUniformDist n) (fun O => 3 / 5 ≤ |ocOraclePhi O|)
      ≤ 25 / 9 * ((2 : ℝ) ^ n)⁻¹ :=
  QuantumComplexityTheory.OracleComplexityModels.g4Markov n

#print axioms Qatlib.Concepts.QmaCompleteness.HistoryHam.g2c2_clause2_frozen
#print axioms QuantumComplexityTheory.OracleComplexityModels.g4Clause2
#print axioms QuantumComplexityTheory.OracleComplexityModels.g4SecondMoment
#print axioms QuantumComplexityTheory.OracleComplexityModels.g4Markov

end Qatlib.Tests.Wave05RestrictedPositive
