# QuantumComplexityTheory

量子复杂度理论研究主线的 Lean 4 形式化：浅层二维线路的边界（截断秩、秩一判据、显式电路族的判定复杂度、熵与条件互信息链、图态与稳定子、因果锥独立性，以及从纯度判据到前沿定理的前提链），以及经典 oracle 分离模型、QMA 与 QCMA 关系中的旧版命题、图像搜索模型的经典比较、量子 PCP 的归一化、线路模拟代价、保守交换部分混合与 East 玻璃弛豫等单元。本仓是从 QuantumAtlas 开放问题研究仓按主线抽出的公开快照，只含 Lean 源码、严格消费者与简要形式化笔记，不含问题卡、研究稿或内部评审记录。

- 包名：`QuantumComplexityTheory`；测试库：`QuantumComplexityTheoryTests`。
- 工具链：`leanprover/lean4:v4.35.0`，`autoImplicit = false`。
- 依赖：公开库 [`qatlib`](https://github.com/quantum-atlas-ai/qatlib) 锁定在 `724710d0eb110c0f5c28c9e1efa3a9e8f2c251d7`（及其传递依赖 Mathlib、Physlib 等），无私有依赖。
- 许可证：Apache-2.0；来源与导出改动见 [NOTICE](NOTICE)。

## 内容

394 个库模块、32 个严格消费者文件，按 9 个研究单元组织：

| 单元 | 模块 | 内容 |
| --- | ---: | --- |
| `Shallow2DBoundary` | 369 | 浅层二维线路的边界：截断秩、秩一判据与张量见证、`V_even` 与 `V_alt` 等显式电路族的判定复杂度、熵与条件互信息链、图态与稳定子、因果锥独立性，以及从纯度判据到前沿定理的前提链 |
| `BQPPH` | 5 | 显式二重 Forrelation 的整数表示、精确整数阈值与布尔相位消去，以及经典 oracle 分离模型；模型模块写明旧模型不代表标准 BQP/PH oracle 机器，有限恒等式不断言复杂度类的包含或分离 |
| `QmaQcmaRelation` | 2 | 三个旧版命题的定义——谱语言的 QMA 成员资格、谱语言不属于 QCMA，以及同时满足二者的均匀复杂度编码——以及其中后两个为假的证明 |
| `NPAdvantage` | 6 | 图像搜索模型的经典比较：有限候选表上经典图像扫描的正确性、显式有限系数扫描，以及质量阈值成功的定义与四条性质 |
| `QuantumPCP` | 1 | 复制与零填充下的精确归一化：等比复制各项不改变归一化矩阵，追加零检查项按项数比缩小归一化矩阵 |
| `CircuitSimulationCostFrontier` | 1 | `H–CZ–T–H` 构造的 SOP 变量图：arXiv:2605.29944 引理 7 的组合部分 |
| `Foundations/Analysis` | 6 | 分析工具：三次系数见证到余项下界、正交乘积条件化丢失的协方差、间隙与成对翻转交叉项给出的局部正性、图对数余项的相对 Gram 比较、经参考热算子的左相对复合、有限加权 Cauchy–Schwarz 界 |
| `ConservativeExchangePartialMixing` | 2 | 有限相位和、单失败收缩与记录倾斜不等式，以及低频余弦检验中的对角与记录罚项 |
| `EastTerminalGlassRelaxation` | 2 | 单点 East 对偶与有限矩阵幂观测恒等式，以及 East 吸收块的合法前缀路径与容量障碍 |

各单元的模块与形式化范围见 [docs/formalization.md](docs/formalization.md)。`verification/QuantumComplexityTheoryTests/` 下是严格消费者：它们以独立模块导入库接口，核对公开定理的类型、定义展开与小实例结论。`AxiomAudit.lean` 在编译期审计库中全部定理的公理闭包，只允许 `propext`、`Classical.choice`、`Quot.sound`，遇到其他公理会使构建失败。

## 构建

```bash
lake exe get_cache   # 取公开库与其依赖的预编译产物
lake build           # 构建库与全部严格消费者（含公理审计）
```

## 远程验证（可选）

小型完整模块闭包可使用 [Qatlib Lean Verification](https://lean-lsp.qatlas.chenzhaoyun.com) 做远程构建与独立公理审计。按[共享指南](https://github.com/quantum-atlas-ai/qatlib-tools/blob/main/docs/verification.md#remote-verifier)比较本仓 Qatlib `rev` 与服务 `/healthz` 的实际 revision，只有一致才提交。只有 `passed` 且诊断含 `AXIOM_AUDIT_OK` 才算通过；远程结果不替代上述全量构建与本仓 CI。

## 维护方式

本仓最初是从 QuantumAtlas 开放问题研究仓按主线抽出的公开快照，来源提交与逐处改动记录在 `NOTICE`。自 `NOTICE` 所记的回填之后，本主线的 Lean 源码与严格消费者在本仓维护：改动向本仓提 PR，由本仓的 GitHub Actions 判定；问题卡与研究稿留在原研究仓，不进本仓。模块路径与命名空间已按 `NOTICE` 所述改写，回原仓对照快照时请以来源提交为准。
