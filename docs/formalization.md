# 形式化笔记：范围与边界

本笔记只写已核验的内容：各单元形式化了什么，以及各模块说明里写明的边界。模块与标题取自导出后的模块说明；定理的完整类型以 Lean 声明为准。来源提交与导出改动见 [NOTICE](../NOTICE)。

## `Shallow2DBoundary`（370 个模块）

浅层二维线路单元，共 370 个模块，按模块名分为十一族；族只用于导航，每个模块的范围以其模块说明和声明为准。370 个模块中 369 个有模块说明，其中 274 个的说明带有 `P9.x`、`L9.x`、`T9.x` 一类命题编号；没有模块说明的是 `BipartiteThreshold`；编号指代研究笔记中的命题，在本仓原样保留。模块说明还常以文件代称引用研究笔记（如 `DELTA2D-P25.md`），或提到目录的 `README.md` 与随附的 `X.README.md`（179 个模块引用前者，62 个模块提到后者）。这些笔记与说明文件属于源仓，不在本仓；模块说明里指向它们的内容无法在本仓查到。

- 熵、条件互信息与乘性偏差估计（33 个模块）：`AnticoncentrationBound`、`AnticoncentrationLemma`、`AverageDeviationCMI`、`BlockEntropy`、`CMI`、`CMIAdditivity2`、`CMIAdditivityFam`、`CMIConditionalJointKL`、`CMIConditionalKL`、`CMINonneg`、`CollisionAdditive`、`ConditionalExponentialBound`、`DeltaStar`、`DeltaStarBlockAdditive`、`DeltaStarGrid`、`DeltaStarNonneg`、`Entropy`、`EntropyProd`、`FinitePinsker`、`FiniteSupportTV`、`HaarConditionalTV`、`InterfaceCounting`、`KLNonneg`、`KLZeroRight`、`LogRank`、`MarginalEntropy`、`MarginalProd2`、`MarkovSliceBound`、`MultiplicativeToKL`、`ProductCollisionBound`、`RestrictedChainBound`、`RestrictedChainBoundInstance`、`UniformEntropy`。
- 图态、Pauli 与稳定子（49 个模块）：`CPhaseGeneralRank`、`CPhaseLayer`、`CPhaseRankCounterexample`、`CPhaseRankGateGraph`、`CliffordSubclass`、`DiagonalCPhase`、`DiagonalCPhaseZ`、`GraphPauli`、`GraphPauliAnticommute`、`GraphPauliExpectation`、`GraphPauliExpectationClassify`、`GraphPauliInner`、`GraphPauliProd`、`GraphPauliProdWeight`、`GraphPauliSelfAdjoint`、`GraphPauliUnitary`、`GraphPauliWeight`、`GraphStabilizer`、`GraphStabilizerAction`、`GraphStabilizerClassify`、`GraphStabilizerCommute`、`GraphStabilizerGroup`、`GraphStabilizerMinWeight`、`GraphStabilizerSubgroup`、`GraphState`、`GraphStateCutMatrix`、`GraphStateRank`、`GraphStateRankMatching`、`GraphStateThreshold`、`GraphStateThresholdInstance`、`IQPSubclassSummary`、`MixedLayer`、`PauliBasis`、`PauliBasisOn`、`PauliExpansion`、`PauliExpectationLocal`、`PauliMatrix`、`PauliProductBasis`、`PauliSupport`、`PauliTrace`、`StabilizerClassify`、`StabilizerCorrWitness`、`StabilizerEven`、`StabilizerProductSubgroup`、`StabilizerSet`、`StabilizerThresholdSingleEdge`、`StabilizerUnique`、`SubclassBlockSpectrum`、`SupportStabilizer`。
- 因果锥独立性与深度三布局（17 个模块）：`BackwardConeIndependence`、`CausalCone`、`ConeBlocks`、`ConeCard`、`ConeSeparation`、`ConeStrip`、`ConnectedCorrelationZero`、`DHJBACDepth`、`DepthThreeSharpness`、`LightconeDistanceThree`、`LightconeIndependence`、`LightconeParitySeparation`、`LightconeSingleSite`、`OperatorSupport`、`TVDBridgeBreak`、`TVDIndependentOfH`、`ThreeColumnBlockRankOne`。
- 硬实例 `Q_ac` 与补丁编译（8 个模块）：`ETHBarrier`、`ExactCompilation`、`GridBijection`、`KonigLayers`、`PatchCompilation`、`PatchingAdditiveWall`、`QacDistribution`、`QacHamiltonian`。
- `V_even`、`V_alt` 与条带几何（37 个模块）：`AltRowShiftObstruction`、`AltSweepCutLower`、`CodeStateObstruction`、`ColumnCutProfile`、`ColumnMPS`、`ColumnPairConstraint`、`ColumnStripLemma`、`ColumnSweepStates`、`Connectivity`、`CrossStripEdges`、`CutWidthCharacterization`、`DistanceSegments`、`EvenBond`、`EvenInterfaceConstant`、`EvenLinearInverseL`、`EvenPHCorollary`、`EvenParityAttach`、`EvenParityCount`、`EvenParityGenerator`、`EvenPolySimulation`、`EvenRowPairAdditivity`、`EvenStatePrep`、`GridSeparator`、`InducedMatchingExtraction`、`KCount`、`P11Counterexample`、`PairStripBound`、`PathAndTreeWidth`、`RowCutProfile`、`RowPairDecomp`、`RowPairDecomposition`、`RowPairStrip`、`StripDenseBound`、`StripExtrapolationCounterexample`、`ValtGraphStateRank`、`ValtLayers`、`ValtLinearBound`。
- 纯度判据、前提链与前沿定理（32 个模块）：`BetaReparametrization`、`C1NotNecessary`、`C1Sufficient`、`C1enumiMonotonicity`、`ConsumerRequirements`、`CoverageDirection`、`CoverageLedgerCorrection`、`EtaThreshold`、`Frontier`、`FrontierCeiling`、`FrontierSharpness`、`FrontierSufficientPoints`、`FrontierTheorem`、`HeavyRestriction`、`IIDPhaseExactZero`、`InterfaceNormalForm`、`KroviChainBreak`、`KroviThm15Threshold`、`LocalZPurity`、`MeasureTransfer`、`MethodNoGo`、`MinABWeight`、`MixedFamilyCounterexample`、`MixedFamilyObservation`、`NoContinuousKnob`、`OverlapCounterexample`、`ParityCosetNoGap`、`QubitPurityComplete`、`QubitPurityIncomplete`、`RadonNikodymFactor`、`SliceDensity`、`ToleranceDirection`。
- 截断秩、秩乘积与张量核（33 个模块）：`CrossKernelRank`、`CrossingBound`、`CutRankBasic`、`CutRankCounterexample`、`CutRankDegenerate`、`CutRankGeneratorBound`、`CutRankTrivialBound`、`FieldPhaseInvariance`、`HadamardMinorRank`、`KernelSliceDim`、`KernelSliceDimLeft`、`KernelSliceIntersection`、`MPD`、`MPDCutRank`、`MinorCriterion`、`MultiCut`、`NonCrossingCut`、`RV17RankBound`、`Rank`、`RankMinorCriterion`、`RankMultiplicativity`、`RankUpperBound`、`RealignmentRank`、`SideLocalInvariance`、`SquareStrip`、`StripFactor`、`StripRank`、`SupportCover`、`SupportRectangleRestated`、`TileKronecker`、`TileKroneckerInduction`、`TileSplit`、`TwoCuts`。
- 秩一判据、张量见证与判定复杂度（77 个模块）：`AlgebraicWitnessPower`、`AllCutExactness`、`AngleInvisibility`、`BellPairMember`、`BipartiteClassOutside`、`BipartiteMarginals`、`BipartiteThreshold`、`BondByCrossing`、`BoundedWidthPoly`、`BrickworkFactorization`、`BrickworkSpecializes`、`CircuitOverRing`、`ClassLevelLowerBound`、`ConstantComparison`、`ConstantThresholdPoly`、`CorrUpperClosure`、`CrossPairCriterion`、`CutInducedBlocks`、`CutInducedSpecial`、`CutMatrixEmbedding`、`DecisionAsBlocks`、`DeterminantalStratum`、`DeterminantalStratumValt`、`EmptyInterior`、`ExponentProvenance`、`FixedCutLinearDecision`、`FullSupportCriterion`、`GadgetObstructionContinuity`、`GadgetObstructionInjectivity`、`GadgetObstructionPhase`、`GenericPointDecision`、`GenericPromiseAlgorithm`、`I4FamilyCrossPairs`、`I4FamilyLayers`、`I4FamilyMarginal`、`I4FamilyPeel`、`I4FamilyRank`、`InClassLogCounterexample`、`LocalDataInsufficiency`、`LocalInsufficiency`、`LocalWitnessMaximality`、`MonotoneTwoCNF`、`MultiBlockRankProduct`、`MultiBlockTxBound`、`NonprimitiveObstruction`、`OrderDPCorrectness`、`PeelSoundness`、`PolynomialZeroMeasure`、`QuantifierSeparation`、`RandomProjectionTest`、`RankOneBlockwise`、`RankOneMeasureZero`、`RankOneMinorCertificate`、`RankOnePureMarginal`、`RankProductIncomplete`、`RankProductInequality`、`RankProductWitnesses`、`RankVsMatching`、`ShapeEnumeration`、`ShortDescription`、`SmallCutAlgorithm`、`SpectralPairing`、`SquareBound`、`SquareCutwidthWindow`、`SquareOptimalBond`、`StructureInsufficiencyWitness`、`TensorIdentityOneSided`、`TensorThresholdExact`、`TensorWitness`、`ThreeTierThreshold`、`TwoBlockRankProduct`、`TwoBlockTxBound`、`TwoBlockWitness`、`TwoReplicaPurity`、`VerificationCostFanIn`、`WitnessBlockLocalization`、`WitnessVerificationSeparation`。
- 有效图、迁移算子与 B 族（21 个模块）：`BFamilyLazy`、`BlockSpectralGapZero`、`BondGaugeCovariance`、`CPInfinityContraction`、`CliffordTruncation`、`CliffordTruncationB`、`ConditionalTransferBound`、`ConstantBondNoDecay`、`ConstantBondSourceExamples`、`EffectiveComponents`、`EffectiveFieldIdentity`、`EffectiveGraph`、`EndGapOnce`、`EtaInfinitySubmultiplicative`、`FirstCZLazy`、`ForwardTransfer`、`InverseLSharpness`、`RightCanonicalDual`、`TransferKrausSplit`、`TransferPerronOne`、`WidthAccounting`。
- 块分解、矩阵积态与多块乘积（26 个模块）：`AffineCutReduction`、`Block`、`BlockProductApply`、`CopiedStateCorrection`、`FamilyProduct`、`GeneralStripping`、`Guillotine`、`IdentityMember`、`MPSBondMonotone`、`MPSBridge`、`MultiBlockProduct`、`ProdFam`、`ProductDist`、`ProductRhoExpectation`、`ProductStateExpectation`、`ProductSum`、`QCircuitBond`、`ReducedStateFactor`、`ReducedStateFactorNormalized`、`SingleCrossing`、`SingleCrossingFormula`、`SingleCrossingNonDiagonal`、`SingleGateCrossing`、`SingleGateWitness`、`SingleGateWitnessFinal`、`ThreeBlock`。
- 模型、线路与一般矩阵工具（37 个模块）：`Basic`、`BirkhoffContraction`、`BirkhoffH3`、`BirkhoffProjective`、`BirkhoffSequence`、`BornMeasure`、`CNOTGate`、`CharacterRank`、`CircuitTx`、`Density`、`DiagonalSupport`、`HilbertMetric`、`HilbertPseudoMetric`、`HilbertRatioBound`、`HilbertSmul`、`HilbertTriangle`、`HilbertZero`、`InnerProductFunctions`、`KronLinearIndependent`、`KronPartialTrace`、`MergeCollapseInvariance`、`PSDKernel`、`PSDKernelBoth`、`PSDKernelLeft`、`PSDKernelSpan`、`PSDPartialTrace`、`PSDRangeInclusion`、`PiSplit`、`PositiveMap`、`RandomizationInvariance`、`RangeKerCompl`、`RhoApply1q`、`RhoMarginal`、`Shallow2DModel`、`Tensor`、`TripleSum`、`TwoByTwoDichotomy`。


直接导入本单元模块的严格消费者（16 个）：`Shallow2DAssignmentNamespaceRegression`、`Shallow2DBlockCMIBoundsRegression`、`Shallow2DCPhaseGateGraphRegression`、`Shallow2DColumnNamespaceRegression`、`Shallow2DHaarConditionalTVRegression`、`Shallow2DI4ArbitraryPairRegression`、`Shallow2DInducedMatchingRegression`、`Shallow2DJointConditionalKLRegression`、`Shallow2DKernelSliceIntersectionRegression`、`Shallow2DLayerNamespaceRegression`、`Shallow2DLocalZPurityRegression`、`Shallow2DPauliProductBasisRegression`、`Shallow2DRankProductRegression`、`Shallow2DRankProductWitnessesRegression`、`Shallow2DStabilizerProductWeightRegression`、`Shallow2DStripExtrapolationRegression`。

## `BQPPH`（5 个模块）

经典 oracle 分离单元。`OracleComplexityModels` 与 `OracleComplexityModelsModel` 的命名空间是 `QuantumComplexityTheory.OracleComplexityModels`，其余三个模块在 `QuantumComplexityTheory.BQPPH` 之下。各模块的假设以其声明为准。

模块（5）：`ExactThresholds`（Exact integer thresholds for explicit Forrelation The numerator and score definitions are unchanged. These results identify their normalization, …）；`ExplicitScore`（Integer representation of explicit two-fold Forrelation These definitions expose the full truth tables, each with 2^n entries. They do not model …）；`OracleComplexityModels`（适用边界：旧模型诊断与真实 Forrelation 有限统计；g4 不证明标准 oracle 或非相对化分离。 完整陈述以各定理的类型为准；与旧 Prop 的类型兼容性另行判断。）；`OracleComplexityModelsModel`（适用边界：旧 ocStep 移动/写入不推进控制流，start 免费读输入；不能代表标准 BQP/PH oracle 机器。 完整陈述以各定理的类型为准；与旧 Prop 的类型兼容性另行判断。）；`PhaseElimination`（Exact Boolean phase elimination steps The four-entry identity is the local step in R01's quadratic elimination. The second identity explains the …）。

直接导入本单元模块的严格消费者（3 个）：`AbsorptionWave05QmaOracleRegression`、`BQPPHRegression`、`OracleComplexityModelsVocabularyRegression`。

## `QmaQcmaRelation`（2 个模块）

QMA 与 QCMA 关系单元，两个模块都在 `QmaQcmaRelation/OracleSeparator` 之下。`UniformComplexityEncodingClassical` 定义 `LegacyInQMASpectral`、`LegacyOutQCMASpectral` 与 `LegacyUniformComplexityEncoding`；`UniformComplexityEncoding` 证明 `LegacyOutQCMASpectral` 与 `LegacyUniformComplexityEncoding` 为假。两个模块没有模块说明，这里的内容取自它们的声明。

模块（2）：`OracleSeparator/UniformComplexityEncoding`；`OracleSeparator/UniformComplexityEncodingClassical`。

没有严格消费者直接导入本单元的模块。

## `NPAdvantage`（6 个模块）

NP 优势单元。`ClassicalImageSearch` 与 `ImageSearchModel` 的命名空间是 `QuantumComplexityTheory.NPAdvantage`，`ClassicalScan` 下两个模块的命名空间是 `QuantumComplexityTheory.NpAdvantage.ClassicalScan`。`QualityThresholdDefs` 定义 `qualitySuccess`，`QualityThreshold` 给出它的四条性质；`QualityModel` 与 `QualitySuccess` 各只有一行导入，分别转出这两个模块。各模块的假设以其声明为准。

模块（6）：`ClassicalImageSearch`（Correctness of the actual finite-list classical image scan. The candidate list and the public lift are inputs. The coverage assumption concerns every …）；`ClassicalScan/QualityThreshold`；`ClassicalScan/QualityThresholdDefs`；`ImageSearchModel`（Explicit finite coefficient scanning for the classical comparison in the image-search model. The lift and its complete candidate list are public …）；`QualityModel`；`QualitySuccess`。

直接导入本单元模块的严格消费者（1 个）：`NPAdvantageRegression`。

## `QuantumPCP`（1 个模块）

单元只有 `QuantumPCP/Normalization` 一个模块，其命名空间是 `QuantumComplexityTheory.QuantumPCP`。

模块（1）：`Normalization`（Exact normalization under copying and zero padding Copying every term equally leaves the normalized matrix unchanged. Appending literal zero checks …）。

直接导入本单元模块的严格消费者（1 个）：`QuantumPCPNormalizationRegression`。

## `CircuitSimulationCostFrontier`（1 个模块）

单元只有 `CircuitSimulationCostFrontier/DSOPConstruction` 一个模块，其命名空间是 `CircuitSimulationCostFrontier`。

模块（1）：`DSOPConstruction`（SOP graph of the H-CZ-T-H construction This file formalises the combinatorial part of Lemma 7 of arXiv:2605.29944 for the `D_{m,g}` family: a gate …）。

直接导入本单元模块的严格消费者（2 个）：`CircuitSimulationCostFrontier/CostConsumers`、`CircuitSimulationCostFrontier/DSOPInstances`。

## `Foundations/Analysis`（6 个模块）

六个分析工具模块。其中四个模块的命名空间在 `QuantumComplexityTheory.LCHSCommutatorScaling` 之下，`OrthogonalBranchCovariance` 的命名空间是 `QuantumComplexityTheory.NsdeWiener`，`WeightedCauchySchwarz` 的命名空间是 `QuantumComplexityTheory.Foundations.Analysis.WeightedCauchySchwarz`。

模块（6）：`CubicRemainderNorm`（From a cubic coefficient witness to an actual remainder lower bound）；`OrthogonalBranchCovariance`（Covariance lost by conditioning an orthogonal product）；`ProjectionQuadraticShift`（Local positivity from a gap and a pair-flip cross term）；`RelativeGramLogBound`（Relative Gram comparison for the graph logarithmic remainder）；`RelativeProductError`（Left-relative composition through the reference heat operator）；`WeightedCauchySchwarz`（Finite weighted Cauchy–Schwarz bounds.）。

直接导入本单元模块的严格消费者（6 个）：`ExchangePersistentRegression`、`LCHSJointBreakthroughCubicWitness`、`LCHSJointBreakthroughGraph`、`LCHSJointBreakthroughLocalPairLayer`、`LCHSJointBreakthroughRelativeComposition`、`NsdeWienerEndpointRotationCovarianceRegression`。

## `ConservativeExchangePartialMixing`（2 个模块）

保守交换部分混合单元。各模块的假设以其声明为准。

模块（2）：`ExchangePersistent`（Finite phase sum, one-failure contraction, and a transcript-tilting inequality.）；`Round3`（Diagonal and transcript penalties in the low-frequency cosine test.）。

直接导入本单元模块的严格消费者（2 个）：`ConservativeExchangePartialMixingRound3`、`ExchangePersistentRegression`。

## `EastTerminalGlassRelaxation`（2 个模块）

East 玻璃弛豫单元。各模块的假设以其声明为准。

模块（2）：`EastDual`（Single-site East duality and the finite matrix-power observation identity.）；`Round3`（Legal prefix routes and capacity obstruction for East absorption blocks.）。

直接导入本单元模块的严格消费者（2 个）：`EastDualRegression`、`EastTerminalGlassRelaxationRound3`。

## 严格消费者与公理

共有 32 个严格消费者文件，位于 `verification/QuantumComplexityTheoryTests/`：`AbsorptionWave05QmaOracleRegression`、`BQPPHRegression`、`CircuitSimulationCostFrontier/CostConsumers`、`CircuitSimulationCostFrontier/DSOPInstances`、`ConservativeExchangePartialMixingRound3`、`EastDualRegression`、`EastTerminalGlassRelaxationRound3`、`ExchangePersistentRegression`、`LCHSJointBreakthroughCubicWitness`、`LCHSJointBreakthroughGraph`、`LCHSJointBreakthroughLocalPairLayer`、`LCHSJointBreakthroughRelativeComposition`、`NPAdvantageRegression`、`NsdeWienerEndpointRotationCovarianceRegression`、`OracleComplexityModelsVocabularyRegression`、`QuantumPCPNormalizationRegression`、`Shallow2DAssignmentNamespaceRegression`、`Shallow2DBlockCMIBoundsRegression`、`Shallow2DCPhaseGateGraphRegression`、`Shallow2DColumnNamespaceRegression`、`Shallow2DHaarConditionalTVRegression`、`Shallow2DI4ArbitraryPairRegression`、`Shallow2DInducedMatchingRegression`、`Shallow2DJointConditionalKLRegression`、`Shallow2DKernelSliceIntersectionRegression`、`Shallow2DLayerNamespaceRegression`、`Shallow2DLocalZPurityRegression`、`Shallow2DPauliProductBasisRegression`、`Shallow2DRankProductRegression`、`Shallow2DRankProductWitnessesRegression`、`Shallow2DStabilizerProductWeightRegression`、`Shallow2DStripExtrapolationRegression`。

`verification/QuantumComplexityTheoryTests/AxiomAudit.lean` 在编译期审计库中全部定理的公理闭包，只允许 `propext`、`Classical.choice`、`Quot.sound`；该文件与构建骨架一起加入，不是研究仓的内容。
