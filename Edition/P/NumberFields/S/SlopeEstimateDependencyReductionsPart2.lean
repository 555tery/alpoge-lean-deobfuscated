/- Reading edition
Defines the implications connecting arithmetic and geometric inputs to scale assembly,
layered chains, frame evaluation, uniformity, Liouville estimates, and Frobenius
reduction.
-/

import P.NumberFields.F.FrameReductionParameterChoicesPart2

namespace ArithmeticCore.NumberFields.SlopeEstimates

def ModelBoundsFromWittCounts : Prop := WittHomCountBounds → ForMostGoodPrimesLawsHold
def LogHouseAndNormEstimates : Prop := LogNormAndHouseBounds
def SlopeEstimateImplication : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2
def BlockGramDistanceBounds : Prop := WeightedBoundEstimates
def ModelPointGeometryReduction : Prop := ModelPointGeometry
def RepresentationTransportReduction : Prop := FrameApproximationLawsHold
def CoordinateShiftProfileReduction : Prop := CoordinateShiftProfileEstimates
def ScaledSumProfileReduction : Prop := ScaledSumProfileEstimates
def CommonPrimeTransferReduction : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → ModelPointGeometry →
    WeightedPairingAndNormEstimates
def RepresentationDistanceReduction : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → ModelPointGeometry →
    FrameApproximationLawsHold → RepresentationDistanceTransfer
def BoundedIntegerReduction : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → GenericFiberReductionEstimate
def RowShearReduction : Prop := ForMostGoodPrimesLawsHold → ModelPointGeometry → GenericFiberReductionEstimate → RowShearEstimates
def ModularInputReduction : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → ModelPointGeometry → NearFixedApproxLawsHold
def EquivariantRenamingReduction : Prop := EquivariantRenamingTransfer
def LevelStepLiftingReduction2 : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → EquivariantRenamingTransfer → LevelStepLifting2
def IteratedLevelLiftingReduction : Prop := HeightTransfer2 → LevelStepLifting2 → IteratedLevelLifting
def CenteredDistanceComparisonReduction : Prop := BusemannDistance
def DirectSumRepresentationReduction : Prop := ModelPointGeometry → FrameApproximationLawsHold → localApproxSumStatement
def LiftTransportReduction : Prop := ForMostGoodPrimesLawsHold → WeightedBoundEstimates → ModelPointGeometry →
    FrameApproximationLawsHold → WittRepresentationTransfer
def BasicLiftLawsReduction : Prop := ForMostGoodPrimesLawsHold → ModelPointGeometry → FrameApproximationLawsHold →
    CoordinateShiftProfileEstimates → WittRepresentationTransfer → BasicLiftProperties
def ScaleAssemblyReduction : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → CoordinateShiftProfileEstimates →
    localApproxSumStatement → WittRepresentationTransfer → ScaleAssembly
def ShearedLiftReduction : Prop := ForMostGoodPrimesLawsHold → ModelPointGeometry → FrameApproximationLawsHold →
    CoordinateShiftProfileEstimates → RowShearEstimates → WittRepresentationTransfer → NonintegralShearLift
def ConeHalvingDistanceBound : Prop := midpointContractionStatement
def CenteredLiftEstimateReduction : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → ModelPointGeometry →
    FrameApproximationLawsHold → CoordinateShiftProfileEstimates → GenericFiberReductionEstimate →
    midpointContractionStatement → WittRepresentationTransfer → AdjacentLevelShearLift
def LiftDistanceReduction : Prop := ForMostGoodPrimesLawsHold → WeightedBoundEstimates → ModelPointGeometry →
    FrameApproximationLawsHold → CoordinateShiftProfileEstimates → RepresentationDistanceTransfer →
    WittRepresentationTransfer → LiftDistance
def ScaledSumLiftReduction : Prop := ForMostGoodPrimesLawsHold → FrameApproximationLawsHold →
    CoordinateShiftProfileEstimates → ScaledSumProfileEstimates → WittRepresentationTransfer → LiftOfScaledSumLift
def ShearedScaleAssemblyReduction : Prop := BasicLiftProperties → ScaleAssembly → NonintegralShearLift → SubsetMonomialLift
def LiftHeightAssemblyReduction : Prop := LogNormAndHouseBounds → BasicLiftProperties → LiftDistance →
    SubsetMonomialLift → FullMonomialRowLift
def LiftEstimateAssemblyReduction : Prop := BasicLiftProperties → ScaleAssembly → AdjacentLevelShearLift →
    LiftDistance → LiftOfScaledSumLift → HalvingRecursionStep
def CombinedLiftReduction : Prop := BasicLiftProperties → FullMonomialRowLift → HalvingRecursionStep → IteratedHalvingLift
def RecursiveScaleBounds : Prop := preliminaryHeightsStatement
def ValueContextTransferReduction : Prop := HeightTransfer2 → UniversalFiltrationBounds
def ValueRepresentationReduction : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → ModelPointGeometry →
    FrameApproximationLawsHold → NearFixedApproxLawsHold → UniversalFiltrationBounds → UniversalLocalFactorNetworkLaws
def PairedWeightLawsReduction : Prop := ShearFrameLaws
def PairedRepresentationReduction : Prop := ForMostGoodPrimesLawsHold → ModelPointGeometry →
    UniversalLocalFactorNetworkLaws → ShearFrameLaws → LocalFactorNetworkZeroExtension
def PairedWeightShearReduction : Prop := UniversalLocalFactorNetworkLaws → ShearFrameLaws → pairedWeightShearInvariance
def ProfileRenamingReduction : Prop := CoordinateShiftProfileEstimates → ProfileRenaming
def RepresentationMetricReduction : Prop := ForMostGoodPrimesLawsHold → WeightedBoundEstimates →
    FrameApproximationLawsHold → WeightedPairingAndNormEstimates → UniversalFiltrationBounds →
    representationMetricEstimates
def SingleStepContractionReduction : Prop := singleStepContractionLaws
def BoundedWittRepresentativesReduction : Prop := ForMostGoodPrimesLawsHold → ModelPointGeometry →
    FrameApproximationLawsHold → RepresentationDistanceTransfer → ShearFrameLaws → hasBoundedWittRepresentatives
def ArithmeticShearEstimateReduction : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds →
    FrameApproximationLawsHold → RowShearEstimates → GenericFiberShearLocalFactorNetwork
def IntegralRepresentationReduction : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds →
    UniversalLocalFactorNetworkLaws → ShearFrameLaws → ProfileRenaming → representationMetricEstimates →
    GenericFiberShearLocalFactorNetwork → IntegralRepresentation
def DisjointScaleTransferReduction : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → FrameApproximationLawsHold →
    localApproxSumStatement → UniversalFiltrationBounds → DisjointScaleTransfer
def DisjointSupportSwaps : Prop := UniversalFiltrationBounds → UniversalLocalFactorNetworkLaws → ProfileRenaming →
    representationMetricEstimates → DisjointScaleTransfer → DisjointCopySystem
def SlopeEstimateStatement : Prop := upperLengthBound
def LocalLiouvilleReduction : Prop := localLiouvilleInequality
def LayeredChainIndexReduction : Prop := layeredChainIndexLaws
def LayeredChainShearReduction : Prop := layeredChainIndexLaws → layeredChainShearLaws
def LayeredWeightReduction : Prop := WeightedBoundEstimates → layeredChainIndexLaws → layeredWeightEstimates
def SupportedWeightExtensionReduction : Prop := WeightedBoundEstimates → layeredChainIndexLaws →
    layeredWeightEstimates → supportedWeightExtensionBound
def BoundedProductExpansionReduction : Prop := layeredChainIndexLaws → hasBoundedWittRepresentatives →
    LocalFactorNetworkZeroExtension → DisjointCopySystem → boundedProductExpansionExistence
def UniformIntegralGroupReduction : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → layeredChainIndexLaws →
    UniversalFiltrationBounds → IntegralRepresentation → ExistsGrowthPrimeAvoidingDivisor
def LayeredContractionReduction : Prop := layeredChainIndexLaws → singleStepContractionLaws → LayeredContractionConclusion
def TowerPointEstimateReduction : Prop := layeredChainIndexLaws → layeredWeightEstimates →
    UniversalLocalFactorNetworkLaws → ProfileRenaming → representationMetricEstimates → singleStepContractionLaws →
    LayeredContractionConclusion → ForwardChainAndDisplacementOfGrowth
def LayeredShearRenamingReduction : Prop := ForMostGoodPrimesLawsHold → layeredChainIndexLaws → layeredChainShearLaws →
    ProfileRenaming → RenamedShearBound
def QuarticHeightConstantReduction : Prop := BusemannDistance → layeredWeightEstimates → LocalPairingBoundOfApproxInvariance
def TowerHeightReduction : Prop := ForwardChainAndDisplacementOfGrowth → LocalPairingBoundOfApproxInvariance →
    NegLocalValueFunctionalBoundsOfGrowth
def TowerEstimateAssemblyReduction : Prop := NearFixedApproxLawsHold → IteratedLevelLifting → UniversalFiltrationBounds →
    ForwardChainAndDisplacementOfGrowth → RenamedShearBound → NegLocalValueFunctionalBoundsOfGrowth →
    LocalValueUpperBoundOfGrowth
def ExpansionWeightedBoundReduction : Prop := layeredChainIndexLaws → layeredWeightEstimates →
    supportedWeightExtensionBound → LocalFactorNetworkZeroExtension → ProfileRenaming → representationMetricEstimates →
    expansionWeightedLowerBound
def SmallShearDisplacementReduction : Prop := layeredChainIndexLaws → layeredChainShearLaws → ProfileRenaming →
    ForwardChainAndDisplacementOfGrowth → smallShearDisplacementExistence
def TowerPointComparisonReduction : Prop := layeredChainIndexLaws → layeredWeightEstimates →
    UniversalLocalFactorNetworkLaws → ProfileRenaming → representationMetricEstimates → towerPointComparisonBounds
def TowerPointShearReduction : Prop := layeredChainIndexLaws → UniversalLocalFactorNetworkLaws → ShearFrameLaws →
    ProfileRenaming → representationMetricEstimates → towerPointShearDisplacementBound
def ExponentAndRenamingReduction : Prop := layeredChainIndexLaws → layeredChainShearLaws → ProfileRenaming →
    exponentBoundsAndShearRenamings
def ReductionStabilizerReduction : Prop := ModelPointGeometry → ShearFrameLaws → reductionStabilizerLaws
def WeightedDegreeReduction : Prop := NearFixedApproxLawsHold → layeredChainIndexLaws → layeredWeightEstimates →
    UniversalFiltrationBounds → UniversalLocalFactorNetworkLaws → ProfileRenaming → representationMetricEstimates →
    weightedDegreeLowerBound
def StepValueExistenceReduction : Prop := NearFixedApproxLawsHold → UniversalFiltrationBounds →
    UniversalLocalFactorNetworkLaws → existsStepWithValueLowerBound
def FrameEvaluationExistenceReduction : Prop := layeredChainIndexLaws → layeredWeightEstimates →
    hasBoundedWittRepresentatives → UniversalLocalFactorNetworkLaws → ProfileRenaming → representationMetricEstimates →
    UniversalFiltrationBounds → existsStepWithValueLowerBound → frameEvaluationExistence
def ScaledStepEstimateReduction : Prop := ForMostGoodPrimesLawsHold → ModelPointGeometry → FrameApproximationLawsHold →
    UniversalFiltrationBounds → scaledStepReductionEstimate
def ReductionLatticeLawsReduction : Prop := ForMostGoodPrimesLawsHold → reductionApproximationLatticeLaws
def LatticeApproximationReduction : Prop := ForMostGoodPrimesLawsHold → layeredChainIndexLaws → ProfileRenaming →
    reductionApproximationLatticeLaws → LocalApproximationLatticeLaws
def FrameEvaluationEstimateReduction : Prop := UniversalLocalFactorNetworkLaws → ShearFrameLaws →
    pairedWeightShearInvariance → scaledStepReductionEstimate → reductionApproximationLatticeLaws →
    frameEvaluationReductionEstimates
def ExpressionEvaluationReduction : Prop := ForMostGoodPrimesLawsHold → reductionStabilizerLaws →
    LocalApproximationLatticeLaws → frameEvaluationReductionEstimates → RenamingControl
def ExpressionGramBoundReduction : Prop := NearFixedApproxLawsHold → UniversalFiltrationBounds →
    UniversalLocalFactorNetworkLaws → RenamingControl → upperLengthBound → expressionValueGramUpperBound
def RectangleThresholdReduction : Prop := WeightedBoundEstimates → layeredChainIndexLaws →
    UniversalLocalFactorNetworkLaws → ShearFrameLaws → ProfileRenaming → representationMetricEstimates →
    RectangleThreshold
def ExpressionValueEstimateReduction : Prop := NearFixedApproxLawsHold → UniversalFiltrationBounds →
    ShearFrameLaws → RenamingControl → BoundedExpressionReduction
def StageValueLowerBoundReduction : Prop := ShearFrameLaws → LocalApproximationLatticeLaws →
    frameEvaluationReductionEstimates → stageValueLowerBound
def UniformityBoundsReduction : Prop := LogNormAndHouseBounds → UniversalFiltrationBounds →
    UniversalLocalFactorNetworkLaws → ShearFrameLaws → pairedWeightShearInvariance → GenericFiberShearLocalFactorNetwork →
    weightedDegreeLowerBound → scaledStepReductionEstimate → LocalApproximationLatticeLaws →
    frameEvaluationReductionEstimates → UniformityBounds
def LiouvilleReduction : Prop := layeredChainIndexLaws → UniversalLocalFactorNetworkLaws → ShearFrameLaws →
    pairedWeightShearInvariance → ProfileRenaming → representationMetricEstimates → localLiouvilleInequality →
    RenamingControl → expressionValueGramUpperBound → RectangleThreshold → Liouville
def CombinedSlopeEstimateImplication : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds →
    layeredChainIndexLaws → ProfileRenaming → LocalApproximationLatticeLaws → frameEvaluationReductionEstimates →
    FrobeniusPointReduction
def PrimeFrameInputReduction : Prop := ExpressionAtomBound
def EvaluationInputReduction : Prop := EvaluationInput
def PrimeFrameHeightReduction : Prop := LogNormAndHouseBounds → ExpressionAtomBound → BoundedCoreSlope
def PairedProcessExistenceReduction : Prop := ShearFrameLaws → ScaledShearNondegeneracyAndTranslation
def FrameAndLiouvilleAssemblyReduction : Prop := ExpressionAtomBound → EvaluationInput →
    ScaledShearNondegeneracyAndTranslation → primeFrameExistenceAvoidingDivisors → frameEvaluationExistence →
    BoundedExpressionReduction → stageValueLowerBound → UniformityBounds → Liouville → FrobeniusPointReduction →
    BoundedCoreSlope → BoundedSlopeConclusion
def RecursiveScaleTransferReduction : Prop := preliminaryHeightsStatement → sizeGridBounds
def ModelExistenceFromWittCounts : Prop := WittHomCountBounds → IntervalModelExistenceOverFrobenius
def FrobeniusParameterBounds : Prop := FrameReductionEstimates
def FrobeniusScaleReduction : Prop := FrameReductionEstimates → LiftContextAdmissible
def FrobeniusCountingReduction : Prop := WittHomCountBounds → sizeGridBounds → FrameReductionEstimates → GridPointsBase
def FrobeniusHeightReduction : Prop := LogNormAndHouseBounds → FrameReductionEstimates → FrameValueContextBounds
def FrobeniusLiftAssemblyReduction : Prop := ForMostGoodPrimesLawsHold → FrameApproximationLawsHold →
    BasicLiftProperties → IteratedHalvingLift → FrameReductionEstimates → LiftContextAdmissible → GridPointsBase →
    FrameContextLaws

end ArithmeticCore.NumberFields.SlopeEstimates
