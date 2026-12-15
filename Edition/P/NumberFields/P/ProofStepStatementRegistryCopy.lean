/- Reading edition
Duplicate registry defining the propositional statements for reduction, lift, shear and
parameter steps as implications between named inputs, bundled into one structure of
auxiliary parameter estimates.
-/

import P.NumberFields.N.NumberFieldFrameReductionParameters

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

def representationTransferReduction : Prop := ForMostGoodPrimesLawsHold → WeightedBoundEstimates → ModelPointGeometry → FrameApproximationLawsHold → RepresentationTransfer
def representationConsequence : Prop := ForMostGoodPrimesLawsHold → ModelPointGeometry → FrameApproximationLawsHold → CoordinateShiftProfileEstimates → RepresentationTransfer → BasicLiftProperties
def ScaleAssemblyReduction : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → CoordinateShiftProfileEstimates → localApproxSumStatement → RepresentationTransfer → ScaleAssembly
def CenteredLiftEstimateReduction : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → ModelPointGeometry → FrameApproximationLawsHold → CoordinateShiftProfileEstimates → GenericFiberReductionEstimate →
    midpointContractionStatement → RepresentationTransfer →
  AveragedLift
def witnessReduction : Prop := ForMostGoodPrimesLawsHold → WeightedBoundEstimates → ModelPointGeometry → FrameApproximationLawsHold → CoordinateShiftProfileEstimates → RepresentationDistanceTransfer → RepresentationTransfer →
    LiftDistance
def heightReductionStatement : Prop := ForMostGoodPrimesLawsHold → FrameApproximationLawsHold → CoordinateShiftProfileEstimates → ScaledSumProfileEstimates → RepresentationTransfer → ScaledSumLift
def integralBasisConsequenceStep : Prop := boundedIntegralBasisExistence → SpanningBasisExists
def weightVectorGramStatement : Prop := LevelWeightNormAndMassLaws
def weightVectorGramConsequence : Prop := LevelWeightNormAndMassLaws → OrderRespectingMatrixInvariance
def swapAtStep : Prop := ModelPointGeometry → LevelWeightNormAndMassLaws → UnitScaleAndSwapInvariance
def frameGramOrderStep : Prop := ModelPointGeometry → LevelWeightNormAndMassLaws → ShearedFiltrationGeometryHolds
def shearDisplacementLiftStep : Prop := CoordinateShiftProfileEstimates → BoundedBlockShear
def liftCombineStep : Prop := ForMostGoodPrimesLawsHold → RowShearEstimates → LevelWeightNormAndMassLaws → ShiftedInterpolationLift
def transferBoundStep : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → FrameApproximationLawsHold → CoordinateShiftProfileEstimates → WeightedPairingAndNormEstimates → WeightedBoundEstimates →
    UnitScaleAndSwapInvariance →
  ShiftedInterpolationLift →
  TransferBound
def baseInputStatement : Prop := AveragedHeightBound
def longChainStep : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → ModelPointGeometry → FrameApproximationLawsHold → CoordinateShiftProfileEstimates → WeightedPairingAndNormEstimates →
    WeightedBoundEstimates →
  midpointContractionStatement → RepresentationTransfer → LevelWeightNormAndMassLaws → ShearedFiltrationGeometryHolds → ShiftedInterpolationLift → TransferBound → AveragedHeightBound →
  CutParameterBounds
def shearChainStep : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → FrameApproximationLawsHold → CoordinateShiftProfileEstimates → WeightedPairingAndNormEstimates → WeightedBoundEstimates →
    RepresentationTransfer →
  LevelWeightNormAndMassLaws → UnitScaleAndSwapInvariance → ShiftedInterpolationLift → TransferBound → AveragedHeightBound →
  LiftParameterBounds
def liftOrderStep : Prop := ForMostGoodPrimesLawsHold → FrameApproximationLawsHold → CoordinateShiftProfileEstimates → RepresentationTransfer → BasicLiftProperties → ScaleAssembly →
    LevelWeightNormAndMassLaws → OrderRespectingMatrixInvariance →
  BasicOrderLiftProperties
def liftCombinationStep : Prop := LogNormAndHouseBounds → BasicLiftProperties → LiftDistance → LevelWeightNormAndMassLaws → BoundedBlockShear → LiftParameterBounds →
    BasicOrderLiftProperties → DecrementOrderLift
def liftDoublingStep : Prop := BasicLiftProperties → ScaleAssembly → AveragedLift → LiftDistance → ScaledSumLift → SingleCoordHalvingStep
def liftIterationStep : Prop := BasicLiftProperties → SingleCoordHalvingStep → IteratedSingleCoordLift
def orderedLiftStep : Prop := BasicLiftProperties → LevelWeightNormAndMassLaws → BoundedBlockShear → CutParameterBounds → BasicOrderLiftProperties → SubsetMonomialOrderLift
def liftMergeStep : Prop := SubsetMonomialOrderLift → DecrementOrderLift → BasicOrderLiftProperties → MonomialRowOrderLift
def liftFinalStep : Prop := LogNormAndHouseBounds → LevelWeightNormAndMassLaws → BoundedBlockShear → LiftParameterBounds → DecrementOrderLift → MonomialRowOrderLift →
    BasicOrderLiftProperties →
  BoundedCoeffRowOrderLift
def heightTransferImplication : Prop := HeightTransfer2 → ValueContextBounds
def transferInputReduction : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → ModelPointGeometry → FrameApproximationLawsHold → NearFixedApproxLawsHold → ValueContextBounds → ValueRepresentation
def auxiliaryStatement : Prop := ShearFrameLaws
def transferChainReduction : Prop := ForMostGoodPrimesLawsHold → ModelPointGeometry → ValueRepresentation → ShearFrameLaws → PairedRepresentation
def PairedWeightShearReduction : Prop := ValueRepresentation → ShearFrameLaws → pairedWeightShearInvariance
def laminationConsequence : Prop := CoordinateShiftProfileEstimates → ProfileRenaming
def metricEstimatesReduction : Prop := ForMostGoodPrimesLawsHold → WeightedBoundEstimates → FrameApproximationLawsHold → WeightedPairingAndNormEstimates → ValueContextBounds → representationMetricEstimates
def singleStepContractionStatement2 : Prop := singleStepContractionLaws
def BoundedWittRepresentativesReduction : Prop := ForMostGoodPrimesLawsHold → ModelPointGeometry → FrameApproximationLawsHold → RepresentationDistanceTransfer → ShearFrameLaws → hasBoundedWittRepresentatives
def muBoundReduction : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → FrameApproximationLawsHold → RowShearEstimates → ArithmeticShearEstimate
def primeSelectionInputReduction : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → ValueRepresentation → ShearFrameLaws → ProfileRenaming → representationMetricEstimates → ArithmeticShearEstimate →
    IntegralRepresentation
def heightTransferConsequence : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → FrameApproximationLawsHold → localApproxSumStatement → ValueContextBounds → DisjointScaleTransfer
def DisjointSupportSwaps : Prop := ValueContextBounds → ValueRepresentation → ProfileRenaming → representationMetricEstimates → DisjointScaleTransfer → DisjointCopySystem
def upperLengthBoundStatement : Prop := upperLengthBound
def localLiouvilleStatement : Prop := localLiouvilleInequality
def chainIndexLawsStatement : Prop := layeredChainIndexLaws
def chainShearLawsReduction : Prop := layeredChainIndexLaws → layeredChainShearLaws
def layeredWeightEstimatesReduction : Prop := WeightedBoundEstimates → layeredChainIndexLaws → layeredWeightEstimates
def SupportedWeightExtensionReduction : Prop := WeightedBoundEstimates → layeredChainIndexLaws → layeredWeightEstimates → supportedWeightExtensionBound
def BoundedProductExpansionReduction : Prop := layeredChainIndexLaws → hasBoundedWittRepresentatives → PairedRepresentation → DisjointCopySystem → boundedProductExpansionExistence
def primeExistenceReduction : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → layeredChainIndexLaws → ValueContextBounds → IntegralRepresentation → PrimeSelectionExists
def partialShearReduction : Prop := layeredChainIndexLaws → singleStepContractionLaws → LayeredContractionConclusion
def contractionConsequence : Prop := layeredChainIndexLaws → layeredWeightEstimates → ValueRepresentation → ProfileRenaming → representationMetricEstimates → singleStepContractionLaws →
    LayeredContractionConclusion → ChainContractionConclusion
def chainShearConsequence : Prop := ForMostGoodPrimesLawsHold → layeredChainIndexLaws → layeredChainShearLaws → ProfileRenaming → RenamedShearBound
def frobeniusValueBoundReduction : Prop := BusemannDistance → layeredWeightEstimates → FrobeniusValueBound
def valueBoundConsequence : Prop := ChainContractionConclusion → FrobeniusValueBound → TowerHeightBound2
def frobeniusStageReduction : Prop := NearFixedApproxLawsHold → IteratedLevelLifting → ValueContextBounds → ChainContractionConclusion → RenamedShearBound → TowerHeightBound2 →
    TowerEstimate
def expansionLowerBoundReduction : Prop := layeredChainIndexLaws → layeredWeightEstimates → supportedWeightExtensionBound → PairedRepresentation → ProfileRenaming → representationMetricEstimates → expansionWeightedLowerBound
def SmallShearDisplacementReduction : Prop := layeredChainIndexLaws → layeredChainShearLaws → ProfileRenaming → ChainContractionConclusion → smallShearDisplacementExistence
def TowerPointComparisonReduction : Prop := layeredChainIndexLaws → layeredWeightEstimates → ValueRepresentation → ProfileRenaming → representationMetricEstimates → towerPointComparisonBounds
def shearDisplacementBoundReduction : Prop := layeredChainIndexLaws → ValueRepresentation → ShearFrameLaws → ProfileRenaming → representationMetricEstimates → towerPointShearDisplacementBound
def exponentBoundsReduction : Prop := layeredChainIndexLaws → layeredChainShearLaws → ProfileRenaming → exponentBoundsAndShearRenamings
def stabilizerLawsReduction : Prop := ModelPointGeometry → ShearFrameLaws → reductionStabilizerLaws
def weightedDegreeLowerBoundReduction : Prop := NearFixedApproxLawsHold → layeredChainIndexLaws → layeredWeightEstimates → ValueContextBounds → ValueRepresentation → ProfileRenaming →
    representationMetricEstimates → weightedDegreeLowerBound
def stepValueLowerBoundReduction : Prop := NearFixedApproxLawsHold → ValueContextBounds → ValueRepresentation → existsStepWithValueLowerBound
def frameEvaluationReduction : Prop := layeredChainIndexLaws → layeredWeightEstimates → hasBoundedWittRepresentatives → ValueRepresentation → ProfileRenaming → representationMetricEstimates → ValueContextBounds →
    existsStepWithValueLowerBound → frameEvaluationExistence
def ScaledStepEstimateReduction : Prop := ForMostGoodPrimesLawsHold → ModelPointGeometry → FrameApproximationLawsHold → ValueContextBounds → scaledStepReductionEstimate
def approximationLatticeLawsReduction : Prop := ForMostGoodPrimesLawsHold → reductionApproximationLatticeLaws
def evaluationInputReduction : Prop := ForMostGoodPrimesLawsHold → layeredChainIndexLaws → ProfileRenaming → reductionApproximationLatticeLaws → LocalApproximationLatticeLaws
def frameEvaluationEstimatesReduction : Prop := ValueRepresentation → ShearFrameLaws → pairedWeightShearInvariance → scaledStepReductionEstimate → reductionApproximationLatticeLaws → frameEvaluationReductionEstimates
def stabilizerConsequence : Prop := ForMostGoodPrimesLawsHold → reductionStabilizerLaws → LocalApproximationLatticeLaws → frameEvaluationReductionEstimates → RenamingControl
def gramUpperBoundReduction : Prop := NearFixedApproxLawsHold → ValueContextBounds → ValueRepresentation → RenamingControl → upperLengthBound → expressionValueGramUpperBound
def RectangleThresholdReduction : Prop := WeightedBoundEstimates → layeredChainIndexLaws → ValueRepresentation → ShearFrameLaws → ProfileRenaming → representationMetricEstimates → RectangleThreshold
def uniformityInputReduction : Prop := NearFixedApproxLawsHold → ValueContextBounds → ShearFrameLaws → RenamingControl → BoundedExpressionReduction
def StageValueLowerBoundReduction : Prop := ShearFrameLaws → LocalApproximationLatticeLaws → frameEvaluationReductionEstimates → stageValueLowerBound
def UniformityBoundsReduction : Prop := LogNormAndHouseBounds → ValueContextBounds → ValueRepresentation → ShearFrameLaws → pairedWeightShearInvariance → ArithmeticShearEstimate →
    weightedDegreeLowerBound →
  scaledStepReductionEstimate → LocalApproximationLatticeLaws → frameEvaluationReductionEstimates →
  UniformityBounds
def LiouvilleReduction : Prop := layeredChainIndexLaws → ValueRepresentation → ShearFrameLaws → pairedWeightShearInvariance → ProfileRenaming → representationMetricEstimates → localLiouvilleInequality →
    RenamingControl →
  expressionValueGramUpperBound → RectangleThreshold →
  Liouville
def frobeniusPointReductionChain : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → layeredChainIndexLaws → ProfileRenaming → LocalApproximationLatticeLaws → frameEvaluationReductionEstimates →
    FrobeniusPointReduction
def auxiliaryLawsStatement : Prop := ExpressionAtomBound
def constantValuationStatement : Prop := EvaluationInput
def houseTransferReduction : Prop := LogNormAndHouseBounds → ExpressionAtomBound → BoundedCoreSlope
def pairedProcessReduction : Prop := ShearFrameLaws → ScaledShearNondegeneracyAndTranslation
def liouvilleChainImplication : Prop := ExpressionAtomBound → EvaluationInput → ScaledShearNondegeneracyAndTranslation → primeFrameExistenceAvoidingDivisors → frameEvaluationExistence →
    BoundedExpressionReduction →
  stageValueLowerBound → UniformityBounds → Liouville → FrobeniusPointReduction → BoundedCoreSlope →
  BoundedSlopeConclusion
def auxiliaryBaseStatement : Prop := AuxiliaryParameterExistence
def sizeGridBoundsReduction : Prop := preliminaryHeightsStatement → AuxiliarySizeBounds
def houseConsequenceStatement : Prop := FrameReductionEstimates
def parameterConsequenceStep : Prop := FrameReductionEstimates → LiftContextBounds
def gridBaseReduction : Prop := WittHomCountBounds → AuxiliarySizeBounds → FrameReductionEstimates → BaseAtAuxiliarySizes
def parameterAssemblyStep : Prop := FrameReductionEstimates → LiftContextBounds → BaseAtAuxiliarySizes → IteratedSingleCoordLift → PresentationLiftCondition
def houseReduction : Prop := LogNormAndHouseBounds → FrameReductionEstimates → FrameValueContextBounds
def contextLawsReduction : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → FrameApproximationLawsHold → BasicLiftProperties → BoundedCoeffRowOrderLift → FrameReductionEstimates →
    LiftContextBounds →
  BaseAtAuxiliarySizes → PresentationLiftCondition →
  FrameRepresentationConditions

structure AuxiliaryParameterEstimates : Prop where
  finish : representationTransferReduction
  slopeChain : representationConsequence
  hTransferFinish : ScaleAssemblyReduction
  hPrelimFinish : CenteredLiftEstimateReduction
  finalStep2 : witnessReduction
  stepFinish : heightReductionStatement
  stepEstimate3 : integralBasisConsequenceStep
  stepLimit : weightVectorGramStatement
  exponentStep : weightVectorGramConsequence
  swapAt : swapAtStep
  tensorBound2 : frameGramOrderStep
  stepAux : shearDisplacementLiftStep
  hIntermediateOrder : liftCombineStep
  hOrderTransfer : transferBoundStep
  hStageBase : baseInputStatement
  slopeTransferStep : longChainStep
  slopePrelim : shearChainStep
  hOrderFinish2 : liftOrderStep
  chainStep3 : liftCombinationStep
  finishStep : liftDoublingStep
  pairedProcess : liftIterationStep
  pairStep2 : orderedLiftStep
  hOrderConclusion : liftMergeStep
  filtrationLaws : liftFinalStep
  bounded_filtration_laws : heightTransferImplication
  firstConsequence : transferInputReduction
  representationInput : auxiliaryStatement
  pairedRep : transferChainReduction
  stepConsequence : PairedWeightShearReduction
  slopeControlStep : laminationConsequence
  secondConsequence : metricEstimatesReduction
  extraInput : singleStepContractionStatement2
  expansionInput2 : BoundedWittRepresentativesReduction
  slopeStep : muBoundReduction
  combinedConsequence : primeSelectionInputReduction
  filtrationStep2 : heightTransferConsequence
  replicate2 : DisjointSupportSwaps
  upperBound : upperLengthBoundStatement
  towerBound5 : localLiouvilleStatement
  initialInput : chainIndexLawsStatement
  initialAux : chainShearLawsReduction
  hInitialConsequence : layeredWeightEstimatesReduction
  initialStep : SupportedWeightExtensionReduction
  initialFirstConsequence : BoundedProductExpansionReduction
  uniform_integral_group_laws : primeExistenceReduction
  initialExtraConsequence : partialShearReduction
  hLocalShift : contractionConsequence
  stage_reduction : chainShearConsequence
  midpointBound : frobeniusValueBoundReduction
  secondaryConsequence : valueBoundConsequence
  hTop11 : frobeniusStageReduction
  combinedInitialStep : expansionLowerBoundReduction
  secondarySideConsequence : SmallShearDisplacementReduction
  combinedInitialConsequence : TowerPointComparisonReduction
  combinedStepConsequence : shearDisplacementBoundReduction
  initialSideConsequence : exponentBoundsReduction
  auxiliaryStep : stabilizerLawsReduction
  hWeightedDegree2 : weightedDegreeLowerBoundReduction
  firstStepConsequence : stepValueLowerBoundReduction
  hFrameEvaluation : frameEvaluationReduction
  linkedConsequence : ScaledStepEstimateReduction
  jointInput : approximationLatticeLawsReduction
  initialJointConsequence : evaluationInputReduction
  linkedStepConsequence : frameEvaluationEstimatesReduction
  jointConclusion : stabilizerConsequence
  upperBoundConsequence : gramUpperBoundReduction
  corner : RectangleThresholdReduction
  independentConsequence : uniformityInputReduction
  jointStepConsequence : StageValueLowerBoundReduction
  congruence : UniformityBoundsReduction
  liouville : LiouvilleReduction
  reduction : frobeniusPointReductionChain
  first_ingredient : auxiliaryLawsStatement
  second_ingredient : constantValuationStatement
  pairedConsequence : houseTransferReduction
  hPairedProcess : pairedProcessReduction
  hCombinedIngredients : liouvilleChainImplication
  chartBounds : auxiliaryBaseStatement
  chartSize : sizeGridBoundsReduction
  stepOne : houseConsequenceStatement
  presentation2 : parameterConsequenceStep
  auxSizes : gridBaseReduction
  liftCondition : parameterAssemblyStep
  hPullbackInput : houseReduction
  hStepConclusion3 : contextLawsReduction

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
