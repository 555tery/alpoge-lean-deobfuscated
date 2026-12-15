/- Reading edition
Organizes the implications from infinite depth scaling laws to numerical estimates, prime
frame constructions, lattice evaluation bounds, and lifted model realization.
-/

import P.Arithmetic.P.PrimeFrameEvaluationAndModelLaws
import P.Arithmetic.I.IntegerCoordinateApproximationLaws
import P.Arithmetic.L.LimitEstimatesAndPrimeSystemRequirements
import P.Arithmetic.D.DegreeTransferAndWittRepresentationLaws
import P.Arithmetic.T.TransvectionFiberBoundStatements
import P.Arithmetic.B.BasicArithmeticLatticeEstimateAssembly
import P.Arithmetic.I.IndependentRenamingAndNearFixedLaws
import P.Arithmetic.S.SegmentBoundsAndBusemannDiscrepancy
import P.Arithmetic.L.LiftedRuleRealizationCriteria

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

structure InfiniteDepthScalingLaws : Prop where
  var : wittCoordinateLaws
  isWellFormed : limitEstimateLaws
  rep : DegreeCompatible.DegreeTransferLaws
  degree_compatibility_conclusions : DegreeCompatible.DegreeTransferConsequences
  fib : WindowWeightTheory.CoreTransvectionFiberLaws
  window_weight_conclusion : WindowWeightTheory.TransvectionTransferStatement
  steps : Preliminaries.basicArithmeticLatticeEstimates
  patchState : HasBoundedFibers.IndependentRenamingLaws
  exact : IsAdmissibleZeta.SegmentOutputs
  cmFieldPropertiesProof : LiftedConstraints.ruleExpressionListBounds

def sizeGridBounds : Prop := ∀ (n b C Q : ℕ) (c₀ J t : ℝ), ContainsSpecialLinear2 n b C c₀ J t → 100 ≤ Q → n ≤ Q → (Q : ℝ) ^ 200 ≤ t →
  (∀ z ∈ sizeGrid J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧ 100 * (n : ℝ) * (sizeGrid J t Q).card ≤ t ^ 3
def auxiliaryThresholdBounds : Prop := ∀ (n m : ℕ) (J : ℝ), n ≤ m → (importedAuxiliaryConstant m : ℝ) ≤ J →
  (LatticeExpr 2000 n : ℝ) ≤ J ∧ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ Real.log J ∧ (100 * m ^ 3) ^ 12 ≤ importedAuxiliaryConstant m

def SizeParameterReduction : Prop := InfiniteDepthScalingLaws → FrameReductionEstimates
def frameNumericsReduction : Prop := InfiniteDepthScalingLaws → FrameReductionEstimates → frameNumericalBounds
def boundedRepresentationReduction : Prop := InfiniteDepthScalingLaws → FrameReductionEstimates → frameNumericalBounds → frameBoundedRepresentationExistence
def primePowerTransvectionReduction : Prop := InfiniteDepthScalingLaws → FrameReductionEstimates → frameNumericalBounds → framePrimePowerTransvectionControl
def shiftedTransvectionReduction : Prop := InfiniteDepthScalingLaws → FrameReductionEstimates → frameNumericalBounds → frameShiftedTransvectionBound
def BaseLatticeReduction : Prop := InfiniteDepthScalingLaws → UniversalFiltrationBounds
def SetupLatticeReduction : Prop := InfiniteDepthScalingLaws → UniversalFiltrationBounds → UniversalLocalFactorNetworkLaws
def gradedFamilyReduction : Prop := InfiniteDepthScalingLaws → gradedFamilyOfGeodesicProfile
def CongruenceStepReduction : Prop := InfiniteDepthScalingLaws → UniversalFiltrationBounds → representationMetricEstimates
def coordinateShearRenamingReduction : Prop := InfiniteDepthScalingLaws → coordinateShearRenamingExistence
def shearInvarianceReduction : Prop := InfiniteDepthScalingLaws → coordinateShearInvariance
def LatticeTransferReduction : Prop := InfiniteDepthScalingLaws → coordinateShearInvariance → pairedWeightShearInvariance
def singleStepContractionStatement : Prop := InfiniteDepthScalingLaws → singleStepContractionLaws
def ConsequencePairReduction : Prop := InfiniteDepthScalingLaws → UniversalLocalFactorNetworkLaws → gradedFamilyOfGeodesicProfile → representationMetricEstimates → IntegralRepresentation
def upperLengthReduction : Prop := InfiniteDepthScalingLaws → upperLengthBound
def ProjectionBoundReduction : Prop := InfiniteDepthScalingLaws → localLiouvilleInequality
def ChainLayoutExistence : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws
def RectangleRepresentationReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → layeredChainShearLaws
def WeightBudgetReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → layeredWeightEstimates
def WeightDecompositionReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → layeredWeightEstimates → supportedWeightExtensionBound
def BoxApproxReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → UniversalLocalFactorNetworkLaws → boundedProductExpansionExistence
def MatrixBoundReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → UniversalFiltrationBounds → IntegralRepresentation → ExistsGrowthPrimeAvoidingDivisor
def ShearStepReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → singleStepContractionLaws → LayeredContractionConclusion
def ShearContractionReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → layeredWeightEstimates → UniversalLocalFactorNetworkLaws → gradedFamilyOfGeodesicProfile → representationMetricEstimates → singleStepContractionLaws → LayeredContractionConclusion → ForwardChainAndDisplacementOfGrowth
def OffDiagonalReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → layeredChainShearLaws → gradedFamilyOfGeodesicProfile → RenamedShearBound
def LatticeLipschitzReduction : Prop := InfiniteDepthScalingLaws → ForwardChainAndDisplacementOfGrowth → NegLocalValueFunctionalBoundsOfGrowth
def FixedPointLatticeReduction : Prop := InfiniteDepthScalingLaws → UniversalFiltrationBounds → ForwardChainAndDisplacementOfGrowth → RenamedShearBound → NegLocalValueFunctionalBoundsOfGrowth → LocalValueUpperBoundOfGrowth
def InitialStageReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → layeredWeightEstimates → supportedWeightExtensionBound → UniversalLocalFactorNetworkLaws → gradedFamilyOfGeodesicProfile → representationMetricEstimates → expansionWeightedLowerBound
def StageEstimateReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → layeredChainShearLaws → coordinateShearRenamingExistence → ForwardChainAndDisplacementOfGrowth → smallShearDisplacementExistence
def ExceptionalPrimeReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → layeredWeightEstimates → UniversalLocalFactorNetworkLaws → gradedFamilyOfGeodesicProfile → representationMetricEstimates → towerPointComparisonBounds
def PrimeExceptionReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → UniversalLocalFactorNetworkLaws → gradedFamilyOfGeodesicProfile → representationMetricEstimates → coordinateShearInvariance → towerPointShearDisplacementBound
def GrowthControlReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → layeredChainShearLaws → coordinateShearRenamingExistence → exponentBoundsAndShearRenamings
def inverseRenamingNearFixedReduction : Prop := InfiniteDepthScalingLaws → nearFixedUnderInverseRenaming
def FrameExistenceReduction : Prop := InfiniteDepthScalingLaws → ScaledShearNondegeneracyAndTranslation
def FrameLemmaReduction : Prop := InfiniteDepthScalingLaws → ScaledShearNondegeneracyAndTranslation → reductionStabilizerLaws
def FullStageReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → layeredWeightEstimates → UniversalFiltrationBounds → UniversalLocalFactorNetworkLaws → gradedFamilyOfGeodesicProfile → representationMetricEstimates → weightedDegreeLowerBound
def NormBoundReduction : Prop := InfiniteDepthScalingLaws → UniversalFiltrationBounds → UniversalLocalFactorNetworkLaws → existsStepWithValueLowerBound
def DescentStepReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → layeredWeightEstimates → UniversalLocalFactorNetworkLaws → gradedFamilyOfGeodesicProfile → representationMetricEstimates → UniversalFiltrationBounds → existsStepWithValueLowerBound → frameEvaluationExistence
def WeightLowerBoundReduction : Prop := InfiniteDepthScalingLaws → layeredWeightEstimates → UniversalFiltrationBounds → ScaledShearNondegeneracyAndTranslation → scaledStepReductionEstimate
def IntersectionBoundReduction : Prop := InfiniteDepthScalingLaws → reductionApproximationLatticeLaws
def DistanceCaseReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → gradedFamilyOfGeodesicProfile → reductionApproximationLatticeLaws → LocalApproximationLatticeLaws
def TotalVariationReduction : Prop := InfiniteDepthScalingLaws → UniversalLocalFactorNetworkLaws → pairedWeightShearInvariance → scaledStepReductionEstimate → reductionApproximationLatticeLaws → frameEvaluationReductionEstimates
def AtomCountReduction : Prop := InfiniteDepthScalingLaws → reductionStabilizerLaws → LocalApproximationLatticeLaws → frameEvaluationReductionEstimates → RenamingControl
def ScaledDistanceReduction : Prop := InfiniteDepthScalingLaws → UniversalFiltrationBounds → UniversalLocalFactorNetworkLaws → RenamingControl → upperLengthBound → expressionValueGramUpperBound
def RectangleThresholdReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → UniversalLocalFactorNetworkLaws → gradedFamilyOfGeodesicProfile → representationMetricEstimates → RectangleThreshold
def WitnessExistenceReduction : Prop := InfiniteDepthScalingLaws → UniversalFiltrationBounds → nearFixedUnderInverseRenaming → RenamingControl → BoundedExpressionReduction
def WitnessCaseReduction : Prop := InfiniteDepthScalingLaws → LocalApproximationLatticeLaws → frameEvaluationReductionEstimates → stageValueLowerBound
def MasterChainReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → layeredWeightEstimates → UniversalFiltrationBounds → UniversalLocalFactorNetworkLaws → pairedWeightShearInvariance → weightedDegreeLowerBound → scaledStepReductionEstimate → LocalApproximationLatticeLaws → frameEvaluationReductionEstimates → UniformityBounds
def LiouvilleReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → UniversalLocalFactorNetworkLaws → pairedWeightShearInvariance → gradedFamilyOfGeodesicProfile → representationMetricEstimates → localLiouvilleInequality → RenamingControl → expressionValueGramUpperBound → RectangleThreshold → Liouville
def WeightedColumnReduction : Prop := InfiniteDepthScalingLaws → layeredChainIndexLaws → gradedFamilyOfGeodesicProfile → LocalApproximationLatticeLaws → frameEvaluationReductionEstimates → FrobeniusPointReduction
def auxiliaryLawsStatement : Prop := InfiniteDepthScalingLaws → ExpressionAtomBound
def PrimeSelectionReduction2 : Prop := InfiniteDepthScalingLaws → EvaluationInput
def DistanceStepReduction : Prop := InfiniteDepthScalingLaws → ExpressionAtomBound → EvaluationInput → BoundedCoreSlope
def liouvilleChainImplication : Prop := InfiniteDepthScalingLaws → ExpressionAtomBound → EvaluationInput → ScaledShearNondegeneracyAndTranslation → primeFrameExistenceAvoidingDivisors → frameEvaluationExistence → BoundedExpressionReduction → stageValueLowerBound → UniformityBounds → Liouville → FrobeniusPointReduction → BoundedCoreSlope → BoundedSlopeConclusion
def ParameterChoiceReduction : Prop := InfiniteDepthScalingLaws → sizeGridBounds
def auxiliaryThresholdReduction : Prop := InfiniteDepthScalingLaws → auxiliaryThresholdBounds

structure AuxiliaryParameterEstimates : Prop where
  frameReduction2 : SizeParameterReduction
  stepTwo : frameNumericsReduction
  stepThree : boundedRepresentationReduction
  stepFour : primePowerTransvectionReduction
  stepFive : shiftedTransvectionReduction
  bounded_filtration_laws : BaseLatticeReduction
  valueRep : SetupLatticeReduction
  auxiliaryInput : gradedFamilyReduction
  orderBound3 : CongruenceStepReduction
  sideInput : coordinateShearRenamingReduction
  stepInput : shearInvarianceReduction
  contractionLaws : LatticeTransferReduction
  contraction3 : singleStepContractionStatement
  integralRep2 : ConsequencePairReduction
  upperBound : upperLengthReduction
  initialData10 : ProjectionBoundReduction
  chainIndexLaws : ChainLayoutExistence
  projection3 : RectangleRepresentationReduction
  layeredWeight : WeightBudgetReduction
  firstStep : WeightDecompositionReduction
  productExpansion : BoxApproxReduction
  uniform_integral_group_laws : MatrixBoundReduction
  layeredContraction : ShearStepReduction
  chainContraction : ShearContractionReduction
  degreeBound26 : OffDiagonalReduction
  towerHeight : LatticeLipschitzReduction
  towerEstimate : FixedPointLatticeReduction
  weightedLowerBound : InitialStageReduction
  frameBound : StageEstimateReduction
  towerComparison : ExceptionalPrimeReduction
  shearDisplacement : PrimeExceptionReduction
  independence2 : GrowthControlReduction
  independentInput : inverseRenamingNearFixedReduction
  pairedProcess2 : FrameExistenceReduction
  stabilizerLaws2 : FrameLemmaReduction
  degreeLower : FullStageReduction
  uniformInput : NormBoundReduction
  frameExistence3 : DescentStepReduction
  scaledReduction2 : WeightLowerBoundReduction
  jointInput : IntersectionBoundReduction
  localLattice2 : DistanceCaseReduction
  frameEvaluation : TotalVariationReduction
  renamingControl : AtomCountReduction
  towerBound8 : ScaledDistanceReduction
  corner : RectangleThresholdReduction
  pairComparison : WitnessExistenceReduction
  stageLowerBound : WitnessCaseReduction
  congruence : MasterChainReduction
  liouville : LiouvilleReduction
  reduction : WeightedColumnReduction
  atomBound : auxiliaryLawsStatement
  evaluationInput : PrimeSelectionReduction2
  pairedConsequence : DistanceStepReduction
  finalConclusion : liouvilleChainImplication
  chartSize : ParameterChoiceReduction
  auxiliary_constant_growth_bounds : auxiliaryThresholdReduction

end ArithmeticCore.E.InfiniteDepthScaling
