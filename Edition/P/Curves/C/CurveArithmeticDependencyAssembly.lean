/- Reading edition
Organizes implications among function field, valuation, reduction and scheme results and
combines them into the inputs for explicit bounds and two-variety arguments.
-/

import P.Curves.I.IntegralClosureModelsAndCurveGeometry

namespace ArithmeticCore.SmoothCurveData
open MilnorWood2

structure FieldArithmeticInputs : Prop where
  closure : Field.IntegralClosureProperties
  slope : Field.PoleBoundedDimension.WittWeightAtLeast
  regular : Field.LocalAlgebraProperties
  surjective_to_field : Field.IntegralClosureReductionSurjective

def SeparatingParametersOfFieldInputs : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis
def ScaledApproximationOfDedekindData : Prop := DedekindOverringProperties → ApproximationConditions
def StandardChartsOfFieldInputs : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → DedekindOverringProperties → IntegralClosureChartProperties
def KernelLocalDataOfStandardCharts : Prop := IntegralClosureChartProperties → DedekindOverringProperties → FieldProperties
def IndependenceOfLocalApproximation : Prop := DedekindOverringProperties → ApproximationConditions → FieldProperties → PairChoiceIndependence
def RiemannRochGenusFromInputs : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → IntegralClosureChartProperties → FieldProperties → RiemannRochGenusRealization
def ReductionOfStandardCharts : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → IntegralClosureChartProperties → Reduction2
def LocalGeneratorImplication : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → IntegralClosureChartProperties → DedekindOverringProperties → ApproximationConditions → FieldProperties → LocalIntegralGenerator
def LocalBoundsOfKernelData : Prop := SeparatingDifferentialBasis → FieldProperties → LocalDifferentialDerivativeCriterion
def TraceDualBoundsOfMonicGenerator : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → IntegralClosureChartProperties → DedekindOverringProperties → LocalIntegralGenerator → LocalDifferentialDerivativeCriterion → TraceDualityCriterion
def GenusTheoryOfTraceDualBounds : Prop := SeparatingDifferentialBasis → IntegralClosureChartProperties → PairChoiceIndependence → RiemannRochGenusRealization → Reduction2 → TraceDualityCriterion → GenusAndRegularFormsDimension
def SmoothChartsOfLocalData : Prop := SeparatingDifferentialBasis → DedekindOverringProperties → FieldProperties → AffineDedekindModelSmoothness
def TensorDomainOfFieldProperties : Prop := SeparatingDifferentialBasis → MainInputs
def BaseChangeOfTensorDomain : Prop := SeparatingDifferentialBasis → MainInputs → FunctionFieldBaseChangeProperties
def GenusInvarianceOfBaseChange : Prop := FieldArithmeticInputs → IntegralClosureChartProperties → GenusAndRegularFormsDimension → AffineDedekindModelSmoothness → FunctionFieldBaseChangeProperties → GenusPreservedByBaseChange
def LocalDimensionOfIntegralDichotomy : Prop := IntegralClosureChartProperties → DedekindOverringProperties → ApproximationConditions → FieldProperties → RiemannRochGenusRealization → ExistsSinglePoleFunction
def PoleSpaceBoundsOfKernelData : Prop := FieldProperties → RiemannRochUpperBound
def GlobalBoundsOfPoleSpaceBounds : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → IntegralClosureChartProperties → FieldProperties → ExistsSinglePoleFunction → RiemannRochUpperBound → WeightedPoleSpaceRealization
def PoleDegreeBoundsOfStandardCharts : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → IntegralClosureChartProperties → PoleSpaceDegreeBounds
def ReductionBoundsOfGenusInvariance : Prop := FieldArithmeticInputs → GenusAndRegularFormsDimension → FunctionFieldBaseChangeProperties → GenusPreservedByBaseChange → DegreeLe2 → Estimates8 →
  ValuationExtensionExists
def ValuationPowerOfCompletionBounds : Prop := DvrCompletionExists → Bounded2 → ChineseRemainderApprox
def GenericFiberOfEtaleCharts : Prop := ChartRingProperties → EtaleImageProperties → GenericFiberChartProperties
def KernelMatrixOfEtaleCharts : Prop := ChartRingProperties → EtaleImageProperties → Estimates8 → RelativeHeightBoundsExist
def ImplicationChain : Prop := ChartRingProperties → EtaleImageProperties → Estimates8 → ModelValuationProperties
def ComponentReductionOfGenericRoots : Prop := ModelValuationProperties → EtaleImageProperties → Estimates8 → ComponentChartReduction
def ComponentGermsOfChartReduction : Prop := DedekindOverringProperties → ChartRingProperties → Estimates8 → GenericFiberChartProperties → ModelValuationProperties → ComponentChartReduction → ComponentGermExistence
def GermUniquenessOfGenericRoots : Prop := ModelValuationProperties → ComponentGermUniqueness
def LocalPoleEquationsOfGenericRoots : Prop := IntegralClosureChartProperties → FieldProperties → Estimates8 → ModelValuationProperties → LocalPoleEquationProperties
def PoleApproximationOfGenericFiber : Prop := IntegralClosureChartProperties → FieldProperties → DedekindOverringProperties → ApproximationConditions → GenericFiberChartProperties → PoleApproximation
def AssemblyOfLocalPoleApproximation : Prop := IntegralClosureChartProperties → DedekindOverringProperties → Estimates8 → ComponentGermUniqueness → LocalPoleEquationProperties → PoleApproximation → Assembly
def SimultaneousPolesOfAssembly : Prop := SeparatingDifferentialBasis → IntegralClosureChartProperties → ChineseRemainderApprox → Generate2 → PoleApproximation → Assembly → SimultaneousPoleApproximation
def DegreeTheoryOfSimultaneousPoles : Prop := SeparatingDifferentialBasis → IntegralClosureChartProperties → FieldProperties → ModelValuationProperties → Estimates8 → SimultaneousPoleApproximation → LocalFinrankBound
def ScaledPeriodsOfCompletionBounds : Prop := MainInputs → ChartRingProperties → DvrCompletionExists → Bounded2 → ModelValuationProperties → SectionLatticeExistence
def ReductionDimensionOfScaledPeriods : Prop := ModelValuationProperties → Estimates8 → SectionLatticeExistence → ReductionPreservesDimension
def ReducedPoleDivisorOfDegreeTheory : Prop := FieldProperties → ModelValuationProperties → Estimates8 → ComponentGermExistence → LocalPoleEquationProperties → LocalFinrankBound → ReducedPoleDivisorExistence
def ReducedBoundsOfDimensionPreservation : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → RiemannRochUpperBound → PoleSpaceDegreeBounds → ModelValuationProperties → LocalPoleEquationProperties → LocalFinrankBound → ReductionPreservesDimension →
  ReducedDivisorDegreeAndPoleBounds
def ValuationUniquenessOfReducedBounds : Prop := SeparatingDifferentialBasis → ComponentGermUniqueness → LocalFinrankBound → ReducedPoleDivisorExistence → ReducedDivisorDegreeAndPoleBounds → ComponentValuationUniqueness
def ModelBaseChangeOfAtlasBaseChange : Prop := MainInputs → FunctionFieldBaseChangeProperties → UnramifiedSimpleExtension → AtlasAdjoinRootBaseChange → ModelAdjoinRootBaseChange
def UniqueLiftOfComponentValuation : Prop := Estimates8 → UnramifiedSimpleExtension → ModelAdjoinRootBaseChange → ComponentValuationUniqueness → UniqueValuationAboveComponent
def ComponentFieldOfUniqueValuation : Prop := Estimates8 → ModelValuationProperties → UniqueValuationAboveComponent → ComponentFunctionField
def ChartReductionOfEtaleDerivations : Prop := DedekindOverringProperties → EtaleCoordinateDerivation → Estimates8 → GenericFiberChartProperties → ModelValuationProperties → ChartDerivationReduction
def DifferentialReductionOfChartReduction : Prop := ComponentGermExistence → ChartDerivationReduction → RegularDifferentialReduction
def GenusBoundOfDifferentialReduction : Prop := SeparatingDifferentialBasis → GenusAndRegularFormsDimension → GenericFiberChartProperties → ReductionPreservesDimension → ChartDerivationReduction → RegularDifferentialReduction → GenusLeResidueGenus
def StepCancellationOfGenusBound : Prop := SeparatingDifferentialBasis → GenusAndRegularFormsDimension → WeightedPoleSpaceRealization → PoleSpaceDegreeBounds → DegreeLe2 → ReductionPreservesDimension → ReducedPoleDivisorExistence →
  ReducedDivisorDegreeAndPoleBounds → ComponentFunctionField → GenusLeResidueGenus → ReductionPreservesGenus
def ResidueFiltrationsOfCancellation : Prop := GenusAndRegularFormsDimension → RelativeHeightBoundsExist → ModelValuationProperties → ReductionPreservesGenus → FinitePlaceValuationMembership → GoodReductionCriterion2
def SmoothClosuresOfChartSmoothness : Prop := FieldArithmeticInputs → IntegralClosureChartProperties → GenusAndRegularFormsDimension → AffineDedekindModelSmoothness → SmoothClosuresOfGoodReduction
def EtaleAtlasImplication : Prop := orthogonalCore → RegularFunctionsAndAffineCenters → LocalAffinePresentation → ExistsEtaleAtlas
def SchemeInputConsequence : Prop := GenericFiberOpenAndFunctionField → SmoothModelRelativeDimensionOne
def CurveValuationsOfAffineCharts : Prop := DedekindOverringProperties → EtaleImageProperties → ChartRingProperties → orthogonalCore → RegularFunctionsAndAffineCenters → LocalAffinePresentation → CurveValuationProperties
def PointsImplication : Prop := CurveValuationProperties → PointsEquivPlaces
def LocalCurveDataOfValuations : Prop := DedekindOverringProperties → FieldProperties → RegularFunctionsAndAffineCenters → CurveValuationProperties → SubalgebrasOfAffinePairCover
def TensorExtensionOfCurveValuations : Prop := CurveValuationProperties → ExtensionProperty
def BirationalOfTensorExtension : Prop := ExtensionProperty → Birational2
def PresentationImplication : Prop := IntegralClosureOverlap → ExistsPresentation
def ModelPropertiesOfAuxiliaryBounds : Prop := IntegralClosureOverlap → IntegralClosureModelSeparated → ModelPropernessAndSmoothness
def GenericFiberOfAuxiliaryBounds : Prop := IntegralClosureOverlap → GluedModelGenericFiber
def ModelTensorDataOfTensorDomain : Prop := MainInputs → ModelGeometricallyIntegral
def ModelAssemblyOfSmoothCharts : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → IntegralClosureChartProperties → AffineDedekindModelSmoothness → ModelPropernessAndSmoothness → ModelGeometricallyIntegral → SmoothCurveOfIntegralClosureModel
def LaurentFramesOfBirational : Prop := Birational2 → FiniteModelRepresentatives
def CurveFieldPropertiesOfSections : Prop := GenusAndRegularFormsDimension → CurveValuationProperties → AlgebraicFunctionsAreConstant → PointsEquivPlaces → CurveFunctionFieldComparison
def CurveModelsOfIndependentSections : Prop := FieldProperties → RationalPlacesAndLaurentEmbeddings → RegularFunctionsAndAffineCenters → CurveValuationProperties → PointsEquivPlaces → LocalExpansionsExist
def ReductionOfHeightAndModelInputs : Prop := ExistsPresentation → SmoothCurveOfIntegralClosureModel → CurveFromFunctionField
def GenusComparisonOfModelInputs : Prop := GenusAndRegularFormsDimension → SubalgebrasOfAffinePairCover → Birational2 → ExistsPresentation → SmoothCurveOfIntegralClosureModel → CurveFunctionFieldComparison → GenusComparison
def GenusInputsOfGeometricData : Prop := GoodReductionCriterion2 → SmoothClosuresOfGoodReduction → ExistsEtaleAtlas → GenericFiberOpenAndFunctionField → SmoothModelRelativeDimensionOne → Birational2 → ExistsPresentation →
  ModelPropernessAndSmoothness → GluedModelGenericFiber → SmoothCurveOfIntegralClosureModel → CurveFunctionFieldComparison → GoodReductionCharacterization
def FinalCurveInputsOfGenusAndReduction : Prop := GenusAndRegularFormsDimension → AlgEquivInvariance → CurveFunctionFieldComparison → LocalExpansionsExist → CurveFromFunctionField → GoodReductionCharacterization → FinitePlaceValuationMembership →
  HeightStatementEquivalence

structure AuxiliaryParameterEstimates : Prop where
  setup5 : SeparatingParametersOfFieldInputs
  normalize3 : DedekindOverringProperties
  reduction4 : ScaledApproximationOfDedekindData
  lifting : StandardChartsOfFieldInputs
  descent3 : KernelLocalDataOfStandardCharts
  transfer10 : IndependenceOfLocalApproximation
  comparison7 : RiemannRochGenusFromInputs
  specialisation : ReductionOfStandardCharts
  monicRelation2 : LocalGeneratorImplication
  relationBound : LocalBoundsOfKernelData
  integrality2 : TraceDualBoundsOfMonicGenerator
  conjugates : GenusTheoryOfTraceDualBounds
  galoisBounds : SmoothChartsOfLocalData
  companion : TensorDomainOfFieldProperties
  secondCompanion : BaseChangeOfTensorDomain
  heightBound8 : GenusInvarianceOfBaseChange
  rootBound : CommonExtension
  discriminant2 : LocalDimensionOfIntegralDichotomy
  resultant2 : PoleSpaceBoundsOfKernelData
  normBound4 : GlobalBoundsOfPoleSpaceBounds
  traceBound : PoleDegreeBoundsOfStandardCharts
  degreeBound12 : RationalPlacesAndLaurentEmbeddings
  degreeLe : DegreeLe2
  coefficients3 : AlgEquivInvariance
  estimates2 : Estimates8
  auxiliary2 : ReductionBoundsOfGenusInvariance
  interpolation : ChartRingProperties
  extrapolation : EtaleImageProperties
  vanishing2 : EtaleCoordinateDerivation
  nonvanishing : DvrCompletionExists
  bounded4 : Bounded2
  valuationPower : ValuationPowerOfCompletionBounds
  generate2 : Generate2
  generated3 : GenericFiberOfEtaleCharts
  closure4 : KernelMatrixOfEtaleCharts
  finiteness4 : ImplicationChain
  conclusion5 : ComponentReductionOfGenericRoots
  baseInput5 : ComponentGermsOfChartReduction
  fieldInput : GermUniquenessOfGenericRoots
  curveInput : LocalPoleEquationsOfGenericRoots
  modelInput : PoleApproximationOfGenericFiber
  coordinateInput2 : AssemblyOfLocalPoleApproximation
  divisorInput : SimultaneousPolesOfAssembly
  degreeInput2 : DegreeTheoryOfSimultaneousPoles
  heightInput2 : ScaledPeriodsOfCompletionBounds
  localInput4 : ReductionDimensionOfScaledPeriods
  valuationInput5 : ReducedPoleDivisorOfDegreeTheory
  extensionInput2 : ReducedBoundsOfDimensionPreservation
  ramificationInput : ValuationUniquenessOfReducedBounds
  ramificationModulus : UnramifiedSimpleExtension
  modulusInput : AtlasAdjoinRootBaseChange
  differentialInput2 : ModelBaseChangeOfAtlasBaseChange
  formInput : UniqueLiftOfComponentValuation
  derivationInput : ComponentFieldOfUniqueValuation
  linearInput : ChartReductionOfEtaleDerivations
  basisInput2 : DifferentialReductionOfChartReduction
  pairingInput : GenusBoundOfDifferentialReduction
  orthogonalityInput : StepCancellationOfGenusBound
  projectionInput : FinitePlaceValuationMembership
  subspaceInput : ResidueFiltrationsOfCancellation
  coreInput : SmoothClosuresOfChartSmoothness
  orthogonalCore2 : orthogonalCore
  chartInput2 : RegularFunctionsAndAffineCenters
  jacobianChart : LocalAffinePresentation
  atlasExistenceReduction : EtaleAtlasImplication
  atlasInput : GenericFiberOpenAndFunctionField
  chartReduction : SchemeInputConsequence
  kernelInput : CurveValuationsOfAffineCharts
  penultimateReduction : AlgebraicFunctionsAreConstant
  kernelReduction : PointsImplication
  mapReduction : LocalCurveDataOfValuations
  birationalInput : TensorExtensionOfCurveValuations
  birationalWitness : BirationalOfTensorExtension
  matrixInput : IntegralClosureOverlap
  globalMatrixApproximationBound : PresentationImplication
  approximationInput : IntegralClosureModelSeparated
  globalInput : ModelPropertiesOfAuxiliaryBounds
  localBound2 : GenericFiberOfAuxiliaryBounds
  globalBound : ModelTensorDataOfTensorDomain
  groupInput : ModelAssemblyOfSmoothCharts
  semiabelianInput : LaurentFramesOfBirational
  semiabelianBasicExamples : CurveFieldPropertiesOfSections
  exampleInput : CurveModelsOfIndependentSections
  structureInput2 : ReductionOfHeightAndModelInputs
  comparisonInput6 : GenusComparisonOfModelInputs
  finalReduction : GenusInputsOfGeometricData
  conclusion6 : FinalCurveInputsOfGenusAndReduction

structure ExplicitBoundsAndTwoVarietyInputs : Prop where
  curveFieldComparison : CurveFunctionFieldComparison
  curve_model_input : LocalExpansionsExist
  genus_input : GoodReductionCharacterization
  reduction_input : CurveFromFunctionField
  pushout_input : GenusComparison
  birational : Birational2
  structureData3 : HeightStatementEquivalence
  classes : FiniteModelRepresentatives
  classes_input : GenusAndRegularFormsDimension
  familyData : FunctionFieldBaseChangeProperties
  lift10 : GenusPreservedByBaseChange
  commonExt : CommonExtension
  descend3 : ValuationExtensionExists
  transport : AlgEquivInvariance
  standard : IntegralClosureChartProperties
  jetLift : Estimates8
  orderValuationSubring : FinitePlaceValuationMembership

theorem AuxiliaryParameterEstimates.top (s : AuxiliaryParameterEstimates) (e : FieldArithmeticInputs) : ExplicitBoundsAndTwoVarietyInputs :=
  have hExtension12 := s.setup5 e
  have hNormalize4 := s.normalize3
  have homogeneousComponent_eval_eq_zero2 := s.reduction4 hNormalize4
  have hGeneratorData2 := s.lifting e hExtension12 hNormalize4
  have hLocalData9 := s.descent3 hGeneratorData2 hNormalize4
  have independent' := s.transfer10 hNormalize4 homogeneousComponent_eval_eq_zero2 hLocalData9
  have hGeneratorAux2 := s.comparison7 e hExtension12 hGeneratorData2 hLocalData9
  have hExtensionAuxiliary := s.specialisation e hExtension12 hGeneratorData2
  have generator' := s.monicRelation2 e hExtension12 hGeneratorData2 hNormalize4 homogeneousComponent_eval_eq_zero2 hLocalData9
  have hIntegralityAux := s.relationBound hExtension12 hLocalData9
  have hIntegrality := s.integrality2 e hExtension12 hGeneratorData2 hNormalize4 generator' hIntegralityAux
  have hArithmeticData2 := s.conjugates hExtension12 hGeneratorData2 independent' hGeneratorAux2 hExtensionAuxiliary hIntegrality
  have hHeightAux18 := s.galoisBounds hExtension12 hNormalize4 hLocalData9
  have hCompanion4 := s.companion hExtension12
  have hSecondCompanion2 := s.secondCompanion hExtension12 hCompanion4
  have hHeightBound33 := s.heightBound8 e hGeneratorData2 hArithmeticData2 hHeightAux18 hSecondCompanion2
  have hFieldAux14 := s.rootBound
  have hDiscriminant2 := s.discriminant2 hGeneratorData2 hNormalize4 homogeneousComponent_eval_eq_zero2 hLocalData9 hGeneratorAux2
  have hNormAux7 := s.resultant2 hLocalData9
  have hNormBound27 := s.normBound4 e hExtension12 hGeneratorData2 hLocalData9 hDiscriminant2 hNormAux7
  have hDegreeAux13 := s.traceBound e hExtension12 hGeneratorData2
  have hDegreeBound18 := s.degreeBound12
  have hDegreeLe7 := s.degreeLe
  have hCoefficients := s.coefficients3
  have hEstimates3 := s.estimates2
  have hAuxiliary5 := s.auxiliary2 e hArithmeticData2 hSecondCompanion2 hHeightBound33 hDegreeLe7 hEstimates3
  have hExtrapolationInput := s.interpolation
  have hExtrapolation := s.extrapolation
  have hVanishing6 := s.vanishing2
  have hNonvanishing6 := s.nonvanishing
  have bounded' := s.bounded4
  have hNonvanishingBound := s.valuationPower hNonvanishing6 bounded'
  have hGenerate := s.generate2
  have hGenerated11 := s.generated3 hExtrapolationInput hExtrapolation
  have hClosure17 := s.closure4 hExtrapolationInput hExtrapolation hEstimates3
  have hFiniteness2 := s.finiteness4 hExtrapolationInput hExtrapolation hEstimates3
  have hConclusion8 := s.conclusion5 hFiniteness2 hExtrapolation hEstimates3
  have hBaseInput9 := s.baseInput5 hNormalize4 hExtrapolationInput hEstimates3 hGenerated11 hFiniteness2 hConclusion8
  have hFiniteAux3 := s.fieldInput hFiniteness2
  have hCurveInput4 := s.curveInput hGeneratorData2 hLocalData9 hEstimates3 hFiniteness2
  have match' := s.modelInput hGeneratorData2 hLocalData9 hNormalize4 homogeneousComponent_eval_eq_zero2 hGenerated11
  have hCurveMatch := s.coordinateInput2 hGeneratorData2 hNormalize4 hEstimates3 hFiniteAux3 hCurveInput4 match'
  have hGenerationAux := s.divisorInput hExtension12 hGeneratorData2 hNonvanishingBound hGenerate match' hCurveMatch
  have hDegreeTheory := s.degreeInput2 hExtension12 hGeneratorData2 hLocalData9 hFiniteness2 hEstimates3 hGenerationAux
  have hCompanionBound := s.heightInput2 hCompanion4 hExtrapolationInput hNonvanishing6 bounded' hFiniteness2
  have dimension' := s.localInput4 hFiniteness2 hEstimates3 hCompanionBound
  have hCurveAux4 := s.valuationInput5 hLocalData9 hFiniteness2 hEstimates3 hBaseInput9 hCurveInput4 hDegreeTheory
  have hDimensionAux2 := s.extensionInput2 e hExtension12 hNormAux7 hDegreeAux13 hFiniteness2 hCurveInput4 hDegreeTheory dimension'
  have hSpaceEq := s.ramificationInput hExtension12 hFiniteAux3 hDegreeTheory hCurveAux4 hDimensionAux2
  have hDifferentialAux := s.ramificationModulus
  have hModulusInput := s.modulusInput
  have hDifferentialInput := s.differentialInput2 hCompanion4 hSecondCompanion2 hDifferentialAux hModulusInput
  have hDifferentialEstimate := s.formInput hEstimates3 hDifferentialAux hDifferentialInput hSpaceEq
  have hFiniteEstimate2 := s.derivationInput hEstimates3 hFiniteness2 hDifferentialEstimate
  have derive' := s.linearInput hNormalize4 hVanishing6 hEstimates3 hGenerated11 hFiniteness2
  have hPairingAux2 := s.basisInput2 hBaseInput9 derive'
  have hPairingInput := s.pairingInput hExtension12 hArithmeticData2 hGenerated11 dimension' derive' hPairingAux2
  have hDerived := s.orthogonalityInput hExtension12 hArithmeticData2 hNormBound27 hDegreeAux13 hDegreeLe7 dimension' hCurveAux4
    hDimensionAux2 hFiniteEstimate2 hPairingInput
  have hFieldInput4 := s.projectionInput
  have hSubspaceInput := s.subspaceInput hArithmeticData2 hClosure17 hFiniteness2 hDerived hFieldInput4
  have hArithmeticAux2 := s.coreInput e hGeneratorData2 hArithmeticData2 hHeightAux18
  have exists_specialization_subalgebra := s.orthogonalCore2
  have sections' := s.chartInput2
  have hAtlasInput2 := s.jacobianChart
  have hAtlasExistenceReduction := s.atlasExistenceReduction exists_specialization_subalgebra sections' hAtlasInput2
  have hChartInput2 := s.atlasInput
  have hChartReduction := s.chartReduction hChartInput2
  have hKernelInput := s.kernelInput hNormalize4 hExtrapolation hExtrapolationInput exists_specialization_subalgebra sections' hAtlasInput2
  have hScalarAux2 := s.penultimateReduction
  have finiteness_step_of_nonempty_scheme := s.kernelReduction hKernelInput
  have hKernelAux2 := s.mapReduction hNormalize4 hLocalData9 sections' hKernelInput
  have exists_embedding_extension := s.birationalInput hKernelInput
  have hEquivInput := s.birationalWitness exists_embedding_extension
  have hMatrixData := s.matrixInput
  have hGlobalMatrixApproximationBound := s.globalMatrixApproximationBound hMatrixData
  have hApproximationInput := s.approximationInput
  have hGlobalInput4 := s.globalInput hMatrixData hApproximationInput
  have hLocalBound19 := s.localBound2 hMatrixData
  have hGlobalBound := s.globalBound hCompanion4
  have hGroupInput := s.groupInput e hExtension12 hGeneratorData2 hHeightAux18 hGlobalInput4 hGlobalBound
  have hEquivAux4 := s.semiabelianInput hEquivInput
  have words' := s.semiabelianBasicExamples hArithmeticData2 hKernelInput hScalarAux2 finiteness_step_of_nonempty_scheme
  have hSectionAux3 := s.exampleInput hLocalData9 hDegreeBound18 sections' hKernelInput finiteness_step_of_nonempty_scheme
  have hModelInput6 := s.structureInput2 hGlobalMatrixApproximationBound hGroupInput
  have hComparisonInput5 := s.comparisonInput6 hArithmeticData2 hKernelAux2 hEquivInput hGlobalMatrixApproximationBound hGroupInput words'
  have hLocalModel6 := s.finalReduction hSubspaceInput hArithmeticAux2 hAtlasExistenceReduction hChartInput2 hChartReduction hEquivInput hGlobalMatrixApproximationBound
    hGlobalInput4 hLocalBound19 hGroupInput words'
  have hModelAux7 := s.conclusion6 hArithmeticData2 hCoefficients words' hSectionAux3 hModelInput6 hLocalModel6 hFieldInput4
  ⟨words', hSectionAux3, hLocalModel6, hModelInput6, hComparisonInput5, hEquivInput, hModelAux7, hEquivAux4, hArithmeticData2,
    hSecondCompanion2, hHeightBound33, hFieldAux14, hAuxiliary5, hCoefficients, hGeneratorData2, hEstimates3, hFieldInput4⟩

end ArithmeticCore.SmoothCurveData
