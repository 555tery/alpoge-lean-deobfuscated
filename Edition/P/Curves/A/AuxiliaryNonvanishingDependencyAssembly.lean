/- Reading edition
Organizes field and valuation prerequisites and combines pole-order formulas, integral
chart properties and residue data into stage representatives, step bounds and auxiliary
nonvanishing modulo primes.
-/

import P.Curves.M.MarkedCurveReductionCriteria

namespace ArithmeticCore.SmoothCurveData
open MilnorWood2

structure ExtendedFieldInputs : Prop extends FieldArithmeticInputs where
  cells : Genus2.LaurentFiltrations.CellDecomposition
  place_properties : Field.PlaceProperties
  closureBound : Field.PoleFunctionExists
  order_nonpos_and_gap_encard_eq : Field.RegularRingFacts
  reduction5 : Field.ReductionPreservesDimension
  expansion : Field.CompatibleExpansionReductionExistence
  residueInput2 : Field.PoleBoundedDimension.RiemannRochGenusRealization

structure CurveArithmeticPrerequisites : Prop extends ExtendedFieldInputs where
  hExtension12 : SeparatingDifferentialBasis
  hNormalize4 : DedekindOverringProperties
  scaled3 : ApproximationConditions
  hGeneratorData2 : IntegralClosureChartProperties
  hLocalData9 : FieldProperties
  independent' : PairChoiceIndependence
  hGeneratorAux2 : RiemannRochGenusRealization
  hExtensionAuxiliary : Reduction2
  generator' : LocalIntegralGenerator
  hIntegralityAux : LocalDifferentialDerivativeCriterion
  hIntegrality : TraceDualityCriterion
  hArithmeticData2 : GenusAndRegularFormsDimension
  hHeightAux18 : AffineDedekindModelSmoothness
  hCompanion4 : MainInputs
  hSecondCompanion2 : FunctionFieldBaseChangeProperties
  hHeightBound33 : GenusPreservedByBaseChange
  hFieldAux14 : CommonExtension
  hDiscriminant2 : ExistsSinglePoleFunction
  hNormAux7 : RiemannRochUpperBound
  hNormBound27 : WeightedPoleSpaceRealization
  hDegreeAux13 : PoleSpaceDegreeBounds
  hDegreeBound18 : RationalPlacesAndLaurentEmbeddings
  hDegreeLe7 : DegreeLe2
  hCoefficients : AlgEquivInvariance
  hEstimates3 : Estimates8
  hAuxiliary5 : ValuationExtensionExists
  hExtrapolationInput : ChartRingProperties
  hExtrapolation : EtaleImageProperties
  hVanishing6 : EtaleCoordinateDerivation
  hNonvanishing6 : DvrCompletionExists
  bounded' : Bounded2
  hNonvanishingBound : ChineseRemainderApprox
  hGenerate : Generate2
  hGenerated11 : GenericFiberChartProperties
  hClosure17 : RelativeHeightBoundsExist
  hFiniteness2 : ModelValuationProperties
  hConclusion8 : ComponentChartReduction
  hBaseInput9 : ComponentGermExistence
  hFiniteAux3 : ComponentGermUniqueness
  hCurveInput4 : LocalPoleEquationProperties
  match' : PoleApproximation
  hCurveMatch : Assembly
  hGenerationAux : SimultaneousPoleApproximation
  hDegreeTheory : LocalFinrankBound
  hCompanionBound : SectionLatticeExistence
  dimension' : ReductionPreservesDimension
  hCurveAux4 : ReducedPoleDivisorExistence
  hDimensionAux2 : ReducedDivisorDegreeAndPoleBounds
  hSpaceEq : ComponentValuationUniqueness
  hDifferentialAux : UnramifiedSimpleExtension
  hModulusInput : AtlasAdjoinRootBaseChange
  hDifferentialInput : ModelAdjoinRootBaseChange
  hDifferentialEstimate : UniqueValuationAboveComponent
  hFiniteEstimate2 : ComponentFunctionField
  derive' : ChartDerivationReduction
  hPairingAux2 : RegularDifferentialReduction
  hPairingInput : GenusLeResidueGenus
  hDerived : ReductionPreservesGenus
  hFieldInput4 : FinitePlaceValuationMembership
  hSubspaceInput : GoodReductionCriterion2
  hArithmeticAux2 : SmoothClosuresOfGoodReduction
  exists_specialization_subalgebra : orthogonalCore
  sections' : RegularFunctionsAndAffineCenters
  hAtlasInput2 : LocalAffinePresentation
  hAtlasExistenceReduction : ExistsEtaleAtlas
  hChartInput2 : GenericFiberOpenAndFunctionField
  hChartReduction : SmoothModelRelativeDimensionOne
  hKernelInput : CurveValuationProperties
  hScalarAux2 : AlgebraicFunctionsAreConstant
  hSections7 : PointsEquivPlaces
  hKernelAux2 : SubalgebrasOfAffinePairCover
  exists_embedding_extension : ExtensionProperty
  hEquivInput : Birational2
  hMatrixData : IntegralClosureOverlap
  hGlobalMatrixApproximationBound : ExistsPresentation
  hApproximationInput : IntegralClosureModelSeparated
  hGlobalInput4 : ModelPropernessAndSmoothness
  hLocalBound19 : GluedModelGenericFiber
  hGlobalBound : ModelGeometricallyIntegral
  hGroupInput : SmoothCurveOfIntegralClosureModel
  hEquivAux4 : FiniteModelRepresentatives
  words' : CurveFunctionFieldComparison
  hSectionAux3 : LocalExpansionsExist
  hModelInput6 : CurveFromFunctionField
  hComparisonInput5 : GenusComparison
  hLocalModel6 : GoodReductionCharacterization
  hModelAux7 : HeightStatementEquivalence

theorem AuxiliaryParameterEstimates.before (s : AuxiliaryParameterEstimates) (f : ExtendedFieldInputs) : CurveArithmeticPrerequisites :=
  have e := f.toFieldArithmeticInputs
  have hExtension12 := s.setup5 e
  have hNormalize4 := s.normalize3
  have scaled3 := s.reduction4 hNormalize4
  have hGeneratorData2 := s.lifting e hExtension12 hNormalize4
  have hLocalData9 := s.descent3 hGeneratorData2 hNormalize4
  have independent' := s.transfer10 hNormalize4 scaled3 hLocalData9
  have hGeneratorAux2 := s.comparison7 e hExtension12 hGeneratorData2 hLocalData9
  have hExtensionAuxiliary := s.specialisation e hExtension12 hGeneratorData2
  have generator' := s.monicRelation2 e hExtension12 hGeneratorData2 hNormalize4 scaled3 hLocalData9
  have hIntegralityAux := s.relationBound hExtension12 hLocalData9
  have hIntegrality := s.integrality2 e hExtension12 hGeneratorData2 hNormalize4 generator' hIntegralityAux
  have hArithmeticData2 := s.conjugates hExtension12 hGeneratorData2 independent' hGeneratorAux2 hExtensionAuxiliary hIntegrality
  have hHeightAux18 := s.galoisBounds hExtension12 hNormalize4 hLocalData9
  have hCompanion4 := s.companion hExtension12
  have hSecondCompanion2 := s.secondCompanion hExtension12 hCompanion4
  have hHeightBound33 := s.heightBound8 e hGeneratorData2 hArithmeticData2 hHeightAux18 hSecondCompanion2
  have hFieldAux14 := s.rootBound
  have hDiscriminant2 := s.discriminant2 hGeneratorData2 hNormalize4 scaled3 hLocalData9 hGeneratorAux2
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
  have match' := s.modelInput hGeneratorData2 hLocalData9 hNormalize4 scaled3 hGenerated11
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
  have hSections7 := s.kernelReduction hKernelInput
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
  have words' := s.semiabelianBasicExamples hArithmeticData2 hKernelInput hScalarAux2 hSections7
  have hSectionAux3 := s.exampleInput hLocalData9 hDegreeBound18 sections' hKernelInput hSections7
  have hModelInput6 := s.structureInput2 hGlobalMatrixApproximationBound hGroupInput
  have hComparisonInput5 := s.comparisonInput6 hArithmeticData2 hKernelAux2 hEquivInput hGlobalMatrixApproximationBound hGroupInput words'
  have hLocalModel6 := s.finalReduction hSubspaceInput hArithmeticAux2 hAtlasExistenceReduction hChartInput2 hChartReduction hEquivInput hGlobalMatrixApproximationBound
    hGlobalInput4 hLocalBound19 hGroupInput words'
  have hModelAux7 := s.conclusion6 hArithmeticData2 hCoefficients words' hSectionAux3 hModelInput6 hLocalModel6 hFieldInput4
  ⟨f, hExtension12, hNormalize4, scaled3, hGeneratorData2, hLocalData9, independent', hGeneratorAux2, hExtensionAuxiliary, generator', hIntegralityAux,
    hIntegrality, hArithmeticData2, hHeightAux18, hCompanion4, hSecondCompanion2, hHeightBound33, hFieldAux14, hDiscriminant2, hNormAux7,
    hNormBound27, hDegreeAux13, hDegreeBound18, hDegreeLe7, hCoefficients, hEstimates3, hAuxiliary5, hExtrapolationInput,
    hExtrapolation, hVanishing6, hNonvanishing6, bounded', hNonvanishingBound, hGenerate, hGenerated11, hClosure17, hFiniteness2,
    hConclusion8, hBaseInput9, hFiniteAux3, hCurveInput4, match', hCurveMatch, hGenerationAux, hDegreeTheory, hCompanionBound, dimension',
    hCurveAux4, hDimensionAux2, hSpaceEq, hDifferentialAux, hModulusInput, hDifferentialInput, hDifferentialEstimate,
    hFiniteEstimate2, derive', hPairingAux2, hPairingInput, hDerived, hFieldInput4, hSubspaceInput, hArithmeticAux2, exists_specialization_subalgebra,
    sections', hAtlasInput2, hAtlasExistenceReduction, hChartInput2, hChartReduction, hKernelInput, hScalarAux2, hSections7,
    hKernelAux2, exists_embedding_extension, hEquivInput, hMatrixData, hGlobalMatrixApproximationBound, hApproximationInput, hGlobalInput4, hLocalBound19, hGlobalBound,
    hGroupInput, hEquivAux4, words', hSectionAux3, hModelInput6, hComparisonInput5, hLocalModel6, hModelAux7⟩

def PoleOrderFormulaOfPrerequisites : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure
def GenusZeroOfPoleOrderFormula : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → GenusZeroGeneratorCriterion
def LaurentNormalizationOfPoleOrder : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → NormalizedLaurentExpansion
def LocalModelInputOfPrerequisites : Prop := CurveArithmeticPrerequisites → SmoothFiniteParameterClosures
def AuxiliaryChartInput : Prop := CurveArithmeticPrerequisites → ReductionOfParameterClosure
def IntegralChartsOfPoleOrder : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → PoleParameterClosureProperties
def ModelConstructionInput : Prop := CurveArithmeticPrerequisites → DominatedGermExistence
def ModelCompatibilityInput : Prop := CurveArithmeticPrerequisites → MarkedGermUniquenessAndLifting
def ModelConstructionOfCompatibility : Prop := CurveArithmeticPrerequisites → DominatedGermExistence → MarkedGermUniquenessAndLifting → MarkedValuationRefinement
def ModelComparisonOfConstruction : Prop := CurveArithmeticPrerequisites → DominatedGermExistence → MarkedGermUniquenessAndLifting → MarkedValuationRefinement → SimultaneousMarkedApproximation
def ModelComparisonInput : Prop := CurveArithmeticPrerequisites → FiniteUnramifiedOfResidueLifting
def ModelDataOfComparison : Prop := CurveArithmeticPrerequisites → DominatedGermExistence → MarkedValuationRefinement → SimultaneousMarkedApproximation → FiniteUnramifiedOfResidueLifting → MarkedModelUnramifiedQuotient
def NormalizedChartsOfModelData : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → NormalizedLaurentExpansion → ReductionOfParameterClosure → PoleParameterClosureProperties → MarkedModelUnramifiedQuotient → MarkedReductionOfAtlas
def LocalModelsOfIntegralCharts : Prop := CurveArithmeticPrerequisites → NormalizedLaurentExpansion → SmoothFiniteParameterClosures → PoleParameterClosureProperties → DivisorReductionOfMarkedParameter
def PoleDataOfPoleOrderFormula : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → PoleParameterOfSmoothFormDisk
def IntegralPoleDataOfCharts : Prop := CurveArithmeticPrerequisites → PoleParameterClosureProperties → PoleParameterOfSmoothFormDisk → MarkedParameterOfDivisorReduction
def RationalModelInput : Prop := CurveArithmeticPrerequisites → UnramifiedAdjoinRootIffUnitDiscr
def ReductionChain2 : Prop := CurveArithmeticPrerequisites → GenusZeroGeneratorCriterion → NormalizedLaurentExpansion → PoleParameterClosureProperties → GenusZeroParameterClosures
def GenusZeroModelOfRationalReduction : Prop := CurveArithmeticPrerequisites → GenusZeroGeneratorCriterion → UnramifiedAdjoinRootIffUnitDiscr → GenusZeroParameterClosures → GenusZeroPolynomialReductionIff
def StepBoundsOfPrerequisites : Prop := CurveArithmeticPrerequisites → StepBounds
def ResidueDegreesOfPrerequisites : Prop := CurveArithmeticPrerequisites → LocalCharacterization
def NormalizedChartAuxiliaryInput : Prop := CurveArithmeticPrerequisites → ModelFunctionFieldAndLocalRings
def NormalizedChartComparisonInput : Prop := CurveArithmeticPrerequisites → MarkedAtlasOfEtaleSubscheme
def LocalReductionInput : Prop := CurveArithmeticPrerequisites → CurveAsGluedGenericFiber
def LocalReductionCompatibility : Prop := CurveArithmeticPrerequisites → GluedChartPointCriterion
def LocalReductionAuxiliaryInput : Prop := CurveArithmeticPrerequisites → EtaleSubschemeOfChartIdeals
def ResidueComparisonOfNormalizedCharts : Prop := CurveArithmeticPrerequisites → MarkedReductionOfAtlas → LocalCharacterization → ModelFunctionFieldAndLocalRings → MarkedAtlasOfEtaleSubscheme → MarkedReductionOfGoodPair
def LocalReductionOfIntegralCharts : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → SmoothFiniteParameterClosures → PoleParameterClosureProperties → LocalCharacterization → CurveAsGluedGenericFiber → GluedChartPointCriterion →
  EtaleSubschemeOfChartIdeals → GoodPairOfMarkedReduction
def StageDataOfPoleAndResidue : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → LocalCharacterization → DivisorIdealExists
def StageComparisonOfPoleAndResidue : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → LocalCharacterization → RadicalIdealGivesDivisor
def StageRepresentativesOfResidueData : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → LocalCharacterization → PointEquivAlgHom
def StageBoundsOfGenusZeroAndResidues : Prop := CurveArithmeticPrerequisites → GenusZeroGeneratorCriterion → LocalCharacterization → DivisorIdealExists → RadicalIdealGivesDivisor → GenusZeroMonicModels
def AuxiliaryDataOfModelComparisons : Prop := CurveArithmeticPrerequisites → DivisorReductionOfMarkedParameter → MarkedParameterOfDivisorReduction → GenusZeroGeneratorCriterion → GenusZeroPolynomialReductionIff → LocalCharacterization → MarkedReductionOfGoodPair →
  GoodPairOfMarkedReduction → PairGoodReductionCriteria
def NonvanishingOfAuxiliaryData : Prop := CurveArithmeticPrerequisites → NormalizedLaurentExpansion → GoodPairOfMarkedReduction → PairGoodReductionCriteria → GoodReductionCriteria

structure MainHypotheses2 : Prop where
  inputAlpha : PoleOrderFormulaOfPrerequisites
  inputBeta : GenusZeroOfPoleOrderFormula
  inputGamma : LaurentNormalizationOfPoleOrder
  inputDelta : LocalModelInputOfPrerequisites
  inputEpsilon : AuxiliaryChartInput
  inputZeta : IntegralChartsOfPoleOrder
  inputEta : ModelConstructionInput
  inputTheta : ModelCompatibilityInput
  inputIota : ModelConstructionOfCompatibility
  inputKappa : ModelComparisonOfConstruction
  inputLambda : ModelComparisonInput
  inputMu : ModelDataOfComparison
  inputNu : NormalizedChartsOfModelData
  inputXi : LocalModelsOfIntegralCharts
  inputOmicron : PoleDataOfPoleOrderFormula
  inputPi : IntegralPoleDataOfCharts
  inputRho : RationalModelInput
  rationalModelReduction : ReductionChain2
  inputSigma : GenusZeroModelOfRationalReduction
  inputTau : StepBoundsOfPrerequisites
  inputUpsilon : ResidueDegreesOfPrerequisites
  inputPhi : NormalizedChartAuxiliaryInput
  inputChi : NormalizedChartComparisonInput
  inputPsi : LocalReductionInput
  inputOmega : LocalReductionCompatibility
  auxAlpha : LocalReductionAuxiliaryInput
  auxBeta : ResidueComparisonOfNormalizedCharts
  auxGamma : LocalReductionOfIntegralCharts
  auxDelta : StageDataOfPoleAndResidue
  auxEpsilon : StageComparisonOfPoleAndResidue
  auxZeta : StageRepresentativesOfResidueData
  auxEta : StageBoundsOfGenusZeroAndResidues
  auxTheta : AuxiliaryDataOfModelComparisons
  auxIota : NonvanishingOfAuxiliaryData

structure AuxiliaryNonvanishingResults : Prop where
  divisor_ideal_exists : DivisorIdealExists
  divisor_of_radical_ideal : RadicalIdealGivesDivisor
  values : PointEquivAlgHom
  genus_zero_monic_model : GenusZeroMonicModels
  pair_good_reduction_iff : PairGoodReductionCriteria
  curve_good_reduction_iff : GoodReductionCriteria
  mem_prime_iff_exists_local_ring : StepBounds

theorem MainHypotheses2.top (s : MainHypotheses2) (b : CurveArithmeticPrerequisites) : AuxiliaryNonvanishingResults :=
  have hInputAlpha := s.inputAlpha b
  have hInputBeta := s.inputBeta b hInputAlpha
  have hInputGamma := s.inputGamma b hInputAlpha
  have hInputDelta := s.inputDelta b
  have hInputEpsilon := s.inputEpsilon b
  have hInputZeta := s.inputZeta b hInputAlpha
  have hInputEta := s.inputEta b
  have hInputTheta := s.inputTheta b
  have hInputIota := s.inputIota b hInputEta hInputTheta
  have hInputKappa := s.inputKappa b hInputEta hInputTheta hInputIota
  have hInputLambda := s.inputLambda b
  have hInputMu := s.inputMu b hInputEta hInputIota hInputKappa hInputLambda
  have hInputNu := s.inputNu b hInputAlpha hInputGamma hInputEpsilon hInputZeta hInputMu
  have hInputXi := s.inputXi b hInputGamma hInputDelta hInputZeta
  have hInputOmicron := s.inputOmicron b hInputAlpha
  have hInputPi := s.inputPi b hInputZeta hInputOmicron
  have hInputRho := s.inputRho b
  have hRationalModelReduction := s.rationalModelReduction b hInputBeta hInputGamma hInputZeta
  have hInputSigma := s.inputSigma b hInputBeta hInputRho hRationalModelReduction
  have hInputTau := s.inputTau b
  have hInputUpsilon := s.inputUpsilon b
  have hInputPhi := s.inputPhi b
  have hInputChi := s.inputChi b
  have hInputPsi := s.inputPsi b
  have hInputOmega := s.inputOmega b
  have hAuxAlpha := s.auxAlpha b
  have hBeta13 := s.auxBeta b hInputNu hInputUpsilon hInputPhi hInputChi
  have hGamma11 := s.auxGamma b hInputAlpha hInputDelta hInputZeta hInputUpsilon hInputPsi hInputOmega hAuxAlpha
  have hDelta18 := s.auxDelta b hInputAlpha hInputUpsilon
  have hEpsilon := s.auxEpsilon b hInputAlpha hInputUpsilon
  have values' := s.auxZeta b hInputAlpha hInputUpsilon
  have hEta12 := s.auxEta b hInputBeta hInputUpsilon hDelta18 hEpsilon
  have hThetaAux19 := s.auxTheta b hInputXi hInputPi hInputBeta hInputSigma hInputUpsilon hBeta13
    hGamma11
  have hIota5 := s.auxIota b hInputGamma hGamma11 hThetaAux19
  ⟨hDelta18, hEpsilon, values', hEta12, hThetaAux19, hIota5, hInputTau⟩

end ArithmeticCore.SmoothCurveData
