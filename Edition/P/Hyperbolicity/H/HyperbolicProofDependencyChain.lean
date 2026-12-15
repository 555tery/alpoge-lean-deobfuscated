/- Reading edition
Defines the extension, pointwise and terminal implications, packages their hypotheses and
proofs, and combines them to derive both final conclusions.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.L.LogPluriformsAndArithmeticFiniteness

namespace ArithmeticCore.Hyperbolic2.Log2

def RightExtensionInput : Prop := CommonDegreeIdealGenerators → ModelChartCoverRefinement

def ExtensionCompanionStep : Prop := SchemeGeometryWitnessExistence → ExistsRegularLift → ModelSchemeExistence → ModelChartCoverRefinement → ExistsModelForHomogeneousFamily

def RightPointwiseCondition : Prop := ConeGeometry3 → ConeOfSmoothModel → CommonTwistedChartGenerators → EventualHomogeneousSpanExpansion → PairExistenceFromMonomialModel

def PointwiseCompanionStep : Prop := ExistsDominatingTranscendenceBasisRatios → DominatingMinorsAndLogPluriforms

def TerminalInput : Prop := GramExistenceAndDeterminantChange → ConeGeometry3 → RootMonodromy → ExistsPeriodRepresentationWithDenominator → BranchDerivativeCompatibility →
    EvaluationBoundOfDomination → PeriodFrameAvoidingZeroLocus

def LeftTerminalInput : Prop := EvaluationBoundOfDomination → LowerLengthBoundOfPolynomialGrowth → GenericLowerLengthBoundOfSection

def TowerHeightBound : Prop := DominationOfLinearCombinationBound → QuantitativeMatrixDescent

def TerminalCompanion : Prop := SectionExistenceAndDimensionBound → independentPolynomialFamily → PeriodWeightExistence → PeriodFrameAvoidingZeroLocus →
    GenericLowerLengthBoundOfSection → QuantitativeMatrixDescent → SectionExistenceFromTangentBounds

def LeftConclusionStep : Prop := LocalBoundOfConstantEntireCurves → ExistsModelForHomogeneousFamily → PairExistenceFromMonomialModel → DominatingMinorsAndLogPluriforms → SectionExistenceFromTangentBounds →
    ValuativeFormsOfChainSeparation

def RightConclusionStep : Prop := importedLangVojtaGenerated → InfiniteProjectiveSubsetExtraction → ValuativeFormsOfChainSeparation → IntegralPointFiniteness

structure Inputs : Prop where
  gramExistence : GramExistenceAndDeterminantChange
  idempotenceInput : ConeGeometry3
  base20 : leviFormCalculus
  secondaryInput : diskGreenFormulas
  companionInput2 : DiscBezoutIdentity
  idempotent : DiscIdempotentTrivialization
  pointwiseInput : holomorphicMeanValueAndMontel
  independent_condition2 : DiscEnergyMeanValueBound
  additional_condition : PositiveMatrixSpectralFactorization
  initial_base_condition : LogHermitianFormLeviLowerBound
  secondaryCondition : GaussianWitnessBoundaryNormalization
  separate_condition : RescaledEnergyVariationBound
  joint_initial_condition : EnergyVariationCorrection
  idempotence_consequence : RescaledDiscFrameExistence
  initial_idempotence_condition : SmallTransversePerturbation
  extend : TensorValuationExtension
  exists_local_sheets_of_covering : RootMonodromy
  pointwiseCompanion : CommonDegreeIdealGenerators
  resolution : SchemeGeometryWitnessExistence
  principal : ExistsRegularLift
  extensionCompanion : ModelSchemeExistence
  left_extension_condition : ConeOfSmoothModel
  noetherNormalization : ExistsDominatingTranscendenceBasisRatios
  slopeOneCover : ExistsPeriodRepresentationWithDenominator
  right_terminal_condition : BranchDerivativeCompatibility
  common_pointwise_consequence : EvaluationBoundOfDomination
  penultimate_consequence : DominationOfLinearCombinationBound
  terminal_consequence : SectionExistenceAndDimensionBound
  pointwise_conclusion : independentPolynomialFamily
  generatedLangVojtaFinitenessProof : importedLangVojtaGenerated
  component : InfiniteProjectiveSubsetExtraction

structure AuxiliaryParameterEstimates : Prop where
  initialIdempotence : FrameExistenceStep
  idempotenceCondition : MetricMatrixExistsOfBaseAndIdempotence
  weightNormalization : FormInputOfBaseAndIdempotence2
  initialBase : ConsequenceOfInitialAndForms
  idempotentStep : DiscValueFrameStep
  disc_limit_locus : LimitClosureStep
  pointwiseIndependent : SmallPenaltyMaximizerExistenceStep
  regular : RegularOfInitialAndIndependent
  rescale : HeightEstimates3
  certificate2 : CertificateOfIdempotenceAndForms
  baseFlowInput : CorrectionBoundStep
  flow : PolynomialFlowStep
  families : ConeChartConsequencesStep
  secondaryStep : WeightedDiscVariationBoundStep
  baseSecondaryStep : NearMaximizerWeightLowerBoundStep
  discriminantBound4 : PotentialLowerBoundOfRegular
  leftBaseStep : AdmissibleWeightStabilityStep
  leftIdempotenceStep : ConsequenceOfInitialIdempotenceAndForms
  leftCompanionStep : BoundOfBaseIdempotenceAndForms
  leftExtensionStep : ConsequenceOfTensorExtensionAndBound
  gramCondition : ConsequenceOfInitialAndIdempotence
  secondaryConsequence2 : PolynomialGrowthLowerLengthStep
  twoCoordinateStep : ConclusionOfPointwiseAndPotentialBounds
  monomialInput : RightExtensionInput
  smoothModelMonomial : ExtensionCompanionStep
  linearEvalInput : CommonTwistedChartGenerators
  homogeneousRepresentation : EventualHomogeneousSpanExpansion
  linearEvalModelComparison : RightPointwiseCondition
  logGeneralTypeWitness : PointwiseCompanionStep
  leftTerminalStep : TerminalInput
  pointwiseConsequence : LeftTerminalInput
  sectionFamily_exists : TowerHeightBound
  ratio_infimum : TerminalCompanion
  left_conclusion : LeftConclusionStep
  right_conclusion : RightConclusionStep

theorem conclusions_of_inputs_and_proofs (i : Inputs) (s : AuxiliaryParameterEstimates) : ValuativeFormsOfChainSeparation ∧ IntegralPointFiniteness := by
  have initialIdempotence : PairFrameProperties := s.initialIdempotence i.gramExistence i.idempotenceInput
  have idempotenceCondition : MetricMatrixExists := s.idempotenceCondition i.base20 i.gramExistence i.idempotenceInput initialIdempotence
  have weightNormalization : FormRepresentationInput := s.weightNormalization i.base20 i.secondaryInput i.gramExistence i.idempotenceInput
  have initialBase : DiscRescalingEstimates := s.initialBase i.gramExistence weightNormalization
  have idempotentStep : UniformRescaledDiskFrames := s.idempotentStep i.companionInput2 i.idempotent
  have disc_limit_locus : RegularDiskLimitClosure := s.disc_limit_locus i.idempotenceInput initialIdempotence
  have pointwiseIndependent : SmallPenaltyMaximizerExistence := s.pointwiseIndependent i.pointwiseInput i.gramExistence i.idempotenceInput i.independent_condition2 initialIdempotence
    weightNormalization initialBase idempotentStep disc_limit_locus
  have regular : Regular2 := s.regular i.gramExistence i.independent_condition2 initialBase
  have rescale : HeightEstimates3 := s.rescale
  have certificate2 : Certificate := s.certificate2 i.gramExistence i.idempotenceInput initialIdempotence weightNormalization
  have baseFlowInput : AdmissibleWeightDiskFrameBounds := s.baseFlowInput i.base20 i.secondaryInput i.gramExistence i.idempotenceInput i.additional_condition i.initial_base_condition
    initialIdempotence weightNormalization certificate2
  have flow : UniformAnalyticFieldDeformation := s.flow i.idempotenceInput
  have families : Consequences2 := s.families flow
  have secondaryStep : WeightedDiscVariationBound := s.secondaryStep i.secondaryInput i.gramExistence i.idempotenceInput
    weightNormalization
  have baseSecondaryStep : NearMaximizerWeightLowerBound := s.baseSecondaryStep i.base20 i.secondaryInput i.gramExistence i.idempotenceInput
    i.secondaryCondition i.separate_condition i.joint_initial_condition initialIdempotence weightNormalization rescale baseFlowInput families secondaryStep
  have discriminantBound4 : AdmissiblePotentialLowerBound := s.discriminantBound4 i.gramExistence i.idempotence_consequence initialBase idempotentStep pointwiseIndependent regular
    baseSecondaryStep
  have leftBaseStep : AdmissibleWeightStability := s.leftBaseStep i.gramExistence i.idempotenceInput initialIdempotence weightNormalization
  have leftIdempotenceStep : AdmissibleWeightMinorant := s.leftIdempotenceStep i.base20 i.gramExistence i.idempotenceInput i.initial_idempotence_condition weightNormalization leftBaseStep
  have leftCompanionStep : StrictMinorantOfLocalApproximation := s.leftCompanionStep i.base20 i.gramExistence i.idempotenceInput weightNormalization leftBaseStep leftIdempotenceStep
  have leftExtensionStep : ChartEnvelopeViscosityCondition := s.leftExtensionStep i.base20 i.gramExistence i.idempotenceInput i.extend weightNormalization
    leftBaseStep leftCompanionStep
  have gramCondition : LocalBoundOfConstantEntireCurves := s.gramCondition i.gramExistence i.idempotenceInput
  have secondaryConsequence2 : LowerLengthBoundOfPolynomialGrowth := s.secondaryConsequence2 i.base20 i.secondaryInput i.gramExistence initialIdempotence
  have twoCoordinateStep : PeriodWeightExistence := s.twoCoordinateStep i.pointwiseInput i.gramExistence i.exists_local_sheets_of_covering initialIdempotence
    idempotenceCondition leftBaseStep discriminantBound4 leftExtensionStep
  have monomialInput : ModelChartCoverRefinement := s.monomialInput i.pointwiseCompanion
  have smoothModelMonomial : ExistsModelForHomogeneousFamily := s.smoothModelMonomial i.resolution i.principal i.extensionCompanion monomialInput
  have linearEvalInput : CommonTwistedChartGenerators := s.linearEvalInput
  have homogeneousRepresentation : EventualHomogeneousSpanExpansion := s.homogeneousRepresentation
  have linearEvalModelComparison : PairExistenceFromMonomialModel := s.linearEvalModelComparison i.idempotenceInput i.left_extension_condition linearEvalInput homogeneousRepresentation
  have logGeneralTypeWitness : DominatingMinorsAndLogPluriforms := s.logGeneralTypeWitness i.noetherNormalization
  have leftTerminalStep : PeriodFrameAvoidingZeroLocus := s.leftTerminalStep i.gramExistence i.idempotenceInput i.exists_local_sheets_of_covering i.slopeOneCover
    i.right_terminal_condition i.common_pointwise_consequence
  have pointwiseConsequence : GenericLowerLengthBoundOfSection := s.pointwiseConsequence i.common_pointwise_consequence secondaryConsequence2
  have sectionFamily_exists : QuantitativeMatrixDescent := s.sectionFamily_exists i.penultimate_consequence
  have ratio_infimum : SectionExistenceFromTangentBounds := s.ratio_infimum i.terminal_consequence i.pointwise_conclusion twoCoordinateStep
    leftTerminalStep pointwiseConsequence sectionFamily_exists
  have left_conclusion : ValuativeFormsOfChainSeparation := s.left_conclusion gramCondition smoothModelMonomial linearEvalModelComparison logGeneralTypeWitness
    ratio_infimum
  have right_conclusion : IntegralPointFiniteness := s.right_conclusion i.generatedLangVojtaFinitenessProof i.component left_conclusion
  exact ⟨left_conclusion, right_conclusion⟩

end ArithmeticCore.Hyperbolic2.Log2
