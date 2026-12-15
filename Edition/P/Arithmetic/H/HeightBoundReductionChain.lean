/- Reading edition
Packages the implications from logarithmic differential descent through local frames and
height estimates to projective height bounds, non-density and the number field density
obstruction.
-/

import P.Arithmetic.W.WeightedDifferentialsAndHeightStatements

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

def AlgebraicLogDifferentialSpanReduction : Prop := DecompositionFixedLogDescent → InvariantValuationLogDescent → AlgebraicLogDifferentialMemSpan

def AugmentedLogDescentStep : Prop := AlgebraicLogDifferentialMemSpan → AlgebraicLogPairMemSpan

def LogPairRetractionOfAlgebraicAndStep : Prop := AlgebraicLogPairMemSpan → SimpleTranscendentalRetraction → ExistsLogPairRetraction

def MaximalLogJacobianOfRetraction : Prop := ExistsLogPairRetraction → ExistsMaximalLogJacobian

def PairDescentOfMaximalLogJacobian : Prop := ExistsMaximalLogJacobian → WedgeIndependenceAndEvaluation → ExistsExplicitPairDescent

def LocalJacobianIntegralityStep : Prop := ExistsMaximalLogJacobian → WedgeIndependenceAndEvaluation → LocalLogJacobianIntegrality

def FiniteFrameComparisonStep : Prop := ValuationCoverCompactness → SpecializationValuationLift → ValuativeSpecializationBound → LocalLogJacobianIntegrality → FiniteFrameHeightComparison

def SpecializedHeightBoundStep : Prop := Frames2 → ExistsExplicitPairDescent → FiniteFrameHeightComparison → SpecializedCoefficientHeightBound

def ProjectiveHeightTransferStep : Prop := SpecializedCoefficientHeightBound → ModelPointSpecializationLift → ProjectiveHeightBound

def HeightToNonDensityStep : Prop := ProjectiveHeightBound → ExceptionalPlaceNonDensity

def NonDensityToObstructionStep : Prop := ExceptionalPlaceNonDensity → NumberFieldDensityObstruction

structure AuxiliaryParameterEstimates : Prop where
  initialData2 : DecompositionFixedLogDescent
  auxiliaryData : InvariantValuationLogDescent
  uniformizer_step : AlgebraicLogDifferentialSpanReduction
  reductionData3 : AugmentedLogDescentStep
  retractionData : SimpleTranscendentalRetraction
  retraction : LogPairRetractionOfAlgebraicAndStep
  localFrame : MaximalLogJacobianOfRetraction
  evaluation : WedgeIndependenceAndEvaluation
  compactness : ValuationCoverCompactness
  localData3 : SpecializationValuationLift
  evaluationData : ValuativeSpecializationBound
  exists_cleared_representation : PairDescentOfMaximalLogJacobian
  localEvaluation2 : LocalJacobianIntegralityStep
  compactEstimate : FiniteFrameComparisonStep
  frameEstimate : SpecializedHeightBoundStep
  comparisonData3 : ModelPointSpecializationLift
  projective_height_bound : ProjectiveHeightTransferStep
  exceptional_place_non_density : HeightToNonDensityStep
  number_field_density_obstruction : NonDensityToObstructionStep

theorem conclusions_of_inputs_and_proofs (s : AuxiliaryParameterEstimates) (frames : Frames2) : ProjectiveHeightBound ∧ ExceptionalPlaceNonDensity ∧ NumberFieldDensityObstruction := by
  have initialData2 : DecompositionFixedLogDescent := s.initialData2
  have auxiliaryData : InvariantValuationLogDescent := s.auxiliaryData
  have uniformizer_step : AlgebraicLogDifferentialMemSpan := s.uniformizer_step initialData2 auxiliaryData
  have reductionData3 : AlgebraicLogPairMemSpan := s.reductionData3 uniformizer_step
  have retractionData : SimpleTranscendentalRetraction := s.retractionData
  have retraction : ExistsLogPairRetraction := s.retraction reductionData3 retractionData
  have localFrame : ExistsMaximalLogJacobian := s.localFrame retraction
  have evaluation : WedgeIndependenceAndEvaluation := s.evaluation
  have compactness : ValuationCoverCompactness := s.compactness
  have localData3 : SpecializationValuationLift := s.localData3
  have evaluationData : ValuativeSpecializationBound := s.evaluationData
  have exists_cleared_representation : ExistsExplicitPairDescent := s.exists_cleared_representation localFrame evaluation
  have localEvaluation2 : LocalLogJacobianIntegrality := s.localEvaluation2 localFrame evaluation
  have compactEstimate : FiniteFrameHeightComparison := s.compactEstimate compactness localData3 evaluationData localEvaluation2
  have frameEstimate : SpecializedCoefficientHeightBound := s.frameEstimate frames exists_cleared_representation compactEstimate
  have comparisonData3 : ModelPointSpecializationLift := s.comparisonData3
  have projective_height_bound : ProjectiveHeightBound := s.projective_height_bound frameEstimate comparisonData3
  have exceptional_place_non_density : ExceptionalPlaceNonDensity := s.exceptional_place_non_density projective_height_bound
  have number_field_density_obstruction : NumberFieldDensityObstruction := s.number_field_density_obstruction exceptional_place_non_density
  exact ⟨projective_height_bound, exceptional_place_non_density, number_field_density_obstruction⟩

end ArithmeticCore.ImportedLogarithmicSpecialAck
