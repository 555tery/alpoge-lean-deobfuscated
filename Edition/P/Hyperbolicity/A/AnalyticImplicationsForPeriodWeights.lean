/- Reading edition
Defines the implications connecting Levi form estimates, weighted approximation, disc
rescaling, admissible weights, and viscosity conditions to period weight existence.
-/

import P.Hyperbolicity.A.AdmissibleWeightsAndPeriodFrames

namespace ArithmeticCore.Hyperbolic2

def BaseToBaseConsequence : Prop := leviFormCalculus → viscosityPshEquivalence

def BaseConsequenceToRegularization : Prop := viscosityPshEquivalence → mollifierRegularizesPsh

def MollifiedLowerBoundStep : Prop := leviFormCalculus → viscosityMeanValueInequality → mollifierPreservesMongeAmpere

def LeviFormBoundsStep : Prop := leviFormCalculus → mongeAmpereLeviBounds

def LeftBaseConditionStep : Prop := leviFormCalculus → diskGreenFormulas → mollifierRegularizesPsh → ConvexityEstimate

def RightBaseConditionStep : Prop := leviFormCalculus → diskGreenFormulas → mollifierRegularizesPsh → negativePshMassBound

def BaseWithAuxiliaryInputStep : Prop := leviFormCalculus → hormanderBasicEstimate → weakHormanderBasicEstimate

def PointwiseInputConsequenceStep : Prop := holomorphicMeanValueAndMontel → mollifierRegularizesPsh → weylLemmaDbar

def CombinedAuxiliaryConditionStep : Prop := leviFormCalculus → weakHormanderBasicEstimate → weylLemmaDbar → hormanderTwistedL2Estimate

def AuxiliaryConsequenceStep : Prop := leviFormCalculus → hormanderTwistedL2Estimate → hormanderEstimateOnCompact

def WeightedHolomorphicApproximationStep2 : Prop := leviFormCalculus → holomorphicMeanValueAndMontel → mollifierRegularizesPsh → hormanderEstimateOnCompact → hormanderEstimateWithPshWeight

def PairedInputConditionStep : Prop := leviFormCalculus → diskGreenFormulas → holomorphicQuadraticApproximation

def InitialConditionOfBase : Prop := leviFormCalculus → GramExistenceAndDeterminantChange

def CombinedIntermediateConditionStep : Prop := leviFormCalculus → holomorphicMeanValueAndMontel → viscosityPshEquivalence → GramExistenceAndDeterminantChange → hormanderEstimateWithPshWeight → holomorphicQuadraticApproximation → peakSectionExistence

def JointBaseConsequenceStep : Prop := leviFormCalculus → holomorphicMeanValueAndMontel → viscosityPshEquivalence → mollifierRegularizesPsh → mollifierPreservesMongeAmpere → mongeAmpereLeviBounds →
    ConvexityEstimate → negativePshMassBound → peakSectionExistence → disjointBallPackingDensity → concentratedSectionsFromMongeAmpere

def BaseComparisonStep : Prop := leviFormCalculus → HolomorphicRootNeighborhood

def IntermediateComparisonStep : Prop := leviFormCalculus → holomorphicMeanValueAndMontel → viscosityPshEquivalence → hormanderEstimateWithPshWeight → RootMonodromy → HolomorphicRootNeighborhood →
    weightedHolomorphicApproximation

def PairedPointwiseConditionStep : Prop := holomorphicMeanValueAndMontel → RootMonodromy → polynomialGrowthRepresentation

def JointComparisonStep : Prop := mongeAmpereLeviBounds → concentratedSectionsFromMongeAmpere → concentratedSectionsSmoothTwist → RootMonodromy → weightedHolomorphicApproximation → independentHolomorphicFamily

def PointwiseEstimateStep2 : Prop := holomorphicMeanValueAndMontel → RootMonodromy → LowerDegreeGradientBound

def PointwiseConclusionStep : Prop := independentHolomorphicFamily → LowerDegreeGradientBound → polynomialGrowthRepresentation → independentPolynomialFamily

def MetricMatrixExistsOfBaseAndIdempotence : Prop := leviFormCalculus → GramExistenceAndDeterminantChange → ConeGeometry3 → MetricMatrixExists

def FormInputOfBaseAndIdempotence : Prop := leviFormCalculus → diskGreenFormulas → GramExistenceAndDeterminantChange → ConeGeometry3 → FormRepresentationInput

def DiscRescalingEstimatesStep : Prop := GramExistenceAndDeterminantChange → FormRepresentationInput → DiscRescalingEstimates

def DiscFrameExistenceStep : Prop := ConeGeometry3 → DiscBezoutIdentity → DiscIdempotentTrivialization → RescaledDiscFrameExistence

def SmallPenaltyMaximizerExistenceStep : Prop := holomorphicMeanValueAndMontel → GramExistenceAndDeterminantChange → ConeGeometry3 → FormRepresentationInput → DiscEnergyMeanValueBound → DiscRescalingEstimates → RescaledDiscFrameExistence
    → SmallPenaltyMaximizerExistence

def DiscRegularityStep : Prop := GramExistenceAndDeterminantChange → DiscEnergyMeanValueBound → DiscRescalingEstimates → Regular2

def NormalizedLift : Prop := diskGreenFormulas → ConeGeometry3 → AnalyticCircleDecomposition → GaussianWitnessBoundaryNormalization

def AdmissibleWeightStabilityStep : Prop := GramExistenceAndDeterminantChange → ConeGeometry3 → FormRepresentationInput → AdmissibleWeightStability

def CertificateOfIdempotenceAndForms : Prop := GramExistenceAndDeterminantChange → ConeGeometry3 → FormRepresentationInput → Certificate

def LogQuadraticLeviLowerBoundStep : Prop := leviFormCalculus → GramExistenceAndDeterminantChange → LogHermitianFormLeviLowerBound

def NormalizedDiscFrameEstimatesStep : Prop := leviFormCalculus → diskGreenFormulas → GramExistenceAndDeterminantChange → ConeGeometry3 → FormRepresentationInput → PositiveMatrixSpectralFactorization → Certificate → LogHermitianFormLeviLowerBound
    → NormalizedDiscFrameEstimates

def UniformConeChartStep : Prop := ConeGeometry3 → AdmissibleCondition2

def ConeChartConsequencesStep : Prop := ConeGeometry3 → AdmissibleCondition2 → Consequences2

def WeightedDiscVariationBoundStep : Prop := diskGreenFormulas → GramExistenceAndDeterminantChange → ConeGeometry3 → FormRepresentationInput → AdmissibleCondition2 → WeightedDiscVariationBound

def JointInitialConditionStep : Prop := leviFormCalculus → diskGreenFormulas → GramExistenceAndDeterminantChange → AnalyticCircleDecomposition → EnergyVariationCorrection

def NearMaximizerWeightLowerBoundStep : Prop := leviFormCalculus → diskGreenFormulas → GramExistenceAndDeterminantChange → ConeGeometry3 → FormRepresentationInput → GaussianWitnessBoundaryNormalization → NormalizedDiscFrameEstimates →
    Consequences2 → WeightedDiscVariationBound → RescaledEnergyVariationBound → EnergyVariationCorrection → NearMaximizerWeightLowerBound

def DiscRestrictionHeightBoundStep : Prop := GramExistenceAndDeterminantChange → DiscRescalingEstimates → RescaledDiscFrameExistence → SmallPenaltyMaximizerExistence → Regular2 → NearMaximizerWeightLowerBound → AdmissiblePotentialLowerBound

def InitialIdempotenceConditionStep : Prop := leviFormCalculus → GramExistenceAndDeterminantChange → ConeGeometry3 → SmallTransversePerturbation

def AdmissibleWeightMinorantStep : Prop := leviFormCalculus → GramExistenceAndDeterminantChange → ConeGeometry3 → FormRepresentationInput → AdmissibleWeightStability → SmallTransversePerturbation → AdmissibleWeightMinorant

def StrictLocalMinorantStep : Prop := leviFormCalculus → GramExistenceAndDeterminantChange → ConeGeometry3 → FormRepresentationInput → AdmissibleWeightStability → AdmissibleWeightMinorant → StrictMinorantOfLocalApproximation

def ChartEnvelopeViscosityStep : Prop := leviFormCalculus → GramExistenceAndDeterminantChange → ConeGeometry3 → FormRepresentationInput → AdmissibleWeightStability → StrictMinorantOfLocalApproximation → TensorValuationExtension →
    ChartEnvelopeViscosityCondition

def BrodyStep : Prop := leviFormCalculus → holomorphicMeanValueAndMontel → GramExistenceAndDeterminantChange → AnalyticCircleDecomposition → Brody2

def LocalBoundOfConstantEntireCurvesStep : Prop := GramExistenceAndDeterminantChange → Brody2 → LocalBoundOfConstantEntireCurves

def PolynomialGrowthLowerLengthStep : Prop := leviFormCalculus → diskGreenFormulas → GramExistenceAndDeterminantChange → ConeGeometry3 → LowerLengthBoundOfPolynomialGrowth

def PeriodWeightExistenceStep : Prop := holomorphicMeanValueAndMontel → GramExistenceAndDeterminantChange → RootMonodromy → MetricMatrixExists → AdmissibleWeightStability → AdmissiblePotentialLowerBound →
    ChartEnvelopeViscosityCondition → PeriodWeightExistence

end ArithmeticCore.Hyperbolic2
