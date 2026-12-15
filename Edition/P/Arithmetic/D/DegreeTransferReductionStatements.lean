/- Reading edition
Defines the implications needed to derive individual degree transfer laws and quantitative
grading and Witt mass estimates from the underlying hypotheses.
-/

import P.Arithmetic.D.DegreeTransferAndWittRepresentationLaws
import P.Arithmetic.I.IntegerCoordinateApproximationLaws
import P.Arithmetic.L.LimitEstimatesAndPrimeSystemRequirements

namespace ArithmeticCore.E.DegreeCompatible

def GeodesicGradingReduction : Prop := wittCoordinateLaws → limitEstimateLaws → GradedFamilyOfGeodesicProfile
def GradedTransvectionReduction : Prop := wittCoordinateLaws → limitEstimateLaws → GradedFamilyTransvection
def GradedMatrixTransferReduction : Prop := wittCoordinateLaws → limitEstimateLaws → GradedFamilyMatrixTransfer
def HeightTransferReduction : Prop := wittCoordinateLaws → limitEstimateLaws → HeightTransfer2
def CombinationBoundsReduction : Prop := wittCoordinateLaws → limitEstimateLaws → PrimePowerCombinationBounds
def CombinationGramIdentitiesReduction : Prop := wittCoordinateLaws → limitEstimateLaws → CombinationGramIdentities
def GramDistanceBlockBoundReduction : Prop := wittCoordinateLaws → limitEstimateLaws → GramDistanceBlockBound
def CombinationActionReduction : Prop := wittCoordinateLaws → limitEstimateLaws → CombinationActionLaws
def SingleWeightTransferReduction : Prop := wittCoordinateLaws → limitEstimateLaws → PrimePowerCombinationBounds →
    CombinationActionLaws → RenamingCombinationConsequences
def LogWeightedPrimeTransferReduction : Prop := wittCoordinateLaws → limitEstimateLaws → HeightTransfer2 →
    PrimePowerCombinationBounds → CombinationActionLaws → RenamingCombinationConsequences → LogWeightedPrimeTransfer
def ApproximationMonoReduction : Prop := wittCoordinateLaws → limitEstimateLaws → ApproximationMono
def ApproximationCenteringReduction : Prop := wittCoordinateLaws → limitEstimateLaws → ApproximationCentering
def UniformRenamingApproxReduction : Prop := wittCoordinateLaws → limitEstimateLaws → UniformRenamingApproximation
def ActionTransferReduction : Prop := wittCoordinateLaws → limitEstimateLaws → UniformRenamingApproximation → ActionTransfer
def AdaptedApproximationReduction : Prop := wittCoordinateLaws → limitEstimateLaws → ApproximationAdaptedTransfer
def ApproximationChangeTargetReduction : Prop := wittCoordinateLaws → limitEstimateLaws → ApproximationChangeTarget
def ApproximationChangeFamilyReduction : Prop := wittCoordinateLaws → limitEstimateLaws → ApproximationChangeFamily
def CoordinateTransferReduction : Prop := wittCoordinateLaws → limitEstimateLaws → CoordinateTransferPrecondition
def PairedHeightTransferReduction : Prop := wittCoordinateLaws → limitEstimateLaws → HeightTransfer2 → PairedHeightTransfer
def ApproxDistanceWitnessReduction : Prop := wittCoordinateLaws → limitEstimateLaws → HeightTransfer2 → ApproximationDistanceWitness
def WittCenteringReduction : Prop := wittCoordinateLaws → limitEstimateLaws → ApproximationCentering → WittRepresentationCentering
def WittZeroExtensionReduction : Prop := wittCoordinateLaws → limitEstimateLaws → WittRepresentationZeroExtension
def WittTransvectionReduction : Prop := wittCoordinateLaws → limitEstimateLaws → WittRepresentationTransvection
def WittDiagonalScalingReduction : Prop := wittCoordinateLaws → limitEstimateLaws → WittRepresentationDiagonalScaling
def WittAdditionReduction : Prop := wittCoordinateLaws → limitEstimateLaws → PairedHeightTransfer → WittRepresentationAddition
def WittSmulReduction : Prop := wittCoordinateLaws → limitEstimateLaws → WittRepresentationSmul
def WittDistanceAndGramReduction : Prop := wittCoordinateLaws → limitEstimateLaws → HeightTransfer2 →
    CombinationGramIdentities → ApproximationDistanceWitness → WittDistanceAndGramBounds
def WittNormAndMomentReduction : Prop := wittCoordinateLaws → limitEstimateLaws → CombinationGramIdentities → WittNormAndFirstMomentBounds
def WittAlternateCombinationReduction : Prop := wittCoordinateLaws → limitEstimateLaws → WittAlternateCombinationApprox
def FunctionTransferReduction : Prop := wittCoordinateLaws → limitEstimateLaws → FunctionTransfer
def CenteredGramEstimateReduction : Prop := wittCoordinateLaws → limitEstimateLaws → WittDistanceAndGramBounds →
    WittNormAndFirstMomentBounds → JointEstimateCombination
def DegreeRenamingReduction : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeRenamingInvariance
def DegreeNatScalingReduction : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeNatScalingBound
def GeodesicGradingEstimateReduction : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws → GeodesicGradingEstimate
def WittMassEstimateReduction : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws → WittMassEstimate

end ArithmeticCore.E.DegreeCompatible
