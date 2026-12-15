/- Reading edition
Defines implications connecting coordinate, limit, and degree transfer laws to
interpolation estimates, three-term comparison, and the final Witt representation bound
for transvections.
-/

import P.Arithmetic.W.WindowWeightComparisonEstimates
import P.Arithmetic.D.DegreeTransferReductionStatementsPart2

namespace ArithmeticCore.E.WindowWeightTheory
open ArithmeticCore.E.DegreeCompatible

def GeodesicDatumFromLaws : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws → DatumOfGeodesicProfile
def FiberAdaptednessFromLaws : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws → AdaptedOfWithinBounds
def InterlacingMassBoundsFromLaws : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws → InterlacingMassDifferenceBounds
def FiberBoundsOfAdaptedness : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws → AdaptedOfWithinBounds → LeftEstimate
def NormInvarianceOfAdaptedness : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws →
    AdaptedOfWithinBounds → CenteredFiberNormInvariant
def LocalDistanceOfFiberBoundsAndNorm : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws →
    AdaptedOfWithinBounds → LeftEstimate → CenteredFiberNormInvariant → FiltrationInterpolation
def CoordinateCombinationFromLaws : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws →
    PrimePowerCombinationApproximation
def ReductionEstimateOfFiberBounds : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws →
    AdaptedOfWithinBounds → LeftEstimate → DegreeEstimate
def FiberComparisonOfIntermediateBounds : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws →
    AdaptedOfWithinBounds → LeftEstimate → CenteredFiberNormInvariant → InterlacingMassDifferenceBounds →
    PrimePowerCombinationApproximation → DegreeEstimate → ThreeTermComparison
def TransferOfCoreFiberLaws : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws →
    CoreTransvectionFiberLaws → TransvectionWittRepresentationBound

end ArithmeticCore.E.WindowWeightTheory
