/- Reading edition
Defines implications specifying which background laws and intermediate fiber estimates
suffice for each construction, comparison and final Witt representation bound.
-/

import P.Arithmetic.T.TransvectionFiberBoundStatements
import P.Arithmetic.D.DegreeTransferReductionStatements

namespace ArithmeticCore.E.WindowWeightTheory
open ArithmeticCore.E.DegreeCompatible

def DatumOfVariationFromLaws : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws → DatumOfTotalVariationBounds
def TransvectionVariationFromLaws : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws → TransvectionTotalVariationBound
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
def TransferOfFullFiberLaws : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws →
    FullTransvectionFiberLaws → TransvectionWittRepresentationBound
def TransferOfCoreFiberLaws : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws →
    CoreTransvectionFiberLaws → TransvectionWittRepresentationBound

end ArithmeticCore.E.WindowWeightTheory
