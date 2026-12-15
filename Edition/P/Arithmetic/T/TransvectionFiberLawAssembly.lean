/- Reading edition
Combines individual construction and comparison results into full and reduced collections
of fiber laws, then derives the transfer statement from either collection.
-/

import P.Arithmetic.T.TransvectionFiberLawDependencies

namespace ArithmeticCore.E.WindowWeightTheory
open ArithmeticCore.E.DegreeCompatible

theorem assemble_full_transvection_fiber_laws (hV : wittCoordinateLaws) (hW : limitEstimateLaws) (hR : DegreeTransferLaws)
    (initial_of_hypotheses : DatumOfVariationFromLaws)
    (secondary_of_hypotheses : TransvectionVariationFromLaws)
    (hGeodesicDatum : GeodesicDatumFromLaws)
    (hFiberAdaptedness : FiberAdaptednessFromLaws)
    (hInterlacingLaws : InterlacingMassBoundsFromLaws)
    (hFiberBounds : FiberBoundsOfAdaptedness)
    (hNormInvariance : NormInvarianceOfAdaptedness)
    (hLocalDist : LocalDistanceOfFiberBoundsAndNorm)
    (hCoordCombination : CoordinateCombinationFromLaws)
    (hReductionEstimate2 : ReductionEstimateOfFiberBounds)
    (hFiberComparison : FiberComparisonOfIntermediateBounds) :
    FullTransvectionFiberLaws := by
  have hInitial12 : DatumOfTotalVariationBounds := initial_of_hypotheses hV hW hR
  have hSecondary2 : TransvectionTotalVariationBound := secondary_of_hypotheses hV hW hR
  have hDatum2 : DatumOfGeodesicProfile := hGeodesicDatum hV hW hR
  have hAdapted15 : AdaptedOfWithinBounds := hFiberAdaptedness hV hW hR
  have hInterlacing2 : InterlacingMassDifferenceBounds := hInterlacingLaws hV hW hR
  have hLeftEstimate4 : LeftEstimate := hFiberBounds hV hW hR hAdapted15
  have hCenteredNorm : CenteredFiberNormInvariant := hNormInvariance hV hW hR hAdapted15
  have hInterpolation : FiltrationInterpolation := hLocalDist hV hW hR hAdapted15 hLeftEstimate4 hCenteredNorm
  have hCurveHeight2 : PrimePowerCombinationApproximation := hCoordCombination hV hW hR
  have hDegreeEstimate5 : DegreeEstimate := hReductionEstimate2 hV hW hR hAdapted15 hLeftEstimate4
  have hCombinedResult : ThreeTermComparison := hFiberComparison hV hW hR hAdapted15 hLeftEstimate4 hCenteredNorm hInterlacing2 hCurveHeight2 hDegreeEstimate5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem transfer_of_full_transvection_laws (hV : wittCoordinateLaws) (hW : limitEstimateLaws) (hR : DegreeTransferLaws) (hF : FullTransvectionFiberLaws) (hTransfer46 : TransferOfFullFiberLaws) : TransvectionTransferStatement :=
  hTransfer46 hV hW hR hF

theorem window_estimates_of_implications (hV : wittCoordinateLaws) (hW : limitEstimateLaws) (hR : DegreeTransferLaws)
    (hGeodesicDatum : GeodesicDatumFromLaws)
    (hFiberAdaptedness : FiberAdaptednessFromLaws)
    (hInterlacingLaws : InterlacingMassBoundsFromLaws)
    (hFiberBounds : FiberBoundsOfAdaptedness)
    (hNormInvariance : NormInvarianceOfAdaptedness)
    (hLocalDist : LocalDistanceOfFiberBoundsAndNorm)
    (hCoordCombination : CoordinateCombinationFromLaws)
    (hReductionEstimate2 : ReductionEstimateOfFiberBounds)
    (hFiberComparison : FiberComparisonOfIntermediateBounds) :
    CoreTransvectionFiberLaws := by
  have hDatum2 : DatumOfGeodesicProfile := hGeodesicDatum hV hW hR
  have hAdapted15 : AdaptedOfWithinBounds := hFiberAdaptedness hV hW hR
  have hInterlacing2 : InterlacingMassDifferenceBounds := hInterlacingLaws hV hW hR
  have hLeftEstimate4 : LeftEstimate := hFiberBounds hV hW hR hAdapted15
  have hCenteredNorm : CenteredFiberNormInvariant := hNormInvariance hV hW hR hAdapted15
  have hInterpolation : FiltrationInterpolation := hLocalDist hV hW hR hAdapted15 hLeftEstimate4 hCenteredNorm
  have hCurveHeight2 : PrimePowerCombinationApproximation := hCoordCombination hV hW hR
  have hDegreeEstimate5 : DegreeEstimate := hReductionEstimate2 hV hW hR hAdapted15 hLeftEstimate4
  have hCombinedResult : ThreeTermComparison := hFiberComparison hV hW hR hAdapted15 hLeftEstimate4 hCenteredNorm hInterlacing2 hCurveHeight2 hDegreeEstimate5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem window_conclusion_of_estimates (hV : wittCoordinateLaws) (hW : limitEstimateLaws) (hR : DegreeTransferLaws) (hF : CoreTransvectionFiberLaws)
    (hTransfer46 : TransferOfCoreFiberLaws) : TransvectionTransferStatement :=
  hTransfer46 hV hW hR hF

end ArithmeticCore.E.WindowWeightTheory
