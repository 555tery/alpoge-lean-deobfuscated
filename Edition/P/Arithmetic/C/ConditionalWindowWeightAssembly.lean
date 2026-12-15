/- Reading edition
Assembles nine intermediate window weight statements from three families of laws and
conditional implications, then derives the final statement from their conjunction.
-/

import P.Arithmetic.W.WindowWeightEstimateDependencies

namespace ArithmeticCore.E.WindowWeightTheory
open ArithmeticCore.E.DegreeCompatible

theorem window_estimates_of_implications (hV : wittCoordinateLaws) (hW : limitEstimateLaws) (hR : DegreeTransferLaws)
    (hGeodesicDatum : GeodesicDatumFromLaws)
    (hFiberAdaptedness : FiberAdaptednessFromLaws)
    (hInterlacingLaws : InterlacingMassBoundsFromLaws)
    (hFiberBounds : FiberBoundsOfAdaptedness)
    (hNormInvariance : NormInvarianceOfAdaptedness)
    (hLocalDist : LocalDistanceOfFiberBoundsAndNorm)
    (hCoordCombination : CoordinateCombinationFromLaws)
    (hReductionEstimate2 : ReductionEstimateOfFiberBounds)
    (combine_consequences : FiberComparisonOfIntermediateBounds) :
    CoreTransvectionFiberLaws := by
  have auxiliary_estimate_of_coordinate_laws : DatumOfGeodesicProfile := hGeodesicDatum hV hW hR
  have discriminant_second_factor_adapted : AdaptedOfWithinBounds := hFiberAdaptedness hV hW hR
  have interlacing_mass_difference_bounds : InterlacingMassDifferenceBounds := hInterlacingLaws hV hW hR
  have generic_fiber_bounds_of_adaptedness : LeftEstimate := hFiberBounds hV hW hR discriminant_second_factor_adapted
  have generic_fiber_norm_eq_of_adaptedness : CenteredFiberNormInvariant := hNormInvariance hV hW hR discriminant_second_factor_adapted
  have interpolation_of_fiber_estimates : FiltrationInterpolation := hLocalDist hV hW hR discriminant_second_factor_adapted generic_fiber_bounds_of_adaptedness generic_fiber_norm_eq_of_adaptedness
  have coordinate_combination_bounds : PrimePowerCombinationApproximation := hCoordCombination hV hW hR
  have filtrationFiber : DegreeEstimate := hReductionEstimate2 hV hW hR discriminant_second_factor_adapted generic_fiber_bounds_of_adaptedness
  have hCombinedResult : ThreeTermComparison := combine_consequences hV hW hR discriminant_second_factor_adapted generic_fiber_bounds_of_adaptedness generic_fiber_norm_eq_of_adaptedness interlacing_mass_difference_bounds coordinate_combination_bounds filtrationFiber
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem window_conclusion_of_estimates (hV : wittCoordinateLaws) (hW : limitEstimateLaws) (hR : DegreeTransferLaws) (hF : CoreTransvectionFiberLaws)
    (hFinal4 : TransferOfCoreFiberLaws) : TransvectionTransferStatement :=
  hFinal4 hV hW hR hF

end ArithmeticCore.E.WindowWeightTheory
