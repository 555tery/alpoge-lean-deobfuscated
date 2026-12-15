/- Reading edition
Combines Witt coordinate, limit estimate, and degree compatibility laws with window weight
estimates to establish the intermediate conjunction and its final consequence.
-/

import P.Arithmetic.T.TransvectionFiberLawAssembly
import P.Arithmetic.D.DegreeCompatibilityFromEstablishedLawsPart2
import P.Arithmetic.W.WindowWeightAdditionalEstimate
import P.Arithmetic.G.GenericFiberReductionAtGoodPrimes
import P.Arithmetic.G.GeodesicTransvectionDatumConstruction
import P.Arithmetic.W.WindowWeightSupportingImplications
import P.Arithmetic.C.CenteredGenericFiberNormFormula
import P.Arithmetic.P.PrimewiseWittFiberComparison
import P.Arithmetic.L.LocalDistanceBetweenNormalizedFibers
import P.Arithmetic.W.WittTransferFromCoreFiberLaws

namespace ArithmeticCore.E.WindowWeightTheory
open ArithmeticCore.E.DegreeCompatible

theorem window_weight_estimates : CoreTransvectionFiberLaws :=
  window_estimates_of_implications witt_coordinate_laws limit_estimate_laws degree_compatibility_transfer_laws
    isWindowWeight.Datum3.auxiliary_estimate_of_laws
    isWindowWeight.Datum3.adaptedness_of_laws
    isWindowWeight.LeftEstimate.supporting_estimate_of_laws
    isWindowWeight.LeftEstimate.left_estimate_of_adaptedness
    isWindowWeight.GenericFiberNorm.fiber_norm_equality_of_laws
    isWindowWeight.FiltrationInterpolation.interpolation_of_laws_and_estimates
    isWindowWeight.PrimePowerCombinationApproximation.additional_window_estimate_of_laws
    isWindowWeight.DegreeEstimate.degree_estimate_of_adaptedness
    isWindowWeight.ThreeTermComparison.three_term_comparison_of_estimates

theorem window_weight_conclusion : TransvectionTransferStatement :=
  window_conclusion_of_estimates witt_coordinate_laws limit_estimate_laws degree_compatibility_transfer_laws
      window_weight_estimates isWindowWeight.FinalReduction2.conclusion_of_window_estimates

end ArithmeticCore.E.WindowWeightTheory
