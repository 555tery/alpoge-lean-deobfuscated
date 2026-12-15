/- Reading edition
Proves the radical alternative derived from local bounds by applying a previously
assembled chain of auxiliary implications to the required component lemmas.
-/

module
public import P.Arithmetic.P.ProductFormulaWeightedOrderBound
public import P.Arithmetic.D.DiscriminantOrderWeightLowerBound
public import P.Arithmetic.C.CyclotomicUnramifiedAwayFromP
public import P.Arithmetic.P.ProjectiveOrderUnderExtension
public import P.Arithmetic.U.UnramifiedWeightedSumBaseChange
public import P.Arithmetic.H.HeightPlaceEstimates
public import P.Arithmetic.W.WeightedRadicalBoundForScaledJInvariant
public import P.Arithmetic.U.UnitValuationDescentForLargePrimes

@[expose] public section

namespace ArithmeticResults

open ArithmeticCore.ExtendedVars.RationalPlaces

theorem radical_alternative_of_local_bounds_proof : RadicalAlternativeOfLocalBounds :=
  large_prime_local_bound_of_inputs weighted_order_height_bound vanishing_order_volume_bound
      cyclotomic_unramified_away_from_p prime_below_and_order_scaling weighted_sum_base_change_bound
    (scaled_j_radical_bound_of_inputs height_place_estimates)

end ArithmeticResults
