/- Reading edition
Combines period representations, truncated counting properties and specialization
estimates to obtain the height-to-pair reduction and the passage from additive errors to a
sharp bound.
-/

module
public import P.Vojta.L.LogFormPeriodRepresentations
public import P.Vojta.L.LocalBoundsFromChartCover
public import P.Vojta.S.SummingLocalChartHeightBounds
public import P.Vojta.T.TruncatedCountFinitePlaceFormula
public import P.Vojta.S.SpecializationPointsAndChartEstimates
public import P.Vojta.S.SpecializationHeightBoundReductions

@[expose] public section

namespace ArithmeticCore.V.importedCharts

theorem height_to_pair_bound_step : HeightToPairBoundStep :=
  (height_consequences_of_chart_bounds exists_period_representation local_bounds_from_chart_cover
      height_bound_from_local_estimates trunc_count_properties form_estimates_of_cover_and_count
      height_steps_of_count_and_forms).1

theorem additive_error_to_sharp_bound : AdditiveErrorToSharpBound :=
  (height_consequences_of_chart_bounds exists_period_representation local_bounds_from_chart_cover
      height_bound_from_local_estimates trunc_count_properties form_estimates_of_cover_and_count
      height_steps_of_count_and_forms).2

end ArithmeticCore.V.importedCharts
