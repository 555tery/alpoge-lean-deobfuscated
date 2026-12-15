/- Reading edition
Assembles the auxiliary parameter estimates record by supplying each component
implication, such as integral closure properties, regular reduction and rational place
facts.
-/

import P.GeometricBounds.F.FunctionFieldClosureProperties
import P.GeometricBounds.R.ReductionDimensionBound
import P.GeometricBounds.C.CompatibleLaurentExpansionConstruction
import P.GeometricBounds.G.GenusAndNormalityOfRegularFunctions
import P.GeometricBounds.G.GeometricNormalityOfStandardFiltrations
import P.GeometricBounds.A.AbsoluteValueComparisonForLaurentData
import P.GeometricBounds.R.ReductionModelsFromCompatibleExpansions
import P.GeometricBounds.C.ChoosingFrobeniusReductionCoordinates
import P.GeometricBounds.I.IntegralResidueLift
import P.GeometricBounds.D.DimensionFromDistinctLaurentOrders
import P.GeometricBounds.C.CompositeLaurentValuationRing
import P.GeometricBounds.R.RationalPlaceFactsFromIntegralClosure
import P.GeometricBounds.F.FieldBoundsFromAdditionLaws
import P.GeometricBounds.F.FrobeniusConstantReduction
import P.GeometricBounds.V.ValuationCriteriaAndLaurentOrders
import P.GeometricBounds.R.RegularReductionAssembly
import P.GeometricBounds.P.PositivePowersOutsideValuationRings

namespace ArithmeticCore.MilnorWood2.Field

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  closure := integral_closure_properties
  regular := regular_reduction
  placeData4 := laurent_bound_of_absolute_values
  place_properties := adjoin_membership_iff
  closureBound := pole_existence_of_rational_places
  order_nonpos_and_gap_encard_eq := regularOff_properties_of_pole
  mainInputs_holds := tensor_domain_of_field_properties
  dimension := reduction_dimension_of_scaled_periods
  surjective_to_field := integral_lifts_of_dimension_preservation
  parameter := local_parameters_of_integral_lifting
  expansion := compatible_expansions_of_parameters
  model := filtration_reduction_of_expansion
  exists_simultaneous_scaled_bounds := bounded_coordinates_of_models
  placeBound := field_bound_of_addition_laws

end ArithmeticCore.MilnorWood2.Field
