/- Reading edition
Combines arithmetic and polynomial estimates to establish the extended setup, coordinate
bounds, vanishing of relations and compatibility with coefficient maps.
-/

import P.NumberFields.E.ExtendedSetupAssembly
import P.NumberFields.A.AlgebraicIntegerHouseAndNormBounds
import P.NumberFields.W.WeightedDegreeRules
import P.NumberFields.S.SelectedProductLogNormBounds
import P.NumberFields.P.PrimeLogBoundsFromHeightRecursion
import P.NumberFields.H.HomogenizingCoordinateLogBounds
import P.NumberFields.F.FactorSlotCoordinateBounds
import P.NumberFields.B.BezoutSlotCoordinateBounds
import P.NumberFields.E.ExtendedRelationDegreeHeightBounds
import P.NumberFields.W.WeightedHomogenizationAtScaledPoints
import P.NumberFields.W.WeightedHomogenizationCoefficientMap
import P.NumberFields.M.MappedRelationDegreeWeightBounds

namespace ArithmeticCore.NumberFields.PositivelyHomogeneous

theorem height_transfer_bounds : HeightTransferBounds :=
    extended_setup_of_bounds house_and_log_norm_laws weighted_degree_rules_holds selected_product_and_level_bounds_holds

theorem hSelect : extendedCoordinateAndPrimeLogBounds :=
    extended_coord_and_prime_log_bounds prime_log_and_offset_bounds house_and_log_norm_laws
    base_and_homogenizing_coord_bounds factor_slot_coordinate_bounds bezout_slot_coordinate_bounds

theorem hHeightEstimates : ExtendedRelationBoundsAndVanishing :=
    extended_relation_bounds_and_vanishing extended_relations_degree_height_bound extended_relations_vanish

theorem extended_relations_map_and_bounds : ExtendedRelationMapAndBounds :=
    extended_relation_map_and_bounds mapLattice mapped_relation_degree_weight_bounds

end ArithmeticCore.NumberFields.PositivelyHomogeneous
