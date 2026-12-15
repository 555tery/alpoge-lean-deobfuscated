/- Reading edition
Combines the fractional ideal existence hypothesis and height estimates with the
factorization and stage results to establish the enlarged system reduction.
-/

import P.NumberFields.B.BalancedFactorizationReduction
import P.NumberFields.B.BalancedMultipleFromPrincipalIdeal
import P.NumberFields.B.BalancedElementHouseAndNormBounds
import P.NumberFields.B.BalancedAlgebraicIntegerFactorization
import P.NumberFields.F.FactorizationParameterEstimates
import P.NumberFields.N.NullSubmoduleMapInclusion
import P.NumberFields.W.WittWeightScalingUnderReindexing
import P.NumberFields.W.WittCoordinateEvaluationReindexing
import P.NumberFields.F.FrobeniusLiftVariableReindexing
import P.NumberFields.W.WittPolynomialEvaluationUnderRenaming
import P.NumberFields.W.WittRelationSpaceReindexing
import P.NumberFields.F.FactorRelationPowerTransfer
import P.NumberFields.F.FactorExtensionWeightMonotonicity
import P.NumberFields.E.ExtendedTupleLogHouseBounds
import P.NumberFields.E.ExtendedRelationRenamingBounds
import P.NumberFields.P.ProductLogNormBounds
import P.NumberFields.L.LatticeBoundsAndMultilinearInterpolation

namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

theorem reduction_of_ideal_and_height_bounds (hE : FractionalIdealApproximation) (hT : heightRecursionProperties) :
    balancedToNonzeroVanishingReduction :=
  reduction_of_factorization_and_bounds (bounded_factorization_of_balancing (balanced_multiple_of_ideal_approx
      hE) balanced_element_bounds) (factorization_bounds_of_height_bounds hT) extended_point_height_bounds
      extended_relation_bounds
    extended_stage_and_norm_bounds (descend_factor_extension_vanishing null_space_map_of_stage_bounds
        reindex_weight_bounds (reindex_relation_space_le reindex_weight_bounds ev_reindex_witt_coordinates)
        transfer_frobenius_power_mod_relation ev_reindex_witt_coordinates
      reindex_frobenius_lift_X eval_witt_variables_rename)

theorem reduction_of_ideal_estimate_variant (hE : fractionalIdealPlaceBounds) (hT : heightRecursionProperties) :
    balancedToNonzeroVanishingReduction :=
  reduction_of_ideal_and_height_bounds hE hT

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
