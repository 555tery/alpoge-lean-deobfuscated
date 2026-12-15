/- Reading edition
Assembles many previously established component lemmas, including cardinality bounds,
homogenization and substitution laws, into the final positive homogeneity statement.
-/

import P.Arithmetic.M.MainTheoremAssemblyVariants
import P.Arithmetic.E.ExtendedCardinalityBounds
import P.Arithmetic.E.ExtendedSystemHeightAndWeightBounds
import P.Arithmetic.E.ExtendedCoordinateHeightEstimates
import P.Arithmetic.I.IntegerLogHeightAndHomogenizedRelations
import P.Arithmetic.H.HomogenizationOperatorLaws
import P.Arithmetic.W.WittSubstitutionFiltrationLaws
import P.Arithmetic.P.PivotTailFiltrationAndInverseBound
import P.Arithmetic.W.WittMultiplicationWeightedHomogeneity
import P.Arithmetic.W.WittRelationCoefficientIdentities
import P.Arithmetic.W.WeightedGradingOfWittRelations
import P.Arithmetic.S.ScaledWeightsAndRelationProductTransfer
import P.Arithmetic.B.BaseChangeRelationLift
import P.Arithmetic.C.ConstraintReductionAssembly
import P.Arithmetic.W.WeightedAuxiliaryBezoutIdentity
import P.Arithmetic.S.StageParameterBounds
import P.Arithmetic.S.StageHomogenizationTransfer
import P.Arithmetic.W.WittHomogenizedVanishingDescent
import P.Arithmetic.S.StageTransferAndDescentAssembly

namespace ArithmeticCore.E.PositivelyHomogeneous

theorem of_le_const_level : ArithmeticCore.E.PositivelyHomogeneous :=
  main_of_all_component_laws cardinality_bounds height_transfer_bounds extended_coordinate_height_bounds
      relation_polys_bound_and_vanishing homogenization_laws substitution_laws inverse_pow_coeff_bounds
      wittMul_support_weights witt_relation_coeff_identities homogeneous_witt_relation_coeffs
    derive_relation_product_transfer relation_lift_membership constraint_reduction_assembly slot_bezout_identity
        stage_homogenization_parameter_bounds stage_homogenization_transfer hHeightPos3
        derive_from_stage_transfer_and_descent

end ArithmeticCore.E.PositivelyHomogeneous
