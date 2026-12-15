/- Reading edition
Combines homogenization, substitution and coefficient laws into Witt null space descent,
then derives the scaled-to-balanced vanishing reduction from height recursion and bounded
integral remainders.
-/

import P.NumberFields.S.ScaledBalancedVanishingAssembly
import P.NumberFields.E.ExtendedRelationEstimatesAssembly
import P.NumberFields.W.WittNullSpaceDescentFromInputs
import P.NumberFields.C.CoprimeNatWittUnit
import P.NumberFields.E.ExactWeightTeichmullerScaling
import P.NumberFields.H.HomogenizedEvaluationAtOne
import P.NumberFields.S.ScaledSubstitutionEvaluation
import P.NumberFields.G.GradedSelectedEndpoint
import P.NumberFields.N.NullSpaceDescentReduction
import P.NumberFields.L.LevelExponentAndDegreeBounds
import P.NumberFields.N.NullSpaceTransferLiftingBounds
import P.NumberFields.S.SelectedFrobeniusPowerTransfer
import P.NumberFields.A.AuxiliaryRelationPowerDecomposition
import P.NumberFields.R.RelationCoefficientSubstitutionLaws
import P.NumberFields.H.HomogenizedRelationExactWeights
import P.NumberFields.R.RelationProductTransfer
import P.Arithmetic.H.HomogenizationOperatorLaws
import P.Arithmetic.W.WittSubstitutionFiltrationLaws
import P.Arithmetic.P.PivotTailFiltrationAndInverseBound
import P.Arithmetic.W.WittMultiplicationWeightedHomogeneity

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous

theorem assemble_lifted_polynomial_estimate : WittVanishingDescent :=
  witt_null_space_descent_of_inputs ArithmeticCore.E.PositivelyHomogeneous.homogenization_laws
      ArithmeticCore.E.PositivelyHomogeneous.substitution_laws ArithmeticCore.E.PositivelyHomogeneous.inverse_pow_coeff_bounds
      ArithmeticCore.E.PositivelyHomogeneous.wittMul_support_weights homogenized_witt_coeff_identity
      homogenized_relation_coeff_weight
    assemble_lifted_relation_bounds selected_frobenius_power_transfer auxiliary_relation_power_decomposition
        lifting_parameter_bounds assemble_local_lifting_bounds ev_scale_of_exact_weight ev_homogenized_at_one
        ev_scaled_substitution selectedEndpoint lifted_estimate_of_local_global

theorem scaled_to_balanced_vanishing_reduction (hT : heightRecursionProperties) (hR : boundedIntegralRemainder) :
    scaledToBalancedVanishingReduction :=
  scaled_balanced_vanishing_of_components hT hR height_transfer_bounds hSelect hHeightEstimates
      extended_relations_map_and_bounds assemble_lifted_polynomial_estimate coprime_nat_is_witt_unit

end ArithmeticCore.NumberFields.PositivelyHomogeneous
