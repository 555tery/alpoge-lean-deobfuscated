/- Reading edition
Combines homogenization, substitution, inverse power coefficient bounds and Witt
multiplication support estimates to establish the lifted polynomial estimate.
-/

import P.NumberFields.W.WeightedHomogenizationSetup
import P.NumberFields.E.ExtendedRelationBoundsAndEvaluation
import P.NumberFields.W.WittScalingAndVanishingDescent
import P.NumberFields.W.WittLiftingDegreeAndWeightBounds
import P.NumberFields.W.WittRelationRenamingAndSlotTransfer
import P.NumberFields.H.HomogenizedWittRelationEstimates
import P.Arithmetic.H.HomogenizationLawsProof
import P.Arithmetic.S.ScaledSubstitutionDegreeBounds
import P.Arithmetic.P.PivotFiltrationAndWittMulWeights

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous

theorem assemble_lifted_polynomial_estimate : WittNullSpaceDescent :=
  witt_null_space_descent_of_inputs ArithmeticCore.E.PositivelyHomogeneous.homogenization_laws
      ArithmeticCore.E.PositivelyHomogeneous.substitution_laws ArithmeticCore.E.PositivelyHomogeneous.inverse_pow_coeff_bounds
      ArithmeticCore.E.PositivelyHomogeneous.wittMul_support_weights
      homogenized_witt_coeff_identity homogenized_relation_coeff_weight
    assemble_lifted_relation_bounds selected_frobenius_power_transfer auxiliary_relation_power_decomposition
        lifting_parameter_bounds assemble_local_lifting_bounds ev_scale_of_exact_weight ev_homogenized_at_one
        ev_scaled_substitution selectedEndpoint lifted_estimate_of_local_global

end ArithmeticCore.NumberFields.PositivelyHomogeneous
