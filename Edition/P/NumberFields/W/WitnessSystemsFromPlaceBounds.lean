/- Reading edition
Combines fractional ideal place bounds and bounded integral remainders with shear and
graph estimates to establish existence of witness systems.
-/

import P.NumberFields.W.WitnessSystemsFromIntegralGraphData
import P.NumberFields.N.NumberFieldApproximationConstantBounds
import P.NumberFields.N.NormalizedLogNormIdentities
import P.NumberFields.S.ShearThresholdFromFieldConstants
import P.NumberFields.B.BalancedIntegralRepresentatives
import P.NumberFields.P.PowerScalingFromPlaceBounds
import P.NumberFields.B.BoundedIntegralPowerDecomposition
import P.NumberFields.B.BoundedProductFromIntegralRemainder
import P.NumberFields.S.SmallLinearCombinationsFromIdealBounds
import P.NumberFields.B.BoundedShearedIntegralPair
import P.NumberFields.I.IntegralGraphDataConstruction
import P.NumberFields.I.IntegralGraphHeightBounds
import P.Arithmetic.P.ProjectiveHeightFromNormFormula
import P.Arithmetic.B.BoundedShearSelection
import P.Arithmetic.B.BinaryFormShearIdentities
import P.Arithmetic.S.ShearedFormCoefficientHouseBound
import P.Arithmetic.H.HomogeneousEvaluationHouseBound
import P.Arithmetic.B.BinaryFormEvaluationRadicalBound
import P.Arithmetic.P.ProjectiveValuationLossInvariance
import P.Arithmetic.S.ShearValuationLossInvariance
import P.Arithmetic.H.HeightFromNormAndFinitePlaces
import P.Arithmetic.I.IdealMultiplicityClassDecomposition

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open ArithmeticCore.NumberFields

theorem graph_data_of_place_and_remainder (hPlaceBounds : fractionalIdealPlaceBounds) (hSR : boundedIntegralRemainder) : WitnessSystemExistence :=
  graph_data_of_integral_components (shear_threshold_of_constant_bounds number_field_constant_bounds)
    (integral_graph_data_of_components number_field_constant_bounds log_norm_properties
      (bounded_sheared_pair_of_components (balanced_pair_of_place_bounds hPlaceBounds (ArithmeticCore.Gadget.projective_height_of_quotient_formula ArithmeticCore.F.height_norm_formula) number_field_constant_bounds) number_field_constant_bounds
        ArithmeticCore.Gadget.exists_bounded_good_shear ArithmeticCore.Gadget.shear_identities ArithmeticCore.Gadget.shear_coeff_log_house_bound
        ArithmeticCore.Gadget.homogeneous_eval_log_house_bound ArithmeticCore.Gadget.eval_radical_le_loss_add_log_norm ArithmeticCore.Gadget.loss_eq_of_cross_mul_eq
        (ArithmeticCore.Gadget.loss_shear_of_shear_identities ArithmeticCore.Gadget.shear_identities))
      (power_scaling_of_place_bounds hPlaceBounds number_field_constant_bounds log_norm_properties) (bounded_power_decomposition_of_bounds hPlaceBounds ArithmeticCore.F.power_factorization_log_bound number_field_constant_bounds log_norm_properties)
      (product_relation_of_remainder hSR number_field_constant_bounds) (bounded_linear_combination_of_bounds hPlaceBounds hSR number_field_constant_bounds))
    (graph_bounds_of_integral_data number_field_constant_bounds log_norm_properties)

end ArithmeticCore.NumberFields.CoordDual.Data2
