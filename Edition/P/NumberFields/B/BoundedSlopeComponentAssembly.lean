/- Reading edition
Combines several intermediate bounds and their supporting estimates to establish a
component of the bounded slope argument.
-/

import P.NumberFields.B.BoundedPlaneBasisAndArithmeticModel
import P.NumberFields.F.FiltrationMinKernelAndShiftMatrixBounds
import P.NumberFields.F.FiberReductionAndLocalDegreeFormulas
import P.NumberFields.I.IdealFactorsAndPrimeLogNormBounds
import P.NumberFields.N.NormCoprimalityEstimatesCopy
import P.NumberFields.P.PowerTowerRelativeHeightBounds
import P.NumberFields.S.ShiftDegreesAndLocalEvaluationImages
import P.NumberFields.L.LocalHeightSectionBoundVariant

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

theorem bounded_slope_component : jetExtensionStatement :=
  jet_extension_of_jet_reduction arithmetic_model_exists (arithmetic_reduction_estimates_holds
      local_value_eq_neg_sum_degree adjusted_degree_section_bound
    (shift_degree_reduction exists_coprime_eval_basis_change exists_shift_matrix_scaled_left_inv)
        (local_height_bound exists_coprime_eval_basis_change) adapted_fiber_identities
    (coprime_congruence_bound tower_rel_lower_bound sum_rel_lift_le_of_pairwise_coprime eval_lift_le_weighted_sup
        exists_prime_log_norm_approximation step_dim_positive_part_sum_lower_bound adapted_fiber_identities)
        fiber_reduction_estimates)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
