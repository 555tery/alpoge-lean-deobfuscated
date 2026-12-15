/- Reading edition
Combines asymptotic extension and polynomial estimates to obtain an additive bound of the
form L + C and deduces existence of matrix height bounds.
-/

import P.Arithmetic.S.SharpPairHeightAndUniformAbc
import P.Vojta.M.MatrixHeightBoundMonotonicityTransfer

namespace ArithmeticCore

open V V.AbcCriteria V.AbcCriteria.Compatibility V.AbcCriteria.Assumptions2 in
theorem V.additive_bound_for_singleton_degree (d : ℕ) : LogJacobianHeightBound3 {d} fun C L => L + C :=
  log_jacobian_height_bound_reduction exists_extension_preserving_asymp.1 place_residue_properties SmallHeight.generated_field_height_bound SmallHeight.coordinate_log_height_le_tuple SmallHeight.place_log_sum_le_sum_heights
    (compatibility_reduction_of_packages exists_extension_preserving_asymp.1 place_residue_properties (exists_ultraproduct_points place_residue_properties) (ultraproduct_integral_over_rationals degree_estimates place_residue_properties)
      (simple_root_tower_lift_reduction LogJacobianBounds.finite_dual_derivations_exist LogJacobianBounds.derivation_eq_zero_of_basis exists_extension_preserving_asymp.2.1)
      (tower_derivation_compatibility LogJacobianBounds.finite_dual_derivations_exist LogJacobianBounds.derivation_eq_zero_of_basis exists_fg_transcendence_descent LogJacobianBounds.log_jacobian_point_bound
        SmallHeight.place_log_sum_comparison) (tower_estimate_of_det_coordinates TensorValuationExtension.tensor_valuation_extension_results.2)
      (row_estimates_of_coordinate_transform place_residue_properties LogJacobianBounds.derivation_eq_zero_of_basis (stages2.rational_extension_reduction_holds exists_extension_preserving_asymp.2.1)
        (AbcCriteria.rational_places_of_degree_one_gate (V.binomialRowFactor.mono (Set.subset_univ _))))
      (determinant_height_bound_reduction finite_place_ramification_discriminant_bounds nonarchimedean_det_rank_one_update_bound)) d

theorem matrix_height_bound_exists2 : HeightFunctions.MatrixHeightBoundExists := fun d => V.MatrixHeightBoundExists.matrix_height_bound_exists (V.additive_bound_for_singleton_degree d)

end ArithmeticCore
