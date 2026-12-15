/- Reading edition
Combines logarithmic form reconstruction and transfer results to obtain explicit proximity
and height bounds at the eighth iterate, alongside chart size and boundary coset results.
-/

import P.Arithmetic.I.IteratedJumpFaltingsBounds
import P.Arithmetic.L.LogCotangentHeightEstimates
import P.Arithmetic.F.FiniteCosetsForDivisionSubgroups
import P.Consequences.T.TorusQuadraticSectionAndRadicality
import P.Consequences.P.PolynomialWitnessBoundTransfer
import P.Consequences.E.ExpandedEquationChartReduction
import P.Consequences.B.BoundedPowerBasisDenominatorClearing
import P.Consequences.N.NormalizedTangentsAndLogFormValues
import P.AdditionalResults.F.FinitePlaceProximityBoundTransport
import P.AdditionalResults.D.DiscriminantAdjustedDivisorHeightBounds
import P.AdditionalResults.P.PolynomialImageHeightBoundTransport
import P.AdditionalResults.C.CommonSizeBoundsForAbelianCharts

namespace AbelianSetting2

open ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2
    ArithmeticCore.Effective.LogCotangent2

theorem bounded_log_forms_of_two_lt_iterate (j : ℕ) (h : 2 < j := by norm_num) : BoundedLogFormReconstruction
    (ArithmeticCore.V.Vojta.jump2^[j] importedVojtaConst) :=
  derive_normalized_form_transfer subgroup_structure_and_steps (chart_reduction_via_algebraic_closure
      closed_subgroup_structure subgroup_structure_and_steps) _ _ (jump_iterate_step_bounded 2 j h)
      (jump_iterate_property 2)
    (addition_law_result_of_identities _ _ (jump_iterate_step_bounded 1 2) (height_estimate_of_step_bound _ _
        (base_step_bounded 1))) (bounded_polynomial_lift_holds _ _ (jump_iterate_step_bounded 1 2)
        (jump_iterate_property 1))

theorem finite_place_proximity_bound_eight : FinitePlaceProximityBound (ArithmeticCore.V.Vojta.jump2^[8] importedVojtaConst) :=
  finite_place_bound_of_log_bound projective_group_model_exists (projModel_group_law_holds chart_cotangent_relations_holds
      bracket_relation_holds global_subtraction_law_holds) closed_locus_and_inclusion_properties _ _
      (jump_iterate_step_bounded 7 8)
    (bounded_log_forms_of_two_lt_iterate 7) seven_jump_approximation_bound

theorem divisor_support_height_bound_eight : DivisorSupportHeightBound (ArithmeticCore.V.Vojta.jump2^[8] importedVojtaConst) :=
  divisor_height_bound_of_log_bound projective_group_model_exists (projModel_group_law_holds
      chart_cotangent_relations_holds bracket_relation_holds global_subtraction_law_holds)
      closed_locus_and_inclusion_properties subgroup_structure_consequence
    regularity_of_empty_labels _ _ (jump_iterate_step_bounded 7 8) (bounded_log_forms_of_two_lt_iterate 7) seven_jump_height_estimates.1

theorem polynomial_image_height_bound_eight : PolynomialImageHeightBound (ArithmeticCore.V.Vojta.jump2^[8] importedVojtaConst) :=
  polynomial_image_bound_of_log_bound projective_group_model_exists closed_sets_have_homogeneous_cuts
      (projModel_group_law_holds chart_cotangent_relations_holds bracket_relation_holds global_subtraction_law_holds)
      closed_locus_and_inclusion_properties
    subgroup_structure_consequence regularity_of_empty_labels _ _ (jump_iterate_step_bounded 7 8)
        (bounded_log_forms_of_two_lt_iterate 7) seven_jump_height_estimates.2

theorem common_chart_size_exists : ExistsCommonChartSize := exists_common_chart_size importedAdditionLawsExistProof

end AbelianSetting2

theorem ArithmeticCore.Effective.LogCotangent2.bounded_boundary_coset_cover_seven :
    ArithmeticResults.LogCotangent2.BoundedBoundaryCosetCover (ArithmeticCore.V.Vojta.jump2^[7]
        ArithmeticCore.EffectiveDiophantineBounds2.importedVojtaConst) :=
  ArithmeticResults.LogCotangent2.polynomial_witness_bound_transfer _ _ (jump_iterate_step_bounded 6 7) importedExplicitCosetListBound
