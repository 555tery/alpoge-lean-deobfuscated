/- Reading edition
Combines specialization and local height estimates to obtain seven-jump bounds for
logarithmic cotangent data and a regularity criterion when all label sets are empty.
-/

import P.Arithmetic.J.JumpIterateStepBounds
import P.Arithmetic.A.AbelianLogCotangentHeightBounds
import P.Consequences.C.CountingElementsOfBoundedAlgebraicSize
import P.Consequences.A.AlgebraicSizeOfIntegerLinearForms
import P.Consequences.A.AbsoluteValueBoundsForSpecializedRoots
import P.Consequences.G.GroundRelationEffectiveBound
import P.Consequences.I.IndeterminateSizeAndLogEstimates
import P.Consequences.D.DerivationCoefficientsAndValuationRatios
import P.Consequences.C.CotangentMinorNonvanishing
import P.Consequences.G.GrowthBoundsForPolynomialCoordinateData
import P.Consequences.F.FinitePlaceUnitNormalization
import P.Consequences.F.FinitePlaceAndHeightBudgetEstimates
import P.Consequences.P.PairedGrowthConclusionAssembly
import P.Consequences.G.GenericPointDerivationFormula
import P.Consequences.P.ProximityBoundWithEmptyBoundary
import P.Consequences.R.RegularDerivationsFromConstantLogValues
import P.Consequences.R.RationalLogFormTestPoint

namespace ArithmeticCore.Effective.LogCotangent2

open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2

theorem bounded_specialisation_two_jumps : BoundedRelationsGiveSpecialisation (ArithmeticCore.V.Vojta.jump2^[2] importedVojtaConst) :=
  have additionLawsExistIff := ArithmeticCore.Effective.GeneratedCotangent2.box_estimates_above_vojta_const
      importedVojtaConst fun _ => le_rfl
  lift_bound_using_integer_linear_forms _ _ (jump_iterate_step_bounded 1 2) (jump_iterate_property 1)
      (Size2.effective_noether_normalization _ _ (base_step_bounded 1) additionLawsExistIff.1
      additionLawsExistIff.2.2.2.1)

theorem homogeneous_local_height_after_four (j : ℕ) (h : 4 < j) : HomogeneousLocalHeightBound
    (ArithmeticCore.V.Vojta.jump2^[j] importedVojtaConst) :=
  coordinate_data_reduction_holds _ _ (jump_iterate_step_bounded 4 j h) (jump_iterate_property 4)
      (specialized_root_bound_holds _ _ (jump_iterate_step_bounded 1 4) (jump_iterate_property 1))
    (lift_bound_for_indeterminate_values _ _ (jump_iterate_step_bounded 1 4) (jump_iterate_property 1))
    (valuation_bound_of_frame_expansion _ _ _ (jump_iterate_step_bounded 2 3) (jump_iterate_step_bounded 3 4)
        (jump_iterate_property 2) bounded_specialisation_two_jumps (bounded_generic_lift_reduction _ _
        (jump_iterate_step_bounded 2 3) (jump_iterate_property 2)))

theorem chart_local_height_after_four (j : ℕ) (h : 4 < j) : ChartLocalHeightBound (ArithmeticCore.V.Vojta.jump2^[j] importedVojtaConst) :=
  finite_place_unit_reduction _ _ (jump_iterate_step_bounded 4 j h) (jump_iterate_property 4)
      (specialized_root_bound_holds _ _ (jump_iterate_step_bounded 1 4) (jump_iterate_property 1))
    (lift_bound_for_indeterminate_values _ _ (jump_iterate_step_bounded 1 4) (jump_iterate_property 1))
    (cotangent_minor_bound _ _ _ (jump_iterate_step_bounded 2 3) (jump_iterate_step_bounded 3 4)
        (jump_iterate_property 2) bounded_specialisation_two_jumps (bounded_generic_lift_reduction _ _
        (jump_iterate_step_bounded 2 3) (jump_iterate_property 2)))

theorem seven_jump_height_estimates : SinglePolynomialHeightBound (ArithmeticCore.V.Vojta.jump2^[7] importedVojtaConst)
    (growthValue (ArithmeticCore.V.Vojta.jump2^[7] importedVojtaConst)) ∧
    PolynomialFamilyHeightBound (ArithmeticCore.V.Vojta.jump2^[7] importedVojtaConst) (growthValue
        (ArithmeticCore.V.Vojta.jump2^[7] importedVojtaConst)) :=
  paired_growth_conclusions_of_aux _ _ (jump_iterate_step_bounded 6 7) (jump_iterate_property 6)
      (bounded_algebraic_size_count _ _ (jump_iterate_step_bounded 1 6) (jump_iterate_property 1))
    (ground_relation_bound_holds subgroup_structure_and_steps _ _ (jump_iterate_step_bounded 1 6).1
        (jump_iterate_property 1) (bounded_generic_lift_reduction _ _ (jump_iterate_step_bounded 1 6)
        (jump_iterate_property 1)))
    (homogeneous_local_height_after_four 6 (by norm_num)) (chart_local_height_after_four 6 (by norm_num))
    (finite_place_height_bound_holds _ _ (jump_iterate_step_bounded 5 6) (jump_iterate_property 5)
        (lift_bound_for_indeterminate_values _ _ (jump_iterate_step_bounded 1 5) (jump_iterate_property 1))
      (chart_local_height_after_four 5 (by norm_num)))
    (extend_bound_using_infinite_cosets specialisation_affine_closed _ _ (restricted_height_bound_of_estimates importedVojtaConst _
      ⟨imported_vojta_const_is_growth, fun b => imported_vojta_const_is_growth.jump_iterate_mono 4 2 b⟩
      ArithmeticCore.Effective.GeneratedCotangent2.box_estimates_above_vojta_const Field.regularity_of_specialisation ArithmeticCore.EffectiveDiophantineBounds2.vojta_base_height_bound))

theorem seven_jump_approximation_bound :
    EmptyBoundaryProximityBound (ArithmeticCore.V.Vojta.jump2^[7] importedVojtaConst) (growthValue
        (ArithmeticCore.V.Vojta.jump2^[7] importedVojtaConst)) :=
  empty_boundary_proximity_reduction (generic_cotangent_holds closed_subgroup_structure subgroup_structure_and_steps)
      _ _ _ (jump_iterate_step_bounded 5 6) (jump_iterate_step_bounded 6 7) (jump_iterate_property 5)
    (bounded_generic_lift_reduction _ _ (jump_iterate_step_bounded 5 6) (jump_iterate_property 5))
    (derive_generic_point_size_bound closed_subgroup_structure _ _ (jump_iterate_step_bounded 1 5).1
        (bounded_generic_lift_reduction _ _ (jump_iterate_step_bounded 1 5) (jump_iterate_property 1)))
    (bounded_data_of_derivation_field (derivation_field_of_no_exact_forms exact_log_form_combination_vanishes) _ _
        (jump_iterate_step_bounded 1 5) (jump_iterate_property 1)) (jump_iterate_retraction 5 (by norm_num))
    (exceptional_size_transfer_holds _ _ (jump_iterate_step_bounded 1 5) (jump_iterate_property 1))
        (bounded_algebraic_size_count _ _ (jump_iterate_step_bounded 1 5) (jump_iterate_property 1))
    (homogeneous_local_height_after_four 5 (by norm_num))

theorem regularity_of_empty_labels : EmptyBoundaryDerivativeRegularity := regularity_of_determined_frame subgroup_structure_and_steps

end ArithmeticCore.Effective.LogCotangent2
