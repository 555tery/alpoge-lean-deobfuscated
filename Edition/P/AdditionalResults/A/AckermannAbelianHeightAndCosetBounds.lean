/- Reading edition
Combines abelian estimates and growth comparisons to obtain a height alternative and a
coset list bound with Ackermann levels seventeen and eighteen.
-/

import P.Arithmetic.I.IteratedJumpFaltingsBounds
import P.Arithmetic.A.AckermannBoundsForVojtaJumpTowers

namespace AbelianSetting2

open ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2
    ArithmeticCore.Effective.LogCotangent2

theorem importedAckermannOffCosetsBound : importedOffCosetsWith (fun g => ack 17 (g + 5)) fun g d => ack 17 (g + d + 5) :=
  height_bound_of_presentation projective_group_model_exists (projModel_group_law_holds chart_cotangent_relations_holds
      bracket_relation_holds global_subtraction_law_holds) _ _
      (ArithmeticCore.VojtaJumpTower.iterated_jump_step_bounded_by_ack 4 17)
    (addition_law_result_of_identities _ _ (jump_iterate_step_bounded 1 4) (height_estimate_of_step_bound _ _
        (base_step_bounded 1))) faltings_bound_fourth_iterate

end AbelianSetting2

namespace ArithmeticCore.Effective.LogCotangent2

open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2

theorem importedAckermannCosetListBound : importedCosetListWith (fun g => ack 18 (g + 5)) fun g d => ack 18 (g + d + 5) :=
  bounded_coset_list_reduction _ _ _ (jump_iterate_step_bounded 4 5)
      (ArithmeticCore.VojtaJumpTower.iterated_jump_step_bounded_by_ack 5 18) (jump_iterate_property 4)
      (bounded_generic_lift_reduction _ _ (jump_iterate_step_bounded 4 5) (jump_iterate_property 4))
    (derive_generic_point_size_bound closed_subgroup_structure _ _ (jump_iterate_step_bounded 1 4).1
        (bounded_generic_lift_reduction _ _ (jump_iterate_step_bounded 1 4) (jump_iterate_property 1)))
    (bounded_data_of_derivation_field (derivation_field_of_no_exact_forms exact_log_form_combination_vanishes) _ _
        (jump_iterate_step_bounded 1 4) (jump_iterate_property 1))
    (lift_growth_stabilizer_bound specialisation_diff_stabilizer uses_steps_of_subgroup_condition _ _
        (jump_iterate_step_bounded 2 4) (jump_iterate_property 2) (bounded_specialisation_holds _ _
        (jump_iterate_step_bounded 1 2)))
    (jump_iterate_retraction 4 (by norm_num)) (valuative_chart_bound_holds _ _ (jump_iterate_step_bounded 1 4)
        (jump_iterate_property 1)) (exceptional_size_transfer_holds _ _ (jump_iterate_step_bounded 1 4)
        (jump_iterate_property 1))

end ArithmeticCore.Effective.LogCotangent2
