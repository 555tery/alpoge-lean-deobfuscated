/- Reading edition
Combines the Faltings step chain and base packages to bound the fourth jump iterate,
records uniform and off-coset statements for later iterates, and assembles existence of
addition laws.
-/

import P.Arithmetic.J.JumpIterateStepBounds
import P.AdditionalResults.A.AbelianCosetEstimateAssembly
import P.Consequences.B.BoundedAlgebraicityAndDerivations
import P.Consequences.P.PolynomialWitnessGrowthAssembly
import P.Consequences.I.InfiniteZeroLociAndDifferentialRelations
import P.Consequences.S.SpecializationAndEvaluationIdentities
import P.Consequences.L.LogFormSetupAndExtendedEquations
import P.Consequences.I.IteratedGrowthAndCoefficientHeights
import P.Consequences.H.HomogeneousAdditionLawIdentities
import P.AdditionalResults.A.AbelianPresentationHeightReduction

namespace ArithmeticCore.Effective.LogCotangent2

open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2

theorem faltings_bound_fourth_iterate : CosetOrHeightBound2 (ArithmeticCore.V.Vojta.jump2^[4] importedVojtaConst) :=
  specialization_result_of_inputs (differential_relations_result (derivation_field_of_no_exact_forms
      exact_log_form_combination_vanishes) log_form_combination_descent specialisation_diff_stabilizer) _ _ _
      (jump_iterate_step_bounded 2 3)
    (jump_iterate_step_bounded 3 4) (jump_iterate_property 2) (bounded_algebraicity_result _ _
        (jump_iterate_step_bounded 2 3).1 (jump_iterate_property 2) (bounded_generic_lift_reduction _ _
        (jump_iterate_step_bounded 2 3) (jump_iterate_property 2)))
    (result_of_polynomial_witnesses _ _ (jump_iterate_step_bounded 1 2) (jump_iterate_property 1))

theorem importedExplicitUniformCosetsBound : importedCosetsUniform (ArithmeticCore.V.Vojta.jump2^[4] importedVojtaConst)
    (growthValue (ArithmeticCore.V.Vojta.jump2^[4] importedVojtaConst)) :=
  extended_equations_result _ faltings_bound_fourth_iterate

end ArithmeticCore.Effective.LogCotangent2

namespace AbelianSetting2

open ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2
    ArithmeticCore.Effective.LogCotangent2

theorem importedExplicitOffCosetsBound : importedOffCosetsWith (ArithmeticCore.V.Vojta.jump2^[5] importedVojtaConst)
    (growthValue (ArithmeticCore.V.Vojta.jump2^[5] importedVojtaConst)) :=
  height_bound_of_presentation projective_group_model_exists (projModel_group_law_holds chart_cotangent_relations_holds
      bracket_relation_holds global_subtraction_law_holds) _ _ (jump_iterate_step_bounded 4 5)
    (addition_law_result_of_identities _ _ (jump_iterate_step_bounded 1 4) (height_estimate_of_step_bound _ _
        (base_step_bounded 1))) faltings_bound_fourth_iterate

theorem importedAdditionLawsExistProof : importedAdditionLawsExist :=
  height_estimate_of_cut_and_presentation projective_group_model_exists closed_sets_have_homogeneous_cuts
      (projModel_group_law_holds chart_cotangent_relations_holds bracket_relation_holds global_subtraction_law_holds)

end AbelianSetting2
