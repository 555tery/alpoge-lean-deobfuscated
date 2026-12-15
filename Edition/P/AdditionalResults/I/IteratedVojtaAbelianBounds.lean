/- Reading edition
Combines abelian estimates with growth comparisons to derive bounds involving six, ten and
eleven iterations of the Vojta constant growth function.
-/

import P.AdditionalResults.E.ExplicitIteratedAbelianEstimates
import P.Arithmetic.I.IteratedLogCotangentGrowthBounds
import P.Consequences.G.GenericPointWitnessGrowthTransfer
import P.AdditionalResults.B.BoundedCosetTransferToAbelianCharts
import P.AdditionalResults.B.BoundedCosetsForAbelianDivisionPoints
import P.AdditionalResults.S.SemiabelianCosetRepresentativeBounds

namespace AbelianSetting2

open ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2
    ArithmeticCore.Effective.LogCotangent2

theorem abelian_bound_eleven_jumps : BoundedCosetRepresentatives2 (ArithmeticCore.V.Vojta.jump2^[11] importedVojtaConst) :=
  coset_bound_of_log_form_bound projective_group_model_exists (projModel_group_law_holds chart_cotangent_relations_holds
      bracket_relation_holds global_subtraction_law_holds) closed_locus_and_inclusion_properties _ _
      (jump_iterate_step_bounded 10 11)
    (bounded_log_forms_of_two_lt_iterate 10) log_cotangent_bound_ten_jumps

theorem abelian_bound_ten_jumps : BoundedDivisionCosetRepresentatives (ArithmeticCore.V.Vojta.jump2^[10] importedVojtaConst) :=
  division_coset_bound_of_boundary_free projective_group_model_exists closed_sets_have_homogeneous_cuts
      (projModel_group_law_holds chart_cotangent_relations_holds bracket_relation_holds global_subtraction_law_holds)
      closed_locus_and_inclusion_properties
    finite_relation_families _ log_cotangent_bound_ten_jumps

theorem AbelianGroupModel.sum_bound_six_jumps :
    AbelianGroupModel.BoundedSemiabelianCosetRepresentatives (ArithmeticCore.V.Vojta.jump2^[6] importedVojtaConst)
        (growthValue (ArithmeticCore.V.Vojta.jump2^[6] importedVojtaConst)) :=
  AbelianGroupModel.semiabelian_coset_bound_transfer abelian_charts_exist projective_group_model_exists
      (projModel_group_law_holds chart_cotangent_relations_holds bracket_relation_holds global_subtraction_law_holds)
      closed_locus_and_inclusion_properties
    closed_subgroup_structure AbelianGroupModel.semiabelian_log_form_presentation finite_relation_families _
        _ importedExplicitCosetListBound

end AbelianSetting2

theorem ArithmeticCore.Effective.LogCotangent2.log_cotangent_bound_eleven_jumps :
    ArithmeticResults.LogCotangent2.BoundaryFreeDivisionCosetCover (ArithmeticCore.V.Vojta.jump2^[11]
        ArithmeticCore.EffectiveDiophantineBounds2.importedVojtaConst) :=
  ArithmeticResults.LogCotangent2.generic_witness_growth_transfer _ _ (jump_iterate_step_bounded 10 11) log_cotangent_bound_ten_jumps
