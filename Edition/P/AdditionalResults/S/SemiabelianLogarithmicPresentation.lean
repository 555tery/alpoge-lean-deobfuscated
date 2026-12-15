/- Reading edition
Combines extension models, cotangent relations, group laws, and chart realizations to
obtain a logarithmic presentation and derive semiabelian height and finite coset results.
-/

import P.Arithmetic.L.LogCotangentExcessComplexityBounds
import P.AdditionalResults.A.AbelianCosetEstimateAssembly
import P.Consequences.T.TorusExtensionModelReduction
import P.Consequences.T.TransportProjectiveGroupLaw
import P.Consequences.S.SplitTorusLogarithmicForms
import P.AdditionalResults.S.SemiabelianExtensionFunctorConstruction
import P.AdditionalResults.P.ProjectiveChartCoverAssembly
import P.AdditionalResults.C.ChartReductionAssembly
import P.AdditionalResults.S.SemiabelianBoundaryHeightTransfer
import P.AdditionalResults.C.ConditionalStatementAssembly
import P.AdditionalResults.T.TorusExtensionProductConstruction

namespace AbelianSetting2.AbelianGroupModel

open ArithmeticResults.LogCotangent2

theorem semiabelian_log_form_presentation : LogFormPresentation :=
  target_of_chart_inputs (extension_model_of_abelian_charts abelian_charts_exist)
      (extension_model_of_infinitesimal_forms chart_cotangent_relations_holds)
    (derive_imported_group_law chart_cotangent_relations_holds bracket_relation_holds global_subtraction_law_holds) chart_structure_holds

theorem abelian_estimate_of_off_cosets : AbelianGroupModel.HeightBoundOffInfiniteCosets :=
    abelian_height_bound_of_log_bound semiabelian_log_form_presentation
    ArithmeticCore.Effective.LogCotangent2.offCosetsWithIff

theorem abelian_coset_estimate_of_inputs : AbelianGroupModel.LogFiniteCosetDecomposition :=
    abelian_finite_coset_transfer semiabelian_log_form_presentation
    ArithmeticCore.Effective.LogCotangent2.abelian_coset_estimate_of_inputs

end AbelianSetting2.AbelianGroupModel
