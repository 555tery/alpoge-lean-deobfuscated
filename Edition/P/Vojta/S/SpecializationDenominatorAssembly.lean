/- Reading edition
Combines extension, local realization, and polynomial height estimates with auxiliary
arithmetic results to establish the specialization denominator statement.
-/

import P.Vojta.G.GermMatrixTransferAssembly
import P.Vojta.G.GermDimensionFromCoordinateCoverage
import P.Vojta.S.SpecializedCoordinateRowIndependence
import P.Vojta.S.SurjectiveGermDerivationBasis
import P.Vojta.G.GermDerivativeSpecialization
import P.Vojta.G.GermPolynomialEvaluationCompatibility
import P.Vojta.R.RationalPairHeightBudget
import P.Vojta.S.SpecializationLevelReadiness
import P.Vojta.G.GermLiftingWithEmptyJacobian
import P.Vojta.R.RationalDerivativeMatrixDescent
import P.Vojta.S.ShortRelationsFromGermSpecialization
import P.Vojta.S.SelectedRowMatrixBoundTransfer
import P.Vojta.R.RationalMatrixReindexingTransfer
import P.Vojta.M.MatrixBoundMonotonicity
import P.Vojta.D.DepthControlledLogarithmicBudget

namespace ArithmeticCore.V.AtlasAssembly
open GermBounds.MatrixTransfer

theorem assemble_specialization_denominator : SpecializationDenominatorAssembly :=
  assemble_germ_matrix_transfer germ_dimension_le_sq_of_coverage coordinate_rows_linearIndependent
      derivation_basis_of_surjective derivative_matrix_extension germ_aeval_mem_and_map pair_height_budget
      specialization_ready_of_admissible
    assemble_germ_lift specialized_derivative_matrix_descent short_relation_of_specialization
        selected_row_bound_of_sum_estimate reindex3 point_matrix_bound_mono log_size_budget_of_depth_bound

end ArithmeticCore.V.AtlasAssembly
