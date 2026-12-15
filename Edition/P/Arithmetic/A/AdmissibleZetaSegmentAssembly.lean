/- Reading edition
Combines previously established arithmetic, symmetry and geometric estimates through the
segment reduction theorem to obtain the full collection of segment outputs.
-/

import P.Arithmetic.E.EvaluationDefectDegreeBound
import P.Arithmetic.T.TranslatedFiberStepInclusionPart2
import P.Arithmetic.L.LocalShiftedFiberComparison
import P.Arithmetic.S.ShiftedRelationIntervalSelection
import P.Arithmetic.L.LocalArithmeticRenamingInvariance
import P.Arithmetic.L.LocalFiltrationValueBounds
import P.Arithmetic.C.ConstrainedValueJoinMeetBound
import P.Arithmetic.F.FiltrationIntervalRemoval
import P.Arithmetic.W.WeightedShiftedRelationBoundsPart3
import P.Arithmetic.S.ShiftedRelationRenamingInvariancePart2
import P.Arithmetic.B.BusemannLowerBoundForBoxSumsPart2
import P.Arithmetic.S.ScaledBusemannDiscrepancyBoundPart2

namespace ArithmeticCore.E.IsAdmissibleZeta

theorem additionLawsExistIff : AdmissibleZetaLaws :=
  iterated_reduction_of_segment_bounds weighted_total_local_defect_le translated_fiber_step_inclusion
      valuative_certificate_of_step_inclusion interval_bound_of_local_and_global
      local_quantities_rename_invariant
    local_value_and_height_bounds indicator_value_and_box_bound valuation_matrix_bounds interval_removal_bounds2
        weighted_shifted_relation_bounds weighted_shifted_relation_rename
        prime_busemann_box_sum_lower
    scaled_busemann_discrepancy_le

end ArithmeticCore.E.IsAdmissibleZeta
