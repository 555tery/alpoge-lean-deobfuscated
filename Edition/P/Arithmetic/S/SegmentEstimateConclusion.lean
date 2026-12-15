/- Reading edition
Instantiates the segment assembly theorem with proved evaluation defect, height, weighted
relation, and Busemann estimates to obtain the combined segment conclusions.
-/

import P.Arithmetic.G.GlobalEvaluationDefectEstimate
import P.Arithmetic.T.TranslatedFiberStepInclusion
import P.Arithmetic.V.ValuativeCertificateFromStepInclusion
import P.Arithmetic.S.ShiftedRelationIntervalBound
import P.Arithmetic.R.RenamingInvarianceOfLocalQuantities
import P.Arithmetic.L.LocalFiltrationValueEstimates
import P.Arithmetic.V.ValuationMatrixJoinMeetBounds
import P.Arithmetic.F.FiltrationIntervalRemovalEstimates
import P.Arithmetic.W.WeightedShiftedRelationDefects
import P.Arithmetic.S.ShiftedRelationRenamingInvariance
import P.Arithmetic.B.BusemannLowerBoundForBoxSums
import P.Arithmetic.S.ScaledBusemannDiscrepancyBound

namespace ArithmeticCore.E.IsAdmissibleZeta

theorem additionLawsExistIff : SegmentOutputs :=
  iterated_reduction_of_segment_bounds weighted_total_local_defect_le translated_fiber_step_inclusion
      valuative_certificate_of_step_inclusion interval_bound_of_local_and_global local_quantities_rename_invariant
    local_value_and_height_bounds indicator_value_and_box_bound valuation_matrix_bounds interval_removal_bounds2
        weighted_shifted_relation_bounds weighted_shifted_relation_rename prime_busemann_box_sum_lower
    scaled_busemann_discrepancy_le

end ArithmeticCore.E.IsAdmissibleZeta
