/- Reading edition
Combines the assembly lemmas with the established per-prime estimates and log-norm formula
to obtain the powered relative height bound and the three triangle-type bounds for
relative heights away from a prime.
-/

import P.NumberFields.M.MeasuredSystemEstimateAssemblyPart2
import P.NumberFields.F.FrobeniusLiftIntersectionPart2
import P.NumberFields.J.JoinDefectSummabilityPart2
import P.NumberFields.W.WeightedJoinDefectSumAwayFromPrimePart2
import P.NumberFields.R.RelativeMeasureAndLocalValuationBoundPart2
import P.NumberFields.R.RelativeHeightSupEstimatePart2
import P.NumberFields.R.RelativeHeightInfEstimatePart2
import P.NumberFields.R.RelativeHeightLowerEstimatePart2
import P.NumberFields.L.LogNormPrimeExpansionPart2
import P.NumberFields.P.PoweredBoundAssemblyProofPart2
import P.NumberFields.T.TriangleBoundAssemblyProofPart2

namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open ArithmeticCore.NumberFields.BoxEstimates

theorem strict_measured_system_holds : RelativeHeightAwayBounds :=
  powered_bound_of_assembly assemble_powered_bound rel_height_le_val_mul algebra_norm_bound

theorem rel_height_triangle_bounds : RelativeHeightAwayJoinMeetBounds :=
  triangle_of_assembly assemble_triangle lift_inf_compat summable_log_mul_local_join_defect away_bound_of_summable
      rel_height_sup_of_summable rel_height_inf_of_summable rel_height_lower_of_summable algebra_norm_bound

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
