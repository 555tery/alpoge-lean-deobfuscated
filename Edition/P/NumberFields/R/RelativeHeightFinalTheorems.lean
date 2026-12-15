/- Reading edition
Combines the assembly lemmas with the established per-prime estimates and log-norm formula
to obtain the powered relative height bound and the three triangle-type bounds for
relative heights away from a prime.
-/

import P.NumberFields.M.MeasuredSystemEstimateAssembly
import P.NumberFields.F.FrobeniusLiftIntersection
import P.NumberFields.J.JoinDefectSummability
import P.NumberFields.W.WeightedJoinDefectSumAwayFromPrime
import P.NumberFields.R.RelativeMeasureAndLocalValuationBound
import P.NumberFields.R.RelativeHeightSupEstimate
import P.NumberFields.R.RelativeHeightInfEstimate
import P.NumberFields.R.RelativeHeightLowerEstimate
import P.NumberFields.L.LogNormPrimeExpansion
import P.NumberFields.P.PoweredBoundAssemblyProof
import P.NumberFields.T.TriangleBoundAssemblyProof

namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open ArithmeticCore.NumberFields.BoxEstimates

theorem strict_measured_system_holds : RelativeHeightAwayBounds :=
  powered_bound_of_assembly assemble_powered_bound rel_height_le_val_mul algebra_norm_bound

theorem rel_height_triangle_bounds : RelativeHeightAwayJoinMeetBounds :=
  triangle_of_assembly assemble_triangle lift_inf_compat summable_log_mul_local_join_defect away_bound_of_summable
      rel_height_sup_of_summable rel_height_inf_of_summable rel_height_lower_of_summable algebra_norm_bound

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
