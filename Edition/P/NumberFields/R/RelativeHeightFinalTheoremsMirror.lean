/- Reading edition
A duplicate final module that instantiates the assembly lemmas with proven per-prime
estimates, yielding the powered relative height bound and the triangle-type bounds with
join defects away from q.
-/

import P.NumberFields.T.TriangleBoundAssemblyInterfaces
import P.NumberFields.R.RelativeHeightTriangleCombined

namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open ArithmeticCore.NumberFields.BoxEstimates

theorem strict_measured_system_holds : RelativeHeightAwayBounds :=
  powered_bound_of_assembly assemble_powered_bound rel_height_le_val_mul algebra_norm_bound

theorem rel_height_triangle_bounds : RelativeHeightAwayJoinMeetBounds :=
  triangle_of_assembly assemble_triangle lift_inf_compat summable_log_mul_local_join_defect away_bound_of_summable
      rel_height_sup_of_summable rel_height_inf_of_summable rel_height_lower_of_summable
      algebra_norm_bound

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
