/- Reading edition
Combines Witt shear laws, filtration continuity, approximate comparison, and identity
frame invariance to establish independence of stage expression valuations from the frame.
-/

import P.NumberFields.S.StageFrameInvarianceReductionPart2
import P.NumberFields.W.WittShearMatrixFramePart2
import P.NumberFields.F.FiltrationExpressionLeftContinuityPart2
import P.NumberFields.A.ApproximateFiltrationEvalInvariancePart2
import P.NumberFields.S.StageReductionToIdentityFramePart2
import P.NumberFields.I.IdentityFrameRenamingInvariancePart2

namespace ArithmeticCore.NumberFields.CMFieldProperties2

theorem stage_frame_invariance : stageFrameInvariance :=
  stage_invariance_of_identity_reduction (stage_reduction_to_identity_frame witt_shear_frame_laws
      (approximate_eval_invariance filtration_eval_left_continuous)) (identity_frame_invariance witt_shear_frame_laws)

end ArithmeticCore.NumberFields.CMFieldProperties2
