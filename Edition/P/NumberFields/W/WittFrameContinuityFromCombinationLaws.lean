/- Reading edition
Combines Teichmüller expansions modulo prime powers with auxiliary estimates to derive
frame continuity from the combination laws under the stated parameter condition.
-/

import P.NumberFields.F.FrameContinuityFromRowReductions
import P.NumberFields.T.TeichmullerExpansionModuloPrimePowers
import P.NumberFields.E.ExpandedWittFrameAveraging
import P.NumberFields.A.AuxiliaryWittRowContinuity
import P.NumberFields.S.SingleRowContinuityByDigitAveraging
import P.NumberFields.W.WeightedFrameDistanceFromSingleRows

namespace ArithmeticCore.NumberFields
open AuxiliaryEstimates AuxiliaryEstimates.Frames2

theorem frame_continuity_of_combination : FrameContinuityOfCombinationLaws :=
  frame_continuity_of_row_estimates exists_teichmuller_expansion_mod_pow expanded_frame_averaging
      auxiliary_witt_row_distance_bound single_row_bound_of_averaging frame_distance_of_single_row

end ArithmeticCore.NumberFields
