/- Reading edition
Combines Teichmüller expansions modulo prime powers with auxiliary estimates to derive
frame continuity from the combination laws under the stated parameter condition.
-/

import P.NumberFields.F.FrameContinuityFromRowReductionsPart2
import P.NumberFields.T.TeichmullerExpansionModuloPrimePowersPart2
import P.NumberFields.E.ExpandedWittFrameAveragingPart2
import P.NumberFields.A.AuxiliaryWittRowContinuityPart2
import P.NumberFields.S.SingleRowContinuityByDigitAveragingPart2
import P.NumberFields.W.WeightedFrameDistanceFromSingleRowsPart2

namespace ArithmeticCore.NumberFields
open AuxiliaryEstimates AuxiliaryEstimates.Frames2

theorem frame_continuity_of_combination : FrameContinuityOfCombinationLaws :=
  frame_continuity_of_row_estimates exists_teichmuller_expansion_mod_pow expanded_frame_averaging
      auxiliary_witt_row_distance_bound single_row_bound_of_averaging frame_distance_of_single_row

end ArithmeticCore.NumberFields
