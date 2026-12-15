/- Reading edition
Bundles the index weight inequality, finiteness and logarithmic summability of join
defects, and local comparison conditions for joins and meets of generated submodules.
-/

import P.NumberFields.L.LocalJoinAndMeetDefectConditionPart2
import P.NumberFields.J.JoinDefectAndIntervalRemovalStatementsPart2

namespace ArithmeticCore.NumberFields.BoxEstimates.Box

def GeneratedSubmoduleDefectConditions : Prop := JoinMeetEstimates.IndexWeightJoinMeetBound ∧
    JoinMeetEstimates.WeightedJoinDefectSummability ∧ JoinMeetReductionDistanceBounds

end ArithmeticCore.NumberFields.BoxEstimates.Box
