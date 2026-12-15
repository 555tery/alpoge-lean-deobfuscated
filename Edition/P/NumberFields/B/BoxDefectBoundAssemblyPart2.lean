/- Reading edition
Combines the weighted prime sum estimate with the reduction estimates for squared distance
and Gram values to establish the box defect bound.
-/

import P.NumberFields.I.IntegerStepBoxDefectConditionsPart2

namespace ArithmeticCore.NumberFields.BoxEstimates.Box

theorem box_defect_bound_of_sum_and_reduction (sum : MapVectorSumBound) (red : ReductionDistanceGramBounds) : BoxDefectLowerBound :=
  fun A y z R hR hFinFamily hPartition hy hz => ⟨sum A y z R hR hFinFamily hPartition hy hz, (red A y z R hR hFinFamily hPartition hy hz).1,
    (red A y z R hR hFinFamily hPartition hy hz).2⟩

end ArithmeticCore.NumberFields.BoxEstimates.Box
