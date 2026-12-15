/- Reading edition
Specializes a Busemann lower bound for box sums with an error equal to the centered test
norm times the square root of twice the Gram gap.
-/

import P.NumberFields.L.LiftedConvolutionEstimateConditionsPart3
import P.Arithmetic.B.BusemannLowerBoundForBoxSumsPart2

noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates

theorem busemann_box_sum_lower_bound2 : BusemannBoxSumLowerBound2 := fun A q x Θ T =>
    ArithmeticCore.E.IsAdmissibleZeta.b_add_lower_bound (A.bracket2 q) x Θ T

end ArithmeticCore.NumberFields.BoxEstimates
