/- Reading edition
Applies the local Busemann box sum inequality to obtain a lower bound involving the
centered Gram pairing and a correction controlled by the Busemann Gram gap.
-/

import P.NumberFields.L.LiftedConvolutionEstimateConditionsPart2
import P.Arithmetic.B.BusemannLowerBoundForBoxSums

noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates

theorem busemann_box_sum_lower_bound2 : BusemannBoxSumLowerBound2 := fun A q x Θ T =>
    ArithmeticCore.E.IsAdmissibleZeta.b_add_lower_bound (A.bracket2 q) x Θ T

end ArithmeticCore.NumberFields.BoxEstimates
