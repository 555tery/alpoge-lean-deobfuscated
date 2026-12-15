/- Reading edition
Combines weighted span laws with two auxiliary hypotheses to derive intermediate
reductions and assemble the resulting weighted span implication.
-/

import P.Arithmetic.R.RescalingFiltrationBoundAssembly
import P.Arithmetic.W.WittRescalingTransitionEstimates
import P.Arithmetic.W.WeightedWittRescalingCongruences
import P.Arithmetic.W.WittPoleBoundsViaQuadraticRemainders
import P.Arithmetic.W.WittUnitInverseCoefficientBound
import P.Arithmetic.W.WeightedWittPerturbationEstimates
import P.Arithmetic.R.RescaledWittCoefficientSpanEstimate

namespace ArithmeticCore.FixedDegree2

theorem split_component : RescaledChartAssembly := fun span sub lin =>
  combine_split_span_bounds span
    (assemble_linear_change_estimates span lin (weighted_rescaling_of_substitution sub)
        (pole_filtered_coefficient_estimate span sub (witt_unit_inverse_bound span sub)))
    (shifted_coefficient_estimate span sub) (zero_coeff_span_estimate span sub)

end ArithmeticCore.FixedDegree2
