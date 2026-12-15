/- Reading edition
Combines parameter selection, analytic estimates and directional vanishing to construct a
nonzero integer polynomial of bounded coordinate degrees with high mixed vanishing at half
periods.
-/

import Mathlib
import P.AdditionalResults.P.PeriodEstimatesForAuxiliaryPolynomials
import P.AdditionalResults.A.AuxiliaryInterpolationParameterBounds
import P.AdditionalResults.C.CommutingDerivationsAndMixedVanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod

theorem exists_auxiliary_polynomial : CyclicIsogenyBounds.PeriodMethod.analyticDimensionBound :=
  CyclicIsogenyBounds.PeriodMethod.A.analytic_bound_of_auxiliary_estimates
      CyclicIsogenyBounds.PeriodMethod.exists_odd_interpolation_parameter transcendence_derivations
      auxiliary_polydisc_decay directional_value_decay directional_value_zero_of_small
      CyclicIsogenyBounds.PeriodMethod.mixed_vanishing_of_directional

end CyclicIsogenyBounds.PeriodMethod
