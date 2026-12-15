/- Reading edition
Combines three auxiliary estimates with a further reduction to obtain a valuation bound
for a factorial-scaled Taylor remainder under the stated coordinate hypotheses.
-/

import Mathlib
import P.AdditionalResults.T.TaylorRemainderValuationBound
import P.AdditionalResults.D.DualDerivationsAndEliminationBounds
import P.AdditionalResults.E.EliminationChainAssembly
import P.AdditionalResults.C.CoefficientFiltrationAndShear

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.M

theorem taylor_remainder_valuation_bound : CyclicIsogenyBounds.M.keyEstimate :=
  CyclicIsogenyBounds.M.TaylorTransportBounds.remainder_bound_of_filtration_bounds
      CyclicIsogenyBounds.E.coordinate_derivative_numerator_bound CyclicIsogenyBounds.E.dual_derivation_filtration_shift
      CyclicIsogenyBounds.E.filtration_valuation_bound CyclicIsogenyBounds.M.decomposition_coeffs_in_filtration_one

end CyclicIsogenyBounds.M
