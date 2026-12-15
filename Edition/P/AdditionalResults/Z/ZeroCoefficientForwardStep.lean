/- Reading edition
Applies the rational auxiliary polynomial existence theorem to obtain the forward step
with bound δ¹⁴ when the first block has zero decomposition coefficients.
-/

import Mathlib
import P.AdditionalResults.R.RationalAuxiliaryPolynomialByDivision
import P.AdditionalResults.A.AuxiliaryPolynomialForwardStep

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.M

theorem main_M : CyclicIsogenyBounds.M.hwLe := CyclicIsogenyBounds.M.forward_step_of_auxiliary_polynomial CyclicIsogenyBounds.E.rational_auxiliary_polynomial_holds

end CyclicIsogenyBounds.M
