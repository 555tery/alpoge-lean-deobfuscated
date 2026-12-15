/- Reading edition
Applies additivity of the frame model map to show that subgroup polynomial coefficients
belong to the splitting field of the two-torsion polynomial.
-/

import Mathlib
import P.AdditionalResults.L.LegendreFrameCoordinateEquivalence
import P.AdditionalResults.G.GaloisDescentForSubgroupPolynomials

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.F

theorem subgroup_polynomial_descent : CyclicIsogenyBounds.F.SubgroupPolynomialDescent :=
  CyclicIsogenyBounds.F.SubgroupDescent.subgroup_descent_of_frame_additivity (fun K _ _ W _ fr =>
      (CyclicIsogenyBounds.C.frame_model_additive_bijection K W fr).2.1)

end CyclicIsogenyBounds.F
