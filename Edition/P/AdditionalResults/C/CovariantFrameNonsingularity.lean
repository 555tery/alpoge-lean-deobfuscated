/- Reading edition
Combines the vanishing result for the upper right transport entry with the covariant frame
criterion to prove nonsingularity for every nonzero vector under the stated hypotheses.
-/

import Mathlib
import P.AdditionalResults.L.LegendreTransportEntryVanishing
import P.AdditionalResults.R.RiccatiPolynomialObstruction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.M

theorem covariant_frame_det_ne_zero : CyclicIsogenyBounds.M.hCubeMul :=
    CyclicIsogenyBounds.M.CovariantFrameCriterion.frame_det_ne_zero_of_transport_entry
    CyclicIsogenyBounds.M.transport_upper_right_eq_zero

end CyclicIsogenyBounds.M
