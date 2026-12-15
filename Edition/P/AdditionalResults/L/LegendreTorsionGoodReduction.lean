/- Reading edition
Applies the torsion valuation bound to establish coordinate integrality and unit
properties for y-coordinates and differences of x-coordinates under good reduction
hypotheses.
-/

import Mathlib
import P.AdditionalResults.L.LegendreTorsionValuationEstimate
import P.AdditionalResults.L.LegendreUnitCriteriaFromTorsionBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.C

theorem torsion_coordinates_integral2 : CyclicIsogenyBounds.C.torsionCoordinatesIntegral := CyclicIsogenyBounds.C.Comparison5.torsion_integral_of_val_bound CyclicIsogenyBounds.C.torsion_x_valuation_bound
theorem torsion_y_unit_of_double_ne_zero : CyclicIsogenyBounds.C.torsionYUnitAwayFromTwoTorsion := CyclicIsogenyBounds.C.Comparison5.torsion_y_unit_of_val_bound CyclicIsogenyBounds.C.torsion_x_valuation_bound
theorem torsion_x_sub_unit_of_ne_pm : CyclicIsogenyBounds.C.torsionXDifferenceUnit := CyclicIsogenyBounds.C.Comparison5.torsion_x_sub_unit_of_val_bound CyclicIsogenyBounds.C.torsion_x_valuation_bound

end CyclicIsogenyBounds.C
