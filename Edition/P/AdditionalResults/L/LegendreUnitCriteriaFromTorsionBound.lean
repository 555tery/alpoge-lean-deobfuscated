/- Reading edition
Combines the proved doubling and addition formulas with conditional valuation criteria to
reduce three good reduction statements to the torsion x-coordinate bound.
-/

import Mathlib
import P.AdditionalResults.L.LegendreTorsionValuationUnitCriteria
import P.AdditionalResults.L.LegendrePointCoordinateIdentities

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.C.Comparison5

theorem torsion_integral_of_val_bound (h3 : torsionXValuationBound) : torsionCoordinatesIntegral := coordinates_integral_of_x_bound h3

theorem torsion_y_unit_of_val_bound (h3 : torsionXValuationBound) : torsionYUnitAwayFromTwoTorsion := y_unit_of_x_bound_and_doubling h3 legendre_doubling_formula

theorem torsion_x_sub_unit_of_val_bound (h3 : torsionXValuationBound) : torsionXDifferenceUnit := x_sub_unit_of_bound_and_identities h3 legendre_doubling_formula legendre_add_sub_identities

end CyclicIsogenyBounds.C.Comparison5
