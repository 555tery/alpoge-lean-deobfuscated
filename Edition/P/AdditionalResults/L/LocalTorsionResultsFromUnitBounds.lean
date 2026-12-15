/- Reading edition
Combines torsion coordinate integrality and unit estimates to establish the localized
point multiplication formulas and the derivation properties of the torsion relation.
-/

import Mathlib
import P.AdditionalResults.L.LegendreTorsionGoodReduction
import P.AdditionalResults.L.LocalizedLegendreMultiplesAndDerivation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.L

theorem local_torsion_coordinates : CyclicIsogenyBounds.L.LocalTorsionCoordinates :=
    CyclicIsogenyBounds.L.local_torsion_coords_of_estimates CyclicIsogenyBounds.C.torsion_coordinates_integral2
    CyclicIsogenyBounds.C.torsion_y_unit_of_double_ne_zero CyclicIsogenyBounds.C.torsion_x_sub_unit_of_ne_pm
theorem torsion_relation_derivation : CyclicIsogenyBounds.L.TorsionRelationDerivation :=
    CyclicIsogenyBounds.L.torsion_derivation_of_unit_bounds CyclicIsogenyBounds.C.torsion_y_unit_of_double_ne_zero
    CyclicIsogenyBounds.C.torsion_x_sub_unit_of_ne_pm

end CyclicIsogenyBounds.L
