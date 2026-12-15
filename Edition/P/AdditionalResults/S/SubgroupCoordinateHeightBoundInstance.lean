/- Reading edition
Instantiates the coordinate height bound for finite subgroups of the Legendre curve over
number fields by combining the torsion abscissa valuation bound with the complex norm
bound.
-/

import Mathlib
import P.AdditionalResults.L.LegendreTorsionValuationEstimate
import P.AdditionalResults.C.ComplexLegendreTorsionEstimate
import P.AdditionalResults.T.TorsionHeightBoundAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.V

theorem subgroup_coordinate_height_bound_proof : CyclicIsogenyBounds.V.SubgroupCoordinateHeightBound :=
    CyclicIsogenyBounds.V.HeightBoundAssembly3.coordinate_height_of_torsion_bounds
    CyclicIsogenyBounds.C.torsion_x_valuation_bound CyclicIsogenyBounds.C.torsion_x_complex_norm_bound

end CyclicIsogenyBounds.V
