/- Reading edition
Uses algebraicity of Legendre torsion coordinates to bound the normalized logarithmic
height of the tuple containing the Legendre parameter, cubic coefficients and roots.
-/

import Mathlib
import P.AdditionalResults.C.CubicRootDataHeightBounds
import P.AdditionalResults.L.LegendreTorsionCoordinateAlgebraicity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod

theorem legendre_root_tuple_height_bound : CyclicIsogenyBounds.PeriodMethod.IsogenyHeightAssembly.CubicRootDataHeightBound :=
    cubic_root_data_height_bound legendre_torsion_coords_algebraic

end CyclicIsogenyBounds.PeriodMethod
