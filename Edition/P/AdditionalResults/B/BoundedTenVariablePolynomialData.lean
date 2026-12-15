/- Reading edition
Combines two auxiliary results to obtain ten-variable polynomial data satisfying the
prescribed relations and size bounds at a controlled scale.
-/

import Mathlib
import P.AdditionalResults.S.ShearCoordinateChangeLemmas
import P.AdditionalResults.G.GenericCoordinateDescent

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.E

theorem exists_bounded_polynomial_data : CyclicIsogenyBounds.E.EuclideanPlane := CyclicIsogenyBounds.E.exists_generic_coordinates CyclicIsogenyBounds.E.leading_in_var_after_shear CyclicIsogenyBounds.E.noetherian_points

end CyclicIsogenyBounds.E
