/- Reading edition
Applies the absolute value estimates for diagonal restrictions to establish the required
nonarchimedean and positive integer lower bounds.
-/

import P.Hypersurfaces.A.AbsoluteValueBoundsFromDiagonalRelations

set_option autoImplicit false

namespace SmoothHypersurfaces2.Vojta

theorem diagonal_absolute_value_bounds : WordPolynomialBounds → DiagonalAbsoluteValueBounds := fun _ ι κ L _ _ _ b c y h h' w hc hy => DiagonalAbsoluteValueEstimates.sound ι κ L b c y h h' w hc hy

end SmoothHypersurfaces2.Vojta
