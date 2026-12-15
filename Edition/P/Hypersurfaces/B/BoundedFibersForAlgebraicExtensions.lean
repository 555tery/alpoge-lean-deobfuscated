/- Reading edition
Establishes the bounded fibers property for finite tuples in algebraic extensions of
characteristic zero fields generated over ℚ by finitely many elements.
-/

import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements
import P.Hypersurfaces.B.BoundedDegreeSpecializationLifts
set_option autoImplicit false

namespace SmoothHypersurfaces2
theorem bounded_specialization_lifts : BoundedDegreeSpecializationLifts := fun K L ι κ _ _ _ _ _ _ _ _ x T top => BoundedSpecializationLifts.exists_bounded_number_field_lift K L ι κ x T top
end SmoothHypersurfaces2
