/- Reading edition
Derives a pair of auxiliary conclusions from the valuation criterion for integrality after
clearing powers of a positive integer and its number field companion.
-/

import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements
import P.Hypersurfaces.N.NumberFieldIntegralityCriteria
set_option autoImplicit false

namespace SmoothHypersurfaces2
theorem consequences_of_valuation_integrality : ValuationIntegralityCriteria → TraceDualDenominatorBounds := fun _ _ _ _ _ h => ⟨NumberFieldIntegrality.one2 h, fun N _ k => NumberFieldIntegrality.is_integral_finrank_mul_nat_mul h N k⟩
end SmoothHypersurfaces2
