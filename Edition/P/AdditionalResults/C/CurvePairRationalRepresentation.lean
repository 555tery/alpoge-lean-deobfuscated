/- Reading edition
Instantiates the statement that two curve polynomials of degree m admit polynomials P and
Q of degree at most 3m² expressing the twisted block as P/Q at admissible points.
-/

import Mathlib
import P.AdditionalResults.A.ArithmeticAndBivariateIngredientStatements
import P.AdditionalResults.B.BivariateDegreeAndResultantBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

namespace C

theorem twisted_block_rational_rep : TwoEmbeddingInterpolation.Resultant3.exists_rational_fiber_discrepancy := by
  intro L _ m O₁ O₂ h1 h2
  exact TwoEmbeddingInterpolation.exists_rational_fiber_discrepancy h1 h2

end C

end TwoEmbeddingInterpolation
