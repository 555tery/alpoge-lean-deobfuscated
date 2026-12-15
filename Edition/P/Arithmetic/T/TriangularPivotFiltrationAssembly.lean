/- Reading edition
Combines diagonal, quotient, monomial and auxiliary estimates to establish the triangular
pivot filtration bound for Witt vectors.
-/

import P.Arithmetic.T.TriangularDiagonalAndClearedWittBounds
import P.Arithmetic.T.TriangularWittDiagonalExponentBound
import P.Arithmetic.C.ClearedWittQuotientCoefficientSpan
import P.Arithmetic.W.WittMonomialDenominatorClearing
import P.Arithmetic.T.TriangularMonomialBoundReduction

namespace ArithmeticCore.FixedDegree2

theorem combined_bound_of_components (diagonal : TriangularDiagonalExponentBound) (quotient : ClearedWittQuotientCoeffBound)
    (monomial : ClearedMonomialBoundReduction) (diagonalStep : TriangularMonomialBoundReduction) : TriangularPivotFiltration :=
  diagonalStep diagonal (monomial quotient)

theorem combined_bound : TriangularPivotFiltration :=
  combined_bound_of_components diagonal_weight_bound cleared_witt_quotient_coeff_bound cleared_monomial_bound_reduction triangular_monomial_bound_reduction

end ArithmeticCore.FixedDegree2
