/- Reading edition
States the number-field height inequality with additive constant given by a three-level
power tower of base two and exponent depending on the degree and n, at ε = 1/(n + 1).
-/

import P.AdditionalResults.T.TowerBoundAbcStatementsPart2
import P.AdditionalResults.U.UniformNumberFieldAbcStatementsPart3

section

namespace StatementData

def SharpInequalityAllDegrees2 : Prop := ∀ d n : ℕ,
  SharpInequalityAt2 d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

end StatementData
