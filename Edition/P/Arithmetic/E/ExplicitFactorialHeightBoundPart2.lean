/- Reading edition
States an explicit doubly exponential bound in terms of (d+3)!¹⁶⁰(n+2)² over relative
fields and specialises it to the rational base field using that ℚ has trivial
discriminant.
-/

import P.AdditionalResults.T.TripleExponentialSharpInequalityPart2
import P.Arithmetic.R.RelativeRadicalHeightInequality

namespace ArithmeticCore.FixedDegree2
open StatementData NumberField

def sourceAbcRelativeFixedDegree : Prop := ∀ r n : ℕ,
  UniformExplicitBoundsForm.sourceRelativeAt r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def SharpInequalityFixedDegree2 : Prop := ∀ d n : ℕ, SharpInequalityAt2 d (1 / (n + 1)) (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)

theorem absolute_degree_abc_of_relative_degree_abc (h : sourceAbcRelativeFixedDegree) : SharpInequalityFixedDegree2 := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [discr_rat] using this

end ArithmeticCore.FixedDegree2
