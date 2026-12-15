/- Reading edition
Defines a relative height inequality involving the logarithmic radical and both field
discriminants, with explicit tower bounds depending on relative degree and precision.
-/

import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants
import P.AdditionalResults.E.ExplicitAbcTowerBounds

namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField Module StatementData

def sourceRelativeAt (r n C E : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],
  finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical2 x + Real.log |(discr F : ℝ)| / finrank ℚ F) +
      C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)

def ExplicitRelativeHeightInequality : Prop := ∀ r n : ℕ, sourceRelativeAt r n (expTower 3 ((r + 3).factorial ^ (80 *
    (r + 1)) * (n + 2) ^ (r + 1)))
  (expTower 2 ((r + 3).factorial ^ (80 * (r + 1)) * (n + 2) ^ (r + 1)))

end ArithmeticCore.UniformExplicitBoundsForm
