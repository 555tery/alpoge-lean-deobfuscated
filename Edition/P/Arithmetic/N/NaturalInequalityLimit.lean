/- Reading edition
Derives a limiting property for a natural-number sequence satisfying the inequality at
every reciprocal level 1/(n+1), and applies it to the imported integer constant.
-/

import P.Arithmetic.E.ExplicitTowerConstantsPrimitiveRecursive
import P.Consequences.A.ArithmeticBoundsFromNaturalInequality
import P.Consequences.F.FactorialExponentialGrowthCutoff
import P.Consequences.E.ExplicitDivisorCountPowerBound
import P.Consequences.L.LargeSimpleFibonacciPrimeDivisors

namespace ArithmeticCore.Effective.NaturalLimit

open StatementData ArithmeticResults.EffectiveArithmeticCorollaries

theorem limit_of_natural_inequalities {K : ℕ → ℕ} (hK : ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    EffectiveArithmeticBounds K :=
  effective_bounds_of_natural_abc factorial_growth_bound fibonacci_simple_prime_reduction divisor_count_power_bound3 hK

theorem limit_imported_constant : EffectiveArithmeticBounds ExplicitConstantsForm2.importedIntegerConstant :=
  limit_of_natural_inequalities ExplicitConstantsForm2.natural_inequality_holds

end ArithmeticCore.Effective.NaturalLimit
