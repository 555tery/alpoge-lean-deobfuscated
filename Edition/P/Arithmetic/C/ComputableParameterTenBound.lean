/- Reading edition
Combines radical and multiplicity estimates to establish the parameter-ten bound using
K(63) and proves that the function producing its constant is computable.
-/

module
public import P.Arithmetic.N.NonWieferichFibonacciPrimeCount
public import P.Consequences.R.RadicalPowerDivisibilityBound
public import P.Arithmetic.F.FibonacciCongruencesViaQuadraticRoots
public import P.Arithmetic.E.EulerCriterionForFiveModuloPrimes
public import P.Arithmetic.A.AdjustedFibonacciIndexDivisibility
public import P.Arithmetic.F.FibonacciMultipleIndexCongruence
public import P.Arithmetic.P.PersistenceOfSimpleFibonacciDivisors
public import P.Arithmetic.P.PrimitiveFibonacciPrimeSquareExclusion
public import P.Arithmetic.F.FibonacciNonprimitiveFactorBound
public import P.Arithmetic.R.ReciprocalPrimeFactorSumBounds
public import P.Arithmetic.F.FibonacciGoldenRatioGrowth
public import P.Arithmetic.R.RadicalExponentBoundViaPowerfulPart
public import P.Arithmetic.F.FibonacciPrimitiveIndexDensity
public import P.Arithmetic.F.FibonacciPrimeCountFromIndexDensity
public import P.Arithmetic.P.PrimeCountThresholdPrimitiveRecursive

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults ArithmeticCore.ExplicitTowerInstances

theorem ten_bound_and_computable_constant {K : ℕ → ℕ} (hK : naturalInequalityFamily K) :
    fibPrimeLogCountBound 10 (fibPrimeCountThreshold (K 63)) ∧ Computable fibPrimeCountThreshold :=
  ⟨non_wall_sun_sun_prime_count hK radical_pow_le_of_multiplicity fib_simple_part_le_prod_of_no_primitive
      reciprocal_prime_factor_level_bound
      fib_golden_ratio_bounds
      (primitive_fib_prime_sq_not_dvd (prime_dvd_fib_adjusted_of_congruences fib_prime_congruence five_pow_half_eq_one_iff_mod_five)
        (fib_simple_persistence_of_congruence fib_mul_modEq_fib_sq))
      radical_exponent_bound_proof fib_index_density_of_quotient_bound fib_prime_count_of_index_density,
    computable_prime_count_threshold⟩

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
