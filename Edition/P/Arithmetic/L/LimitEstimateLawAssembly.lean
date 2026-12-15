/- Reading edition
Combines arithmetic closure properties, exceptional prime estimates, and Frobenius
parameter bounds into the conjunction of limit estimate laws.
-/

import P.Arithmetic.L.LimitEstimatesAndPrimeSelection
import P.Arithmetic.R.RuleCoordinatesAndDimensionComparison
import P.Arithmetic.A.AbsolutePowerBoundArithmeticPart2
import P.Arithmetic.F.FiberIdentityGramEstimate
import P.Arithmetic.E.ExceptionalPrimeSetLemmas
import P.Arithmetic.S.ScaleHypothesesConsequences
import P.Arithmetic.P.PrimeSelectionInPowerIntervalsPart2

noncomputable section
namespace ArithmeticCore.E
open AuxiliaryTheory

theorem limit_estimate_laws : limitEstimateLaws :=
  ⟨Setup2.power_bound_mono, Setup2.power_bound_mul, Setup2.power_bound_add, Setup2.power_bound_pow,
      Setup2.power_bound_sqrt, Setup2.power_bound_nat_cast, Setup2.power_bound_finset_sum,
      Setup2.most_primes_mono,
    Setup2.most_primes_and, Setup2.most_primes_finset_forall, Setup2.exists_prime_of_most_primes,
        Setup2.most_primes_of_forall, Setup2.most_primes_of_log_weighted_bound,
        Setup2.most_primes_unit_criterion,
    Setup2.scale_error_bounds_of_growth⟩

end ArithmeticCore.E
