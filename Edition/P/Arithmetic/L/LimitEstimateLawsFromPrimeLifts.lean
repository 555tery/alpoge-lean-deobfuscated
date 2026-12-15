/- Reading edition
Combines prime combination lifts, scale growth estimates and a uniform threshold
comparison to obtain plain limit data and assemble the full collection of limit estimates.
-/

import P.Arithmetic.U.UniformScaleBoundForPlainLimitData
import P.Arithmetic.T.TowerApproximationAndPrimeLifts
import P.Arithmetic.L.LogarithmicGrowthFromScaleThreshold
import P.Arithmetic.A.AbsolutePowerBoundArithmetic
import P.Arithmetic.F.FiberGramCoordinateUpdateBounds
import P.Arithmetic.E.ExplicitScaleThresholdComparison
import P.Arithmetic.S.ScaleMomentComparisonBounds
import P.Arithmetic.P.PlainLimitCoordinateEstimateAssembly
import P.Arithmetic.C.CenteredCoordinateCertificateEstimates
import P.Arithmetic.E.ExceptionalPrimePredicateCalculus
import P.Arithmetic.P.PlainLimitScaleErrorBounds
import P.Arithmetic.P.PrimeSelectionInPowerIntervals
import P.Arithmetic.P.PlainLimitDataConstruction
import P.Arithmetic.P.PrimeIntervalFrameProperties

noncomputable section
namespace ArithmeticCore.E
open AuxiliaryTheory

theorem frame_lifts_from_parameters : frameLiftsFromParameters :=
  fun d _ h _ _ _ _ _ _ _ h₀ combinedGeneratorSystem hCZeroLe hInConeAux hConeCondition hb hc hT hs =>
      ArithmeticCore.canTransfer.filtration_approximation_of_degree_estimates d h h₀ combinedGeneratorSystem
      hCZeroLe hInConeAux hConeCondition hb hc hT hs

theorem plain_limit_data_above_threshold : plainLimitDataAboveThreshold :=
  plain_limit_data_of_lifts_and_growth Setup2.exists_plain_limit_data frame_lifts_from_parameters Setup2.growth_bounds_of_scale_threshold

theorem plain_limit_data_above_uniform_bound : plainLimitDataAboveUniformBound :=
  uniform_limit_data_of_threshold_le plain_limit_data_above_threshold Setup2.scale_threshold_2000_le_uniform_bound

theorem limit_estimate_laws : limitEstimateLaws :=
  assemble_limit_estimate_laws Setup2.power_bound_mono Setup2.power_bound_mul Setup2.power_bound_add
      Setup2.power_bound_pow Setup2.power_bound_sqrt Setup2.power_bound_nat_cast Setup2.power_bound_finset_sum
    Setup2.most_primes_mono Setup2.most_primes_and Setup2.most_primes_finset_forall Setup2.exists_prime_of_most_primes
        Setup2.most_primes_of_forall Setup2.most_primes_of_log_weighted_bound Setup2.most_primes_unit_criterion
    Setup2.exists_plain_limit_data frame_lifts_from_parameters Setup2.growth_bounds_of_scale_threshold
        Setup2.exists_frobeniusData_of_ingredients Setup2.centeredCoordinateCertificates_holds
        Setup2.fiber_identity_gram_estimate
    Setup2.isWindowWeight.prime_count_lower_bound Setup2.scaleMomentBounds_holds
        Setup2.isWindowWeight.interval_selection_of_prime_count Setup2.coordinateApprox_of_certificate
        Setup2.updateGramBound_of_fiberEstimate Setup2.primeIntervalLocalLaws_holds Setup2.scale_error_bounds_of_growth

end ArithmeticCore.E
