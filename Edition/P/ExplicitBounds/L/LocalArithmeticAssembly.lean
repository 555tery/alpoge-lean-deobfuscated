/- Reading edition
Combines the local determinant bounds, root valuation steps and extension lemmas to
establish the main local arithmetic statement.
-/

import P.ExplicitBounds.S.SimpleRootPowerSeriesLifting
import P.ExplicitBounds.U.UniversalSymbolIntegralScaling
import P.ExplicitBounds.C.CoefficientBoundsFromDerivativeRoots
import P.ExplicitBounds.S.SplitCompanionMatrixEvaluation
import P.ExplicitBounds.P.PowerSeriesRootSplitting
import P.ExplicitBounds.T.TaylorLogRatioIdentity
import P.ExplicitBounds.N.NonzeroPowerSeriesRootsAreUnits
import P.ExplicitBounds.A.AffineRootAndCriticalPointNormalization
import P.ExplicitBounds.N.NearestCriticalShiftExistence
import P.ExplicitBounds.R.ReciprocalFactorialNormMonotonicity
import P.ExplicitBounds.P.PrimeIntegralRootValuationExponents
import P.ExplicitBounds.L.LogRatioCongruenceStep
import P.ExplicitBounds.G.GeneralRootLogRatioStep
import P.ExplicitBounds.U.UnitRootLogBoundStep
import P.ExplicitBounds.R.RootCongruenceInduction
import P.ExplicitBounds.C.ConjugateRootSeriesFactorization
import P.ExplicitBounds.N.NonarchimedeanAlgebraicallyClosedExtension
import P.ExplicitBounds.R.ResidueRatioPlaceBound
import P.ExplicitBounds.L.LogFactorEmbeddingMinor
import P.ExplicitBounds.P.PadicPivotRowReduction
import P.ExplicitBounds.R.RationalLinearityOfResidueRatios
import P.ExplicitBounds.R.ResidueRatioDeterminantTransformation
import P.ExplicitBounds.D.DeterminantOrderLowerBound
import P.ExplicitBounds.C.ComplexDeterminantColumnNormBound
import P.ExplicitBounds.N.NormalizedAdicPullbackBounds
import P.ExplicitBounds.L.LargePrimeDeterminantBound
import P.ExplicitBounds.S.SmallPrimeDeterminantBound
import P.ExplicitBounds.A.ArchimedeanResidueDeterminantBounds
import P.ExplicitBounds.L.LocalContributionsAndComplementHeights
import P.ExplicitBounds.E.EnumeratingEmbeddingsInAGaloisExtension
import P.ExplicitBounds.H.HeightLowerBoundAssembly
import P.ExplicitBounds.B.BoundedIntegralSymbolConstruction
import P.ExplicitBounds.G.GaloisProductFormulaAndPrimeCounts
import P.ExplicitBounds.H.HeightViaGaloisPlaceAverages
import P.ExplicitBounds.R.RamificationDiscriminantSumBound

section

namespace ArithBounds.ProjectiveEstimates.LevelPolynomials
open ProjectiveEstimates.LevelBounds ProjectiveEstimates.IdealPrimes

theorem local_arithmetic_main : LevelPolynomials :=
  level_bound_of_auxiliary_bounds exists_power_series_root_of_simple universal_symbol_scaling
      coeff_bound_of_derivative_roots charpoly_aeval_split_companion invariants_factorization
    (root_bounds_of_components taylor_log_ratio_identity root_constant_coeff_ne_zero normalize_root_and_critical_distances
        nearest_critical_shift_exists max_one_inv_factorial_abv_mono root_norm_has_prime_integral_exponent
      log_ratio_congruence general_root_bound_step unit_root_bound_step root_congruence_step)
    root_variation_bound_of_basic_and_splitting (localLogFactorBound_of exists_alg_closed_abv_extension
        residue_ratio_place_bound) logFactorMinor_holds exists_padic_row_reduction
    (main_of_hypotheses ⟨residue_ratio_smul_add, log_factor_det_mul_of_linearity, det_order_lower_bound,
        norm_det_le_factorial_mul_column_prod, finite_place_bound_of_residue_bound, large_prime_det_order_bound,
      small_prime_det_bound, archimedean_det_bound_of_components, local_height_estimate_of_components,
          exists_galois_embedding_enumeration,
      height_lower_bound⟩ Construction6.galois_product_formula Construction6.galois_prime_restriction_count
          Construction6.height_le_averaged_positive_part
          Construction6.ramified_prime_sum_bound)
    level_bound_of_basic_and_growth

end ArithBounds.ProjectiveEstimates.LevelPolynomials
