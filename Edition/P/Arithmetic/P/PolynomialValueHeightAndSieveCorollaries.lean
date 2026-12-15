/- Reading edition
Combines binary form height estimates with polynomial and sieve bounds to derive radical
inequalities, power-free counting asymptotics and results on squarefree values at prime
arguments.
-/

module
public import P.Arithmetic.S.SquarefreeFormBoundsToPolynomialValues
public import P.Consequences.A.AbcSquarefreePolynomialValues
public import P.Arithmetic.P.PositiveDensityOfAdmissibleResidues
public import P.Arithmetic.S.SievedPrimeDensityLimit
public import P.Arithmetic.L.LargePrimeSquareLogarithmicSieve
public import P.Arithmetic.I.IntegralPolynomialBezoutIdentity
public import P.Arithmetic.C.ConstantPolynomialPowerFreeCount
public import P.Arithmetic.S.SquarefreeConstantValuesAtPrimes
public import P.Arithmetic.P.PowerFreeDensityEulerProduct
public import P.Arithmetic.P.PowerFreeDensitySeriesTail
public import P.Arithmetic.I.IntermediateDivisorOfSmoothIntegers
public import P.Arithmetic.N.NumberFieldRadicalAndFractionFacts
public import P.Arithmetic.N.NumberFieldFormCoefficientHeights
public import P.Arithmetic.N.NumberFieldFormEvaluation
public import P.Arithmetic.A.AugmentedFormHomogeneity
public import P.Arithmetic.N.NumberFieldAugmentedFormSquarefreeness
public import P.Arithmetic.H.HeightOfCoprimeIntegerFractions
public import P.Arithmetic.H.HomogenizationAtOne
public import P.Arithmetic.L.LargePowerDivisorCount
public import P.Arithmetic.R.RationalFormCoefficientHeights
public import P.Arithmetic.R.RationalAugmentedFormEvaluation
public import P.Arithmetic.R.RationalAugmentedFormHomogeneity
public import P.Arithmetic.R.RationalAugmentedFormSquarefreeness
public import P.Arithmetic.C.CoprimeWitnessLocalAdmissibility
public import P.Arithmetic.P.PowerFreeMoebiusIdentity
public import P.Arithmetic.T.TruncatedMoebiusPowerFreeCount
public import P.Arithmetic.R.RadicalHeightFromLogBounds
public import P.Arithmetic.S.SubpowerGrowthOfPrimeFactorExponentials
public import P.Arithmetic.D.DirichletSeriesFromPartialSumBounds
public import P.Arithmetic.P.PeriodicPolynomialDivisibilityCounts
public import P.Arithmetic.P.PeriodicMoebiusSumEstimate
public import P.Arithmetic.I.InversePowerSumTailBound
public import P.Arithmetic.S.SquarefreePrimeValueDensityLimit
public import P.Arithmetic.N.NonprimeMangoldtSeriesControl
public import P.Arithmetic.I.InfinitelyManySquarefreeValuesAtPrimes
public import P.Arithmetic.M.MangoldtResidueSeriesLowerBound
public import P.Arithmetic.P.PrimeLogSumInArithmeticProgressions
public import P.Arithmetic.U.UniformPolynomialRadicalLowerBound
public import P.Arithmetic.E.ExponentiatingRadicalHeightBounds
public import P.Arithmetic.R.RadicalBoundFromPrimeSquareDivisors
public import P.Arithmetic.R.RationalFieldHeightParameters
public import P.Arithmetic.P.PrimePowerRootReduction
public import P.Arithmetic.M.MultiplicativityOfPolynomialRootCounts
public import P.Arithmetic.R.RootCountsAtPowersOfSquarefreeModuli
public import P.Arithmetic.P.PrimeModulusRootDegreeBound
public import P.Arithmetic.S.SieveDensityAsLocalProduct
public import P.Arithmetic.T.TranslateProductCoefficientMajorants
public import P.Arithmetic.D.DegreeOfTranslateProducts
public import P.Arithmetic.E.EvaluationOfTranslateProducts
public import P.Arithmetic.S.SeparabilityOfSeparatedTranslates
public import P.Arithmetic.P.PowerFreeAsymptoticFromBadCount
public import P.Arithmetic.C.CountingSquarefreePowerDivisors
public import P.Arithmetic.S.SquarefreeIffTwoPowerFree
public import P.Arithmetic.E.ExcludingThreeLargeSquareValues
public import P.Arithmetic.N.NumberFieldValuationLossComparison
public import P.Arithmetic.R.RationalValuationLossAndRadicals
public import P.Arithmetic.C.CountingWithoutSeparatedTriples

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial NumberField

theorem power_free_asymptotic_of_bad_count : PowerFreeAsymptoticOfBadCount :=
  power_free_asymptotic_of_bad_count2 (power_free_count_truncation_bound power_free_moebius_identity squarefree_power_divisor_count_bound) (large_power_divisor_count_bound intermediate_smooth_divisor)
    (periodic_rectangle_sum periodic_divisibility_count_bound) periodic_divisibility_count_bound (squarefree_power_root_count_bound root_count_multiplicative integral_bezout_with_derivative prime_root_count_degree_bound prime_power_root_count_bound2)
    prime_factor_exponential_bound (density_tail_of_power_sum_tail power_sum_tail_bound) power_sum_tail_bound

theorem no_three_large_square_values_full : NoThreeLargeSquareValues :=
  no_three_large_square_values translate_product_coeff_height_bound translate_product_degree translate_product_eval homogenization_at_one radical_product_prime_square_bound

theorem infinite_squarefree_of_bad_count : InfiniteSquarefreePrimesOfBadCount :=
  infinite_squarefree_primes_of_bad_count (large_prime_square_log_sum_bound prime_progression_log_sum_bound (squarefree_power_root_count_bound root_count_multiplicative integral_bezout_with_derivative prime_root_count_degree_bound
    prime_power_root_count_bound2)) dirichlet_bound_of_partial_sums (positive_good_residue_density (squarefree_power_root_count_bound root_count_multiplicative integral_bezout_with_derivative prime_root_count_degree_bound
    prime_power_root_count_bound2)) mangoldt_residue_series_lower_bound nonprime_mangoldt_series_bound

theorem log_radical_bound_of_form_bound {n : ℕ} {δ A : ℝ} (hn : 1 ≤ n) (hF : ArithmeticCore.Gadget.squarefreeFormHeightBound 1 (n + 1) δ A) :
    LogRadicalHeightBound2 n δ A :=
  log_radical_height_of_form_bound rational_form_homogeneous rational_form_squarefree int_form_coeff_log_house_le rational_form_eval_identity valuation_loss_le_log_radical coprime_fraction_height rational_field_basic_facts hn hF

theorem power_free_asymptotic_of_form_bound2 {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree)
    {k : ℕ} (hk : 2 ≤ k) {A : ℝ} (hF : ArithmeticCore.Gadget.squarefreeFormHeightBound 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, |(powerFreeValueCount f k X : ℝ) - powerFreeDensitySeries f k * X| ≤ C * (X : ℝ) ^ (1 - windowExponent f.natDegree A / 2) :=
  power_free_asymptotic_of_form_bound rational_form_homogeneous rational_form_squarefree int_form_coeff_log_house_le rational_form_eval_identity valuation_loss_le_log_radical coprime_fraction_height rational_field_basic_facts
    separated_translate_product_separable no_three_large_square_values_full integer_window_counting power_free_asymptotic_of_bad_count hsep hr hk hF

theorem infinite_squarefree_of_form_bound {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree)
    (hl : locallyAdmissible f) {A : ℝ} (hF : ArithmeticCore.Gadget.squarefreeFormHeightBound 1 (3 * f.natDegree + 1) (1 / 4) A) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  infinite_squarefree_primes_of_form rational_form_homogeneous rational_form_squarefree int_form_coeff_log_house_le rational_form_eval_identity valuation_loss_le_log_radical coprime_fraction_height
    rational_field_basic_facts separated_translate_product_separable no_three_large_square_values_full integer_window_counting infinite_squarefree_of_bad_count hsep hr hl hF

theorem prime_density_limit_of_form_bound (hInput20 : PrimeNumberTheoremInProgressions) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : ArithmeticCore.Gadget.squarefreeFormHeightBound 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ c : ℝ, (locallyAdmissible f → 0 < c) ∧ Filter.Tendsto (sieveDensity f) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun X : ℕ => (squarefreePrimeValueCount f X : ℝ) * Real.log X / X) Filter.atTop (nhds c) :=
  squarefree_prime_density_of_form rational_form_homogeneous rational_form_squarefree int_form_coeff_log_house_le rational_form_eval_identity valuation_loss_le_log_radical coprime_fraction_height
    rational_field_basic_facts separated_translate_product_separable no_three_large_square_values_full integer_window_counting
    (squarefree_prime_density_limit sieve_density_product_formula sieved_prime_density_limit (large_prime_square_log_sum_bound prime_progression_log_sum_bound
      (squarefree_power_root_count_bound root_count_multiplicative integral_bezout_with_derivative prime_root_count_degree_bound prime_power_root_count_bound2)))
    (positive_good_residue_density (squarefree_power_root_count_bound root_count_multiplicative integral_bezout_with_derivative prime_root_count_degree_bound prime_power_root_count_bound2)) hInput20 hsep hr hF

theorem field_height_bound_of_form_bound {d n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1) (hA : 0 ≤ A)
    (hF : ArithmeticCore.Gadget.squarefreeFormHeightBound d (n + 1) δ A) : NumberFieldPolynomialHeightBound d n δ A :=
  number_field_height_of_form_bound augmented_homogenization_homogeneous number_field_form_squarefree form_coeff_log_house_le number_field_form_eval_identity valuation_loss_le_poly_log_radical number_field_basic_facts
    hn hδ hA hF

theorem exp_radical_bound_of_form_bound {n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1) (hA : 0 ≤ A)
    (hF : ArithmeticCore.Gadget.squarefreeFormHeightBound 1 (n + 1) δ A) {g : ℤ[X]} (hg : g.natDegree = n)
    (hsep : (g.map (Int.castRingHom ℚ)).Separable) {B : ℝ} (hB : ∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B)
    {a b : ℤ} (hab : IsCoprime a b) (hNonzero : b * ArithmeticResults.homogenizedEval2 g a b ≠ 0) :
    Real.exp (-(((n : ℝ) - 1 - δ) * A * (1 + B))) * max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 1 - δ) ≤
      (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 g a b).natAbs : ℝ) :=
  exp_radical_bound_of_log_bound n δ A hn hδ hA (log_radical_bound_of_form_bound (by omega) hF) g hg hsep B hB a b hab hNonzero

theorem log_radical_bounds_of_form_family (h : RationalFormHeightBoundFamily) : ReciprocalErrorLogRadicalBounds :=
  log_radical_family_of_form_bounds rational_form_homogeneous rational_form_squarefree int_form_coeff_log_house_le rational_form_eval_identity valuation_loss_le_log_radical coprime_fraction_height
    rational_field_basic_facts h

theorem explicit_bound_holds (h : RationalFormHeightBoundFamily) : ArithmeticResults.SquarefreeValues.polynomialAbcBound := radical_height_of_log_bounds (log_radical_bounds_of_form_family h)

theorem explicit_polynomial_value_bound (h : RationalFormHeightBoundFamily) : ArithmeticResults.RadicalHeightBound :=
  radical_height_bound_of_exp_bound exp_radical_bound_of_log_bound (log_radical_bounds_of_form_family h)

theorem infinite_squarefree_prime_values (h : RationalFormHeightBoundFamily) : ArithmeticResults.SquarefreeValues.infinitelyManySquarefreePrimeValues :=
  infinite_prime_values_of_form_bounds rational_form_homogeneous rational_form_squarefree int_form_coeff_log_house_le rational_form_eval_identity valuation_loss_le_log_radical coprime_fraction_height
    rational_field_basic_facts separated_translate_product_separable no_three_large_square_values_full integer_window_counting infinite_squarefree_of_bad_count constant_infinite_squarefree_primes local_admissibility_of_coprime h

theorem squarefree_values_asymptotic (h : RationalFormHeightBoundFamily) : ArithmeticResults.SquarefreeValues.squarefreeValuesAsymptotic := by
  intro f hsep
  obtain ⟨η, hη, C, hC⟩ := squarefree_asymptotic_of_form_bounds rational_form_homogeneous rational_form_squarefree int_form_coeff_log_house_le rational_form_eval_identity
    valuation_loss_le_log_radical coprime_fraction_height rational_field_basic_facts separated_translate_product_separable no_three_large_square_values_full integer_window_counting power_free_asymptotic_of_bad_count
    (power_free_density_eq_euler_product root_count_multiplicative (squarefree_power_root_count_bound root_count_multiplicative integral_bezout_with_derivative prime_root_count_degree_bound prime_power_root_count_bound2) prime_factor_exponential_bound)
    squarefree_iff_two_power_free (constant_power_free_count_identity power_free_moebius_identity) h f hsep
  refine ⟨η, hη, C, fun X hX => ?_⟩
  convert hC X hX using 4
  unfold ArithmeticResults.SquarefreeValues.squarefreeValueCount
  congr 1

end ArithmeticCore.PolynomialValues2
