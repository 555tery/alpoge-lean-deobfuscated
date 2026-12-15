/- Reading edition
Derives radical bounds, a power-free counting estimate and squarefree values at infinitely
many primes under suitable hypotheses, and establishes computability of the resulting
parameters.
-/

module
public import P.Arithmetic.E.EffectivePolynomialValueBoundsAssembly
public import P.Arithmetic.P.PolynomialValueHeightAndSieveCorollaries
public import P.Arithmetic.E.ExponentialRadicalBoundFromFormHeight
public import P.Arithmetic.L.LowDegreeHomogeneousRadicalBound
public import P.Arithmetic.E.ExponentialHeightFactorBound
public import P.Arithmetic.E.ExponentialHeightPowerBound
public import P.Arithmetic.H.HomogenizedRadicalBoundAssembly
public import P.Arithmetic.D.DegreeIndexedRadicalEstimate
public import P.Arithmetic.P.PowerFreeDensityLocalCriterion
public import P.Arithmetic.C.ComplexRootBoundFromCoefficients
public import P.Arithmetic.S.SeparatedTranslateCoprimality
public import P.Arithmetic.T.TranslateProductLogCoefficientBound
public import P.Arithmetic.W.WindowThresholdLogEstimates
public import P.Arithmetic.S.SeparatedTripleExclusion
public import P.Arithmetic.C.CountingWithExcludedShortTriples
public import P.Arithmetic.P.PolynomialCountFromTripleExclusion
public import P.Arithmetic.P.PowerFreeErrorFromPolynomialCount
public import P.Arithmetic.S.SeparableDerivativeResultantBezout
public import P.Arithmetic.R.ResultantCoefficientBound
public import P.Arithmetic.B.BoundedDerivativeBezoutIdentity
public import P.Arithmetic.S.SquarefreeModulusRootCountAssembly
public import P.Arithmetic.D.DistinctPrimeFactorPowerBound
public import P.Arithmetic.F.FiniteNegativePowerSumBound
public import P.Arithmetic.M.MobiusDensitySeriesTailBound
public import P.Arithmetic.S.SquarefreeRootCountPowerSaving
public import P.Arithmetic.P.PolynomialValueDivisorBound
public import P.Arithmetic.E.ExplicitSieveErrorAssembly
public import P.Arithmetic.S.SieveConstantComputability
public import P.Arithmetic.P.PolynomialCountConstantComputability
public import P.Arithmetic.C.ComputableSieveConstantComposition
public import P.Arithmetic.C.ComputableDegreeParameterTransforms

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

variable {T : ℕ → ℕ → ℕ}

theorem sieveErrorConstant_computable (hT : squarefreeFormHeightFamily T) : HomogeneousRadicalWithDenominator (polyRadicalConstant T) :=
  homogenized_radical_bound_of_estimates exp_radical_bound_of_form_height low_degree_radical_bound exp_height_factor_le_three_pow T hT

theorem uniform_binary_form_radical_bound (hT : squarefreeFormHeightFamily T) : UniformBinaryFormRadicalBound
    (uniformRadicalExponent T) :=
  degree_radical_bound_of_estimates exp_radical_bound_of_form_height low_degree_radical_bound exp_height_le_height_pow T hT

theorem power_free_count_error_bound (hT : squarefreeFormHeightFamily T) : UniformPowerFreeCountError
    (powerFreeErrorConstant T) (powerFreeHeightParameter T) :=
  effective_bound_of_count_and_sieve power_free_error_of_count_and_sieve
    (count_bound_of_triple_exclusion (translate_separable_of_root_bound complex_root_norm_le_height_add_one)
        (separated_triple_exclusion translate_product_log_coeff_bound window_threshold_log_bounds)
      count_le_of_no_short_triples)
    (explicit_power_free_sieve_error (power_free_count_truncation_bound power_free_moebius_identity
        squarefree_power_divisor_count_bound) (large_power_divisor_count_bound intermediate_smooth_divisor)
      (periodic_rectangle_sum periodic_divisibility_count_bound) periodic_divisibility_count_bound
      (root_count_le_of_prime_factor_bound (squarefree_root_count_of_local_bounds root_count_multiplicative
          (bounded_derivative_bezout2 derivative_resultant_bezout resultant_abs_bound)
        prime_root_count_degree_bound prime_power_root_count_bound2) pow_card_primeFactors_le)
      (value_divisor_bound_of_omega_bound pow_card_primeFactors_le)
          (euler_tail_of_power_sum_bound negative_power_sum_bound) negative_power_sum_bound) hT

theorem density_pos_iff_no_fixed_prime_power : PowerFreeDensityPositivity := power_free_density_pos_iff

theorem infinite_primes_squarefree_eval (hT : squarefreeFormHeightFamily T) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) (hl : locallyAdmissible f) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite := by
  have hA := hT (3 * f.natDegree + 1) 3 (by omega)
  have h4 : 1 / (((3 : ℕ) : ℝ) + 1) = (1 / 4 : ℝ) := by norm_num
  rw [h4] at hA
  exact infinite_squarefree_of_form_bound hsep hr hl hA

theorem computable_explicit_parameters (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => polyRadicalConstant T x.1 x.2.1 x.2.2) ∧ Computable₂ (uniformRadicalExponent T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => powerFreeErrorConstant T x.1 x.2.1 x.2.2) ∧ Computable (powerFreeHeightParameter T) :=
  computable_bound_functions (computable_composite_sieve_constant sieve_error_constant_computable polynomial_count_constant_computable)
    computable_parameter_transforms hT

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
