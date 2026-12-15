/- Reading edition
Combines Tate model classification, conductor parametrization, lattice estimates and Euler
products to derive a computable conductor counting bound under effective abc and an
auxiliary computability hypothesis.
-/

module
public import P.Consequences.M.MainCorollariesAssembly
public import P.Consequences.C.ConductorCountAssembly
public import P.Consequences.C.CoprimeResidueAverageProduct
public import P.Consequences.J.JointPrimePowerDivisibilityDensity
public import P.Consequences.C.ConductorClassBijection
public import P.Consequences.S.SignedDiscriminantRegionCongruences
public import P.Consequences.W.WeightedSieveCoefficientSumBound
public import P.Consequences.M.MultiplicativityOfResidueCoefficients
public import P.Consequences.E.EulerProductTruncationError
public import P.Consequences.D.DiscriminantBoundsFromReductionOrders
public import P.Consequences.P.PositiveLowerDensity
public import P.Consequences.C.ConductorProductFormula
public import P.Consequences.C.ConductorInvarianceUnderVariableChanges
public import P.Consequences.P.PadicCubicDoubleRootLifting
public import P.Consequences.S.StrictChangeCubicAndA2Tests
public import P.Consequences.C.CuspCoefficientOrderImprovement
public import P.Consequences.C.CuspDivisibilityUnderVariableChanges
public import P.Consequences.M.MovingReducedCuspsToTheOrigin
public import P.Consequences.D.DivisorSumEulerFactorization
public import P.Consequences.C.ComputabilityOfCombinedCountingBounds
public import P.Consequences.L.LargeCoefficientPairCount
public import P.Consequences.D.DiscriminantConductorFactorization
public import P.Consequences.P.PrimitivePairHeightReduction
public import P.Consequences.L.LocalSieveWeightPeriodicity
public import P.Consequences.E.EulerProductPositivity
public import P.Consequences.P.PadicShortModelPerturbation
public import P.Consequences.C.ConductorCountCutoffOptimization
public import P.Consequences.S.SingularPairCountsModPrimePowers
public import P.Consequences.L.LocalConductorViaModels
public import P.Consequences.P.PeriodicRectangleSummation
public import P.Consequences.P.PointwiseConductorSieveTruncation
public import P.Consequences.P.PadicQuadraticDoubleRootLifting
public import P.Consequences.M.MinimalTwistDecomposition
public import P.Consequences.R.RepeatedRootCoefficientImprovements
public import P.Consequences.R.ResidueClassLatticeCountsInIntervals
public import P.Consequences.S.SignedDiscriminantSliceUnimodality
public import P.Consequences.P.PrimitiveIntegralShortModelExistence
public import P.Consequences.P.PrimitiveShortModelUniqueness
public import P.Consequences.G.GlobalSieveWeightBounds
public import P.Consequences.C.ConductorWeightFactorization
public import P.Consequences.G.GlobalSieveWeightPeriodicity
public import P.Consequences.F.FiniteSieveSupportCardinality
public import P.Consequences.F.FixedIndexSieveResidueSummation
public import P.Consequences.S.SignedDiscriminantLatticeEstimate
public import P.Consequences.S.StarOrderDiscriminantAndC4Bounds
public import P.Consequences.S.ScaledDiscriminantResidueDensity
public import P.Consequences.T.TypeIStarTerminalTranslationInvariance
public import P.Consequences.R.RaisingStarCoefficientOrders
public import P.Consequences.S.ScaledPrimitivePairCount
public import P.Consequences.P.PrimitiveReductionOfSieveTails
public import P.Consequences.S.ScaledPrimitiveSieveSupport
public import P.Consequences.T.TailReductionToPrimitivePairs
public import P.Consequences.E.ExceptionalAdditiveTateValuations
public import P.Consequences.L.LargePrimeConductorExponentFormula
public import P.Consequences.L.LargePrimeCoefficientAverages
public import P.Consequences.L.LargePrimeTateInvariantAssembly
public import P.Consequences.L.LargePrimeSeriesMomentBound
public import P.Consequences.L.LocalDensitySeriesAtLargePrimes
public import P.Consequences.T.TypeIStarExactDiscriminantValuation
public import P.Consequences.I.IntegralModelDescentToReductionType
public import P.Consequences.T.TateModelUniquenessByUnitScaling
public import P.Consequences.S.SmallPrimeConductorCongruence
public import P.Consequences.R.ReductionTypeStabilityUnderPerturbation
public import P.Consequences.T.TateReductionDichotomy
public import P.Consequences.K.KodairaTypeUniquenessUnderTranslation
public import P.Consequences.D.DeepTateDivisibilityInvariance
public import P.Consequences.M.MainCountAsymptoticAssembly
public import P.Consequences.L.LargePrimeSieveIndicatorDecomposition
public import P.Consequences.U.UnimodalResidueClassDiscrepancy
public import P.Consequences.S.SmallPrimeWeightedCoefficientEstimates
public import P.Consequences.S.SmallPrimePrimitiveDiscriminantDensity
public import P.Consequences.S.SmallPrimeSeriesMomentBound

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open StatementData ArithmeticResults.DiscriminantCounting

theorem exists_tate_form_or_scalable_model : TateFormOrScalable :=
  tate_dichotomy_from_reduction_steps exists_change_with_cusp_at_origin cusp_coefficient_order_improvement
    (order_improvements_from_repeated_roots padic_double_root_of_disc_dvd padic_cubic_double_root_of_disc_dvd)
    (raise_star_orders_of_quadratic_root padic_double_root_of_disc_dvd) star_invariant_bounds

theorem exists_tate_model : TateModelExistence := exists_typed_model_of_reduction_step exists_tate_form_or_scalable_model

theorem tate_symbol_unique_and_unscalable : StrictChangeTateRigidity :=
  type_uniqueness_of_stage_separation cusp_divisibility_tests_preserved cubic_disc_and_a2_preservation deep_tate_tests_preserved
    type_i_star_terminal_of_translation

theorem tate_symbol_and_valuation_unique : TateModelInvariantUniqueness := tate_uniqueness_from_rigidity tate_symbol_unique_and_unscalable

theorem conductor_component_formula : TateConductorComponentFormula :=
  local_conductor_via_ogg tate_symbol_and_valuation_unique (discriminant_bound_of_type_i_star star_invariant_bounds)

theorem small_prime_exponent_periodicity : IsStableAtTwoAndThree shortLocalConductorExponent :=
  small_prime_conductor_stability short_model_valuation_and_lifting reduction_type_stable_of_close
    star_invariant_bounds

theorem large_prime_conductor_exponent : LargePrimeConductorExponentFormula :=
  large_prime_exponent_of_tate_models exists_tate_model
    (tate_formulas_from_additive_cases exceptional_additive_invariants type_i_star_c4_and_discriminant star_invariant_bounds)

theorem primitive_curve_conductor_formula : PrimitiveShortConductorFormula :=
  conductor_formula_large_primes large_prime_conductor_exponent

theorem bounded_conductor_class_bijection : ConductorBoundedClassBijection :=
  class_bijection_of_primitive_models primitive_short_model_exists primitive_coeffs_eq_of_class_eq
    conductor_variable_change_invariant primitive_curve_conductor_formula

theorem global_weight_periodicity : GlobalSievePeriodicity := global_periodicity_of_local local_sieve_periodicity

theorem average_coefficient_multiplicative : SieveCoefficientMultiplicativity :=
  coeff_multiplicative_of_periodicity residue_average_mul_of_coprime global_weight_periodicity global_sieve_coeff_and_weight_bounds

theorem large_prime_series_and_moment : LargePrimeEulerFactorBounds :=
  large_prime_series_of_coefficients
    (large_prime_coefficients_of_densities large_prime_sieve_indicator_split (singular_density_mod_prime_pow sum_periodic_rectangle)
      joint_divisibility_average
      (scaled_disc_density_of_unit_density sum_periodic_rectangle (singular_density_mod_prime_pow sum_periodic_rectangle)))
    local_weight_series_spec

theorem small_prime_coefficient_bounds : SmallPrimeCoefficientBounds :=
    small_prime_coefficients_of_density small_prime_primitive_density_bound

theorem small_prime_series_and_moment : SmallPrimeEulerFactorBounds := small_prime_series_of_coefficients small_prime_coefficient_bounds

theorem coefficient_euler_product_error : EulerProductApproximation :=
  euler_product_error_of_moment average_coefficient_multiplicative
    (weighted_sum_from_local_bounds average_coefficient_multiplicative divisor_sum_eq_product_local_sums large_prime_series_and_moment
      small_prime_series_and_moment)
    large_prime_series_and_moment small_prime_series_and_moment

theorem euler_product_and_constant_pos : EulerProductConvergenceAndPositivity :=
  euler_product_pos coefficient_euler_product_error local_weight_series_spec small_prime_series_and_moment
    disc_region_volume_spec

theorem unsigned_region_residue_count : UnsignedRegionResidueCount :=
  discriminant_box_congruence_count
    (signed_lattice_estimate_of_slices signed_discriminant_fiber_count signed_slice_bounds_and_unimodality unimodal_residue_sum_bound
      slice_sum_volume_error_le disc_region_volume_spec volume_large_a_tail box_finite)
    disc_region_volume_spec

theorem pair_count_from_auxiliary_bounds (C₁ C₂ : ℕ → ℕ) (h₁ : LargeHeightCountFamily C₁)
    (h₂ : ConductorCountFamily C₂) : TruncatedConductorCountEstimate C₁ C₂ :=
  main_count_of_components h₁ h₂ (axis_curve_count_bound two_pow_omega_le) two_pow_omega_le
    box_finite disc_conductor_factorization
    (truncation_from_sieve_identity
      (weighted_divisor_sum_of_local_data disc_conductor_factorization divisor_sum_eq_product_local_sums)
      (sieve_support_and_card_bound disc_conductor_factorization divisor_sum_eq_product_local_sums)
      global_sieve_coeff_and_weight_bounds)
    (fixed_index_estimate_from_residues unsigned_region_residue_count global_weight_periodicity global_sieve_coeff_and_weight_bounds)
    (tail_reduction_from_scaled_support exists_minimal_twist
      (scaled_support_from_factorization disc_conductor_factorization) disc_conductor_factorization)
    primitive_count_of_height_reduction pair_count_of_primitive_count tail_bound_of_primitive_reduction main_count_asymptotic

theorem combined_model_count_bound : ConditionalModelCountFamily :=
  uniform_count_bound_assembly conductor_count_holds derived_count_holds
    pair_count_from_auxiliary_bounds (axis_curve_count_bound two_pow_omega_le) disc_region_volume_spec
    coefficient_euler_product_error large_coefficient_count_bound model_count_of_cutoff_estimates

theorem combined_conductor_count_bound : ConditionalClassCountFamily :=
  conductor_count_bound combined_model_count_bound
    small_prime_exponent_periodicity bounded_conductor_class_bijection

theorem conductor_count_of_auxiliary_inputs : ConditionalClassCountPowerSaving :=
  asymptotic_of_conductor_bound combined_conductor_count_bound

theorem conductor_asymptotic_of_inputs : ConditionalClassCountAsymptotic :=
  positive_density_conclusion conductor_count_of_auxiliary_inputs euler_product_and_constant_pos
    small_prime_exponent_periodicity positive_lower_density

theorem combined_count_constant_computable : CountingErrorBoundComputability :=
  counting_computability_of_inputs bound_functions_computable

theorem exists_computable_conductor_bound (hA : EffectiveAbc)
    (hC : ∃ C : ℕ → ℕ, Computable C ∧ CoprimeRadicalCountFamily C) :
    ∃ D : ℕ → ℕ, Computable D ∧ ClassCountErrorFamily D := by
  obtain ⟨K, hK, hK'⟩ := hA
  obtain ⟨C, hC, hC'⟩ := hC
  exact ⟨_, combined_count_constant_computable K C hK hC, combined_conductor_count_bound K C hK' hC'⟩

end ArithmeticResults.ConductorCount2
