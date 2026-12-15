/- Reading edition
Combines polynomial height, discriminant and radical estimates to obtain explicit bounds
for polynomial values, dynamical orbits and rational-distance sets, and establishes
computability of the derived constants.
-/

module
public import P.Consequences.C.CorollaryBoundMonotonicity
public import P.Consequences.Q.QualitativeConsequencesOfExplicitBounds
public import P.Consequences.R.RadicalBoundsFromPolynomialHeights
public import P.Consequences.P.PolynomialEvaluationHeightEstimate
public import P.Consequences.R.RationalHeightInNumberFields
public import P.Consequences.R.RootHeightViaMonicNormalization
public import P.Consequences.C.CommonValuationSupportBound
public import P.Consequences.S.SmallHeightLinearSolutions
public import P.Consequences.L.LinearFactorProductHeightBound
public import P.Consequences.B.BivariatePolynomialHeightBound
public import P.Consequences.B.BoundedBezoutCoefficients
public import P.Consequences.P.PolynomialBezoutBoundConsequences
public import P.Consequences.P.PolynomialDivisorGrowthBounds
public import P.Consequences.M.MinimalPolynomialIntegerHeightBound
public import P.Consequences.S.SeparableRationalPolynomialCover
public import P.Consequences.F.FinitelyManyBoundedAlgebraics
public import P.Consequences.S.SparsePolynomialCompositionHeights
public import P.Consequences.C.ClearingPolynomialDenominators
public import P.Consequences.T.TruncatedCountsViaRationalMultiples
public import P.Consequences.S.SplitPolynomialRadicalHeightBound
public import P.Consequences.C.ComputableCumulativeBound
public import P.Consequences.C.ComputableGrowthIterates
public import P.Consequences.F.FallingFactorialCoefficientBounds
public import P.Consequences.A.AvoidingSmallIntegerRoots
public import P.Consequences.M.MahlerMeasureFromHeightBalance
public import P.Consequences.R.RootFreeBlocksAndPolynomialTranslation
public import P.Consequences.P.PowerfulValuesAndSquareRigidity
public import P.Consequences.M.MonicPowerValueRigidity
public import P.Consequences.S.SeparablePolynomialSquareValueBounds
public import P.Consequences.S.SquarefreeReductionForNonsquareValues
public import P.Consequences.H.HomogeneousDehomogenizationBounds
public import P.Consequences.H.HomogeneousBezoutForProjectiveMaps
public import P.Consequences.E.EntropyIdentityHeightBound
public import P.Consequences.W.WanderingOrbitHeightGrowth
public import P.Consequences.S.SupportedPlacesHeightCover
public import P.Consequences.S.StrictPreimageTreeGrowth
public import P.Consequences.P.ProjectiveFibersAndIteratedPreimages
public import P.Consequences.S.SimpleProjectivePreimagesAtEveryLevel
public import P.Consequences.G.GrowthOfSimpleFirstPreimages
public import P.Consequences.C.CoprimeFactorsForSimplePreimages
public import P.Consequences.I.IteratedMapNonvanishing
public import P.Consequences.P.ProjectiveIterateFormHeightBounds
public import P.Consequences.B.BezoutValuationProjectiveIterates
public import P.Consequences.C.CoprimeFactorValuationUnit
public import P.Consequences.V.ValuationMultiplicityHeightBounds
public import P.Consequences.A.AffineNormalizationSupportBound
public import P.Consequences.S.ScaledSupportAndExponentialBounds
public import P.Consequences.I.IntegerPolynomialOrbitBounds
public import P.Consequences.S.SexticSquareValuesRadicalBound
public import P.Consequences.C.ComplexPointMinimalPolynomials
public import P.Consequences.C.ComplexConstructionHeightBounds
public import P.Consequences.C.ComplexLineDistanceNormalization
public import P.Consequences.C.CircleInversionRationalDistances
public import P.Consequences.P.ProjectiveHeightByCoordinateHeights
public import P.Consequences.G.GaloisConjugateLocalWeights
public import P.Consequences.B.BilinearEvaluationHeightBound
public import P.Consequences.L.LiftedAuxiliaryCountingEstimate
public import P.Consequences.T.TwentyPointInterpolationCurve
public import P.Consequences.R.ReflectedBezoutHeightLowerBound
public import P.Consequences.N.NonrootSelectionGaloisPairs
public import P.Consequences.R.RationalDistancesAndQuadraticFields
public import P.Consequences.R.RationalDistanceHeightViaConjugation
public import P.Consequences.C.ComplexConjugateEquationLocus
public import P.Consequences.B.BilinearFormRationalDistanceBound
public import P.Consequences.C.ComplexAffineDistanceNormalization
public import P.Consequences.F.FivePointCurveDistanceReduction
public import P.Consequences.C.ComplexToEuclideanDistanceBounds
public import P.Consequences.E.EuclideanPlaneComplexTransfer
public import P.Consequences.R.RationalDistanceFinitenessFromTwoCenters
public import P.Consequences.V.VanishingPolynomialsFromPointCounts
public import P.Consequences.E.EmptySubballsFromPointCounts
public import P.Consequences.S.SquareProductPairSupport
public import P.Consequences.S.SquareRootExtensionBound
public import P.Consequences.N.NormFormPolynomialBounds
public import P.Consequences.G.GaussianRationalPointBounds
public import P.Consequences.F.FourPointRationalDistanceReduction
public import P.Consequences.E.ExistenceOfUniformHeightBounds
public import P.Consequences.R.RationalDistanceSetsOffCurves
public import P.Consequences.R.RationalDistanceSetReductions
public import P.Consequences.B.BoundedBivariatePolynomialFiniteness
public import P.Consequences.N.NodalInterpolationHeightBounds
public import P.Consequences.P.PairedSupportPlaceBounds
public import P.Consequences.T.TwentyPointRationalDistanceExample

public section

namespace ArithmeticResults.HomogeneousMap

open NumberField ArithmeticCore.V.Vojta

private theorem polynomial_bounds_of_growth {G : ℕ → ℕ} (hG : Good G) : HoldsForAllHigherIterates G 2 ArithmeticHeightEstimates2 :=
  arithmetic_estimates_above_two root_height_le_of_coeff_bound small_height_solution_of_solvable coeff_height_linear_prod_le
    bezout_coefficients_bound derive_paired_polynomial_bounds derive_polynomial_divisor_bound
    minpoly_height_bound derive_separable_rational_cover bounded_algebraic_finite composition_height_bound hG

section Enumerates

variable {C : ℕ → ℕ → ℕ → ℕ → ℕ}

private theorem first_derived_bounds (hC : NormalizedDiscriminantPolyBound C) :
    (MonicPowerfulValueObstruction (polynomialRigidityBound C) ∧ EventualConsecutiveSquares (polynomialRigidityBound C 2)) ∧
      MonicPowerValueRigidity (polynomialRigidityBound C) ∧
        SeparableSquareValueObstruction (polynomialRigidityBound C) ∧ CubicSquareProgressionObstruction (polynomialRigidityBound C 3) :=
  polynomial_rigidity_of_discr_bound falling_factorial_height_bound small_root_avoidance_bound
      derive_mahler_bound_of_balance derive_primitive_value_bound
    derive_powerful_and_square_bounds derive_monic_power_rigidity derive_square_and_cubic_bounds hC

theorem square_rigidity_of_normalized_bound (hC : NormalizedDiscriminantPolyBound C) : EventualConsecutiveSquares
    (polynomialRigidityBound C 2) := (first_derived_bounds hC).1.2

theorem powerful_values_of_normalized_bound (hC : NormalizedDiscriminantPolyBound C) :
    MonicPowerfulValueObstruction (polynomialRigidityBound C) := (first_derived_bounds hC).1.1

theorem power_rigidity_of_normalized_bound (hC : NormalizedDiscriminantPolyBound C) : MonicPowerValueRigidity
    (polynomialRigidityBound C) :=
  (first_derived_bounds hC).2.1

theorem separable_squares_of_normalized_bound (hC : NormalizedDiscriminantPolyBound C) :
    SeparableSquareValueObstruction (polynomialRigidityBound C) := (first_derived_bounds hC).2.2.1

theorem nonsquare_values_of_normalized_bound (hC : NormalizedDiscriminantPolyBound C) :
    NonsquareValueObstruction fun r => (r + 1) * (polynomialRigidityBound C r + 1) :=
  nonsquare_bound_of_separable_bound ((envelope_is_growth_function C).1.iterate _) (separable_squares_of_normalized_bound hC)

theorem cubic_progression_of_normalized_bound (hC : NormalizedDiscriminantPolyBound C) :
    CubicSquareProgressionObstruction (polynomialRigidityBound C 3) :=
  (first_derived_bounds hC).2.2.2

end Enumerates

private theorem paired_field_bounds_of_degree_bound {A : ℕ → ℕ → ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {g : ℕ}
    (hF : Module.finrank ℚ F ≤ g) (hL : UniformFixedFieldGapBound F (growthIterate (jump2 (jump2 (uniformParameterBound A))) 2) g) :
    EventualPrimitivePrimeBound F g (orbitPrimeThreshold A g) ∧ EventualSimplePrimitivePrimeBound F g (orbitPrimeThreshold A g) :=
  have hT := polynomial_bounds_of_growth (envelope_is_growth_function A).jump2.jump2
  orbit_prime_bounds_of_fixed_gap eval_height_le_of_coeff_bound root_height_le_of_coeff_bound derive_field_truncated_count_bound
    exists_supported_places_cover (iterated_preimages_of_level_set_bound many_firstHit_points)
    (simple_preimage_growth_of_level_points exists_simple_root_of_exact_level) exists_coprime_simple_preimage_factor
    lift_separable_eval_bound wandering_support_bound preperiodic_reduction_bound hT
    (orbit_estimates_above_five exists_bounded_valuation_support log_mulHeightBound_le composition_height_bound
      bounded_dehomogenize derive_homogeneous_bezout_bounds derive_height_bound_from_entropy wandering_orbit_height_bound
      iterate_nonvanishing_of_pos_degree derive_iterate_fiber_poly_bound projective_preimage_support_bound coprime_factor_support_bound
      (envelope_is_growth_function A) hT) hF hL

theorem orbit_bound_of_fixed_field_height {F : Type} [Field F] [NumberField F] {C : ℕ → ℕ → ℕ → ℕ}
    (h : FixedFieldPolynomialHeightBound F C) : FixedFieldPrimitivePrimeBound F (orbitPrimeThreshold fun e H _ n => C e H n) :=
  fun g hF => (paired_field_bounds_of_degree_bound hF (uniform_gap_of_fixed_field_bound h (envelope_le_iterated_double_jump _ 2) g)).1

theorem companion_bound_of_fixed_field_height {F : Type} [Field F] [NumberField F] {C : ℕ → ℕ → ℕ → ℕ}
    (h : FixedFieldPolynomialHeightBound F C) : FixedFieldSimplePrimitiveBound F (orbitPrimeThreshold fun e H _ n => C e H n) :=
  fun g hF => (paired_field_bounds_of_degree_bound hF (uniform_gap_of_fixed_field_bound h (envelope_le_iterated_double_jump _ 2) g)).2

theorem uniform_field_bounds_of_linear_discr {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : LinearDiscriminantPolynomialBound A) :
    UniformOrbitPrimeBounds (orbitPrimeThreshold A) :=
  fun _ _ _ _ hF => paired_field_bounds_of_degree_bound hF.1 (uniform_gap_of_linear_discr_bound h
      (envelope_le_iterated_double_jump A 2) hF)

theorem primitive_divisors_of_rat_height {C : ℕ → ℕ → ℕ → ℕ} (h : FixedFieldPolynomialHeightBound ℚ C) :
    IntegerOrbitPrimitivePrimeBound (orbitPrimeThreshold fun e H _ n => C e H n) :=
  integer_orbit_bound _ rat_height_numden_comparison (orbit_bound_of_fixed_field_height h)

theorem orbit_bound_of_linear_discr {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : LinearDiscriminantPolynomialBound A) (F : Type)
    [Field F] [NumberField F] :
    FixedFieldPrimitivePrimeBound F
      (orbitPrimeThreshold fun e H _ n => A e H (Module.finrank ℚ F) n * (1 + (discr F).natAbs)) :=
  orbit_bound_of_fixed_field_height (fixed_field_bound_of_linear_discr h F)

theorem companion_bound_of_linear_discr {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : LinearDiscriminantPolynomialBound A)
    (F : Type) [Field F] [NumberField F] :
    FixedFieldSimplePrimitiveBound F
      (orbitPrimeThreshold fun e H _ n => A e H (Module.finrank ℚ F) n * (1 + (discr F).natAbs)) :=
  companion_bound_of_fixed_field_height (fixed_field_bound_of_linear_discr h F)

theorem primitive_divisors_of_linear_discr {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : LinearDiscriminantPolynomialBound A) :
    IntegerOrbitPrimitivePrimeBound (orbitPrimeThreshold fun e H _ n => A e H 1 n) :=
  primitive_divisors_of_rat_height (rat_bound_of_linear_discr h)

private theorem complex_line_circle_bounds_of_radical {G : ℕ → ℕ} (hG : Good G) (hR : UniformHomogeneousRadicalBound
    (growthIterate G 0)) :
    HoldsForAllHigherIterates G 4 fun G' => ComplexLineDistanceBound G' ∧ ComplexCircleDistanceBound G' :=
  radical_consequences_above_four rat_height_numden_comparison root_height_le_of_coeff_bound sextic_square_value_bound
    constructible_minpoly_bound constructible_point_bounded derive_complex_line_bound
    circle_case_via_inversion hG hR

private theorem distance_reduction_of_linear_discr {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : LinearDiscriminantPolynomialBound A)
    {G : ℕ → ℕ} (hG : Good G)
    (hA : ∀ b, uniformParameterBound A b ≤ G b) : HoldsForAllHigherIterates G 8 ComplexExceptionalDistanceBound :=
  geometric_reduction_above_eight eval_height_le_of_coeff_bound rat_height_numden_comparison root_height_le_of_coeff_bound
    exists_bounded_valuation_support small_height_solution_of_solvable coeff_height_linear_prod_le log_mulHeightBound_le
    derive_field_truncated_count_bound derive_root_set_height_bound log_height_le_sum_coord_heights galois_twisted_height_bound
    bilinear_eval_height_bound combine_auxiliary_count_estimates interpolating_curve_exists
    derive_projective_height_lower_bound galois_pair_config_bound derive_quadratic_field_reduction
    derive_rational_distance_height_bound conjugate_locus_subset_line_or_circle rational_distance_config_bound
    derive_affine_distance_bound hG (polynomial_bounds_of_growth hG) fun _ _ _ _ hF =>
      uniform_gap_of_linear_discr_bound h (fun b => (hA b).trans (le_growth_iterate6 hG 2 b)) hF

theorem line_circle_bounds_of_radical {K : ℕ → ℕ → ℕ → ℕ} (h : HomogeneousRadicalWithDenominator K) :
    LineDistancePropagation (twelveTermAbsSum fun e H _ n => K e H n) ∧
      CircleDistancePropagation (twelveTermAbsSum fun e H _ n => K e H n) := by
  have hG := envelope_is_growth_function fun e H _ n => K e H n
  have h₁ := complex_line_circle_bounds_of_radical hG (uniform_radical_of_homogeneous_bound h fun g e he =>
    (le_uniform_parameter_bound (fun e H _ n => K e H n) he le_rfl le_rfl le_rfl).trans (le_growth_iterate6 hG 0 g))
    12 (by norm_num)
  exact ⟨(transfer_complex_curve_bounds _).1 h₁.1, (transfer_complex_curve_bounds _).2 h₁.2⟩

theorem off_curve_distances_of_linear_discr {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : LinearDiscriminantPolynomialBound A) :
    DistancesBoundedOffLineOrCircle (twelveTermAbsSum A) :=
  (config_bounds_from_complex _).1
    (distance_reduction_of_linear_discr h (envelope_is_growth_function A) (fun _ => le_rfl) 12 (by norm_num))

theorem line_circle_bounds_of_linear_discr {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : LinearDiscriminantPolynomialBound A) :
    LineDistancePropagation (twelveTermAbsSum fun e H _ n => 3 ^ A e H 1 n) ∧
      CircleDistancePropagation (twelveTermAbsSum fun e H _ n => 3 ^ A e H 1 n) :=
  line_circle_bounds_of_radical (homogeneous_radical_bound_of_linear h)

theorem plane_bounds_of_discr_and_radical {A : ℕ → ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ → ℕ → ℕ} (hA : LinearDiscriminantPolynomialBound A)
    (hK : HomogeneousRadicalWithDenominator K) :
    FewOutliersOrBoundedDistances (twelveTermAbsSum fun e H d n => A e H d n + K e H n) ∧
      FewOutliersOrBoundedCardinality (twelveTermAbsSum fun e H d n => A e H d n + K e H n) ∧
      BoundedDegreeVanishingPolynomial (twelveTermAbsSum fun e H d n => A e H d n + K e H n) ∧
      UniformPorosityBound (twelveTermAbsSum fun e H d n => A e H d n + K e H n) := by
  have hG := envelope_is_growth_function fun e H d n => A e H d n + K e H n
  refine distance_set_bounds_at_twelve constructible_point_bounded derive_weaker_curve_distance_bound
    config_bounds_from_complex lift_rational_distance_finiteness derive_vanishing_poly_of_count
    derive_empty_subball_of_count hG (complex_line_circle_bounds_of_radical hG (uniform_radical_of_homogeneous_bound hK fun g e he => ?_))
    (distance_reduction_of_linear_discr hA hG fun b => ?_)
  · exact ((Nat.le_add_left _ _).trans (le_uniform_parameter_bound (fun e H d n => A e H d n + K e H n) he
      le_rfl le_rfl le_rfl)).trans (le_growth_iterate6 hG 0 g)
  · unfold uniformParameterBound
    gcongr
    exact Nat.le_add_right _ _

theorem strong_plane_bound_of_discr_radical {A : ℕ → ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ → ℕ → ℕ} (hA : LinearDiscriminantPolynomialBound A)
    (hK : HomogeneousRadicalWithDenominator K) :
    BoundedOutliersOrBoundedDistances (twelveTermAbsSum fun e H d n => A e H d n + K e H n) := by
  have hG := envelope_is_growth_function fun e H d n => A e H d n + K e H n
  have hF := complex_line_circle_bounds_of_radical hG (uniform_radical_of_homogeneous_bound hK fun g e he =>
    ((Nat.le_add_left _ _).trans (le_uniform_parameter_bound (fun e H d n => A e H d n + K e H n) he
      le_rfl le_rfl le_rfl)).trans (le_growth_iterate6 hG 0 g))
  have hC := distance_reduction_of_linear_discr hA hG fun b => by
    unfold uniformParameterBound
    gcongr
    exact Nat.le_add_right _ _
  have h₈ := hF 8 (by norm_num)
  exact (HoldsForAllHigherIterates.exists_power_series_correction hG 8 fun _ l => config_curve_from_complex _
    (combine_curve_distance_bounds _ _ l
      (constructible_point_bounded _ _ (lift_between_iterated_jumps hG (by norm_num : 7 < 8))) h₈.1 h₈.2
      (hC 8 le_rfl))) 12 (by norm_num)

theorem plane_bounds_of_linear_discr {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hA : LinearDiscriminantPolynomialBound A) :
    FewOutliersOrBoundedDistances (twelveTermAbsSum fun e H d n => A e H d n + 3 ^ A e H 1 n) ∧
      FewOutliersOrBoundedCardinality (twelveTermAbsSum fun e H d n => A e H d n + 3 ^ A e H 1 n) ∧
      BoundedDegreeVanishingPolynomial (twelveTermAbsSum fun e H d n => A e H d n + 3 ^ A e H 1 n) ∧
      UniformPorosityBound (twelveTermAbsSum fun e H d n => A e H d n + 3 ^ A e H 1 n) :=
  plane_bounds_of_discr_and_radical hA (homogeneous_radical_bound_of_linear hA)

theorem strong_plane_bound_of_linear_discr {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hA : LinearDiscriminantPolynomialBound A) :
    BoundedOutliersOrBoundedDistances (twelveTermAbsSum fun e H d n => A e H d n + 3 ^ A e H 1 n) :=
  strong_plane_bound_of_discr_radical hA (homogeneous_radical_bound_of_linear hA)

theorem derive_four_point_exception_bounds {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : SubsetPlaceVojtaBound B C) :
    RationalFourPointExceptionalBound (twelveTermAbsSum fun e _ d _ => B e + C e d) ∧
      RealFourPointExceptionalBound (twelveTermAbsSum fun e _ d _ => B e + C e d) ∧
      UnitSquareExceptionalBound (twelveTermAbsSum (fun e _ d _ => B e + C e d) 1) :=
  have h₁ := four_point_bound_of_ideal_height rat_height_numden_comparison exists_bounded_valuation_support
    minpoly_height_bound composition_height_bound integer_model_bounds log_height_le_sum_coord_heights
    inverse_difference_height_bound pair_support_bound square_product_pair_bound
    square_root_point_bound norm_form_polynomial_bound gaussian_rational_points_bound h
  ⟨h₁, derive_real_and_square_exceptions _ h₁⟩

theorem computable_derived_constants {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable (polynomialRigidityBound A) ∧ Computable (orbitPrimeThreshold A) ∧ Computable (twelveTermAbsSum A) :=
  have hE := computable_cumulative_bound A hA
  have hI := computable_growth_iterates
  ⟨(hI _ hE).1 5, (hI _ (hI _ (hI _ hE).2).2).1 9, (hI _ hE).1 12⟩

end ArithmeticResults.HomogeneousMap
