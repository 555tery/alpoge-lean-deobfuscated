/- Reading edition
Assuming a Jacobian bound and an integral point count, derives four results on binary
polynomials. They exclude exact image ℕ on ℤ², give sparsity for bounded-below
polynomials, classify Cantor pairings and rule out integer pairing.
-/

module
public import P.Arithmetic.I.IteratedPartialDerivativeBounds
public import P.Arithmetic.P.PowerSavingClosureProperties
public import P.Arithmetic.D.DyadicCountingAssembly
public import P.Arithmetic.D.DerivativeLowerBoundIntegerCount
public import P.Arithmetic.U.UniformWeightedEdgeApproximation
public import P.Arithmetic.R.RootMultiplicityDerivativeBounds
public import P.Arithmetic.E.EdgeLowerBoundsAwayFromRoots
public import P.Arithmetic.M.MonomialDominationAcrossRegions
public import P.Arithmetic.S.SparseCountsFromMonomialDomination
public import P.Arithmetic.Q.QuadraticBinaryPolynomialTrichotomy
public import P.Arithmetic.O.OddEdgeRootsAndNegativeValues
public import P.Arithmetic.L.LatticeStripCountsForAlgebraicSlopes
public import P.Arithmetic.P.PowerRegionDerivativeCounting
public import P.Arithmetic.W.WeightedRootMultiplicityCases
public import P.Arithmetic.T.TwoThirdsWeightDoubleRoot
public import P.Arithmetic.T.ThreePointExclusionForCuspPerturbations
public import P.Arithmetic.E.EdgeCountingFromThreePointExclusion
public import P.Arithmetic.D.DerivativeBoundsForDyadicStripCounts
public import P.Arithmetic.Q.QuadraticEdgeRootDichotomy
public import P.Arithmetic.A.AffineOffsetAndHeightBootstrapping
public import P.Arithmetic.D.DerivativeControlOfHorizontalSeparation
public import P.Arithmetic.D.DyadicScalingAndLinearRegionEstimates
public import P.Arithmetic.T.TrailingZeroSliceQuadraticForm
public import P.Arithmetic.E.EdgeMultiplicityUnderVariableSwap
public import P.Arithmetic.P.PowerRegionInversionUnderSwap
public import P.Arithmetic.P.PolynomialAutomorphismTransport
public import P.Arithmetic.E.EdgeRootAlternativesByReciprocalSwap
public import P.Arithmetic.W.WeightedShearAndEdgeMultiplicity
public import P.Arithmetic.R.ReciprocalWeightEdgeMultiplicityBound
public import P.Arithmetic.P.PowerShearRegionReduction
public import P.Arithmetic.R.RationalEdgeRootInductionBySwapping
public import P.Arithmetic.S.SectorConclusionByInduction
public import P.Arithmetic.F.FirstQuadrantRegionAssembly
public import P.Arithmetic.S.SignedQuadrantReduction
public import P.Arithmetic.I.IntegralParametrizationOutsideFiniteSet
public import P.Arithmetic.C.CurveCoordinateHeightBounds
public import P.Arithmetic.C.CurveValueSqrtCounting
public import P.Arithmetic.L.LatticeCollisionsForLinearSlices
public import P.Arithmetic.Q.QuadraticNormJacobiCharacter
public import P.Arithmetic.D.DirichletCharacterReciprocalSumBound
public import P.Arithmetic.P.PrimePowerLogarithmSieveBound
public import P.Arithmetic.S.SparseValuesOfSpecialForms
public import P.Arithmetic.N.NaturalValuesMissedByLandauBounds
public import P.Arithmetic.I.IntegralSectionsAndLowerBoundedValues
public import P.Arithmetic.N.NaturalRangeObstructionFromSparseValues
public import P.Arithmetic.S.SublinearCountOfMissedSectionValues
public import P.Arithmetic.N.NaturalPairAvoidingPolynomialCurves
public import P.Arithmetic.B.BinaryValueBijectionReduction
public import P.Arithmetic.D.DegreeBoundForBijectivePolynomials
public import P.Arithmetic.Q.QuadraticCaseNormalization
public import P.Arithmetic.Q.QuadraticPairingBijectionCoefficients
public import P.Arithmetic.R.RealToRationalPolynomialProjection

@[expose] public section

namespace ArithmeticCore.Deduction2.BinaryValues2

theorem packingReductions : PackingReductionLemmas where
  jacobian_implies_deriv_bounds := jacobian_implies_deriv_bounds
  powerSaving_closure := powerSaving_closure
  power_saving_of_dyadic_bounds := power_saving_of_dyadic_bounds
  poly_deriv_lower_count := poly_deriv_lower_count
  uniform_weighted_edge_approx := uniform_weighted_edge_approx
  root_deriv_lower_bound := root_deriv_lower_bound
  away_root_bound_of_edge_approx := away_root_bound_of_edge_approx
  domination_of_away_root_bound := domination_of_away_root_bound
  weighted_lattice_count := weighted_lattice_count
  quadratic_case_trichotomy := quadratic_case_trichotomy
  even_edge_mult_of_edge_approx := even_edge_mult_of_edge_approx
  algebraic_slope_strip_count := algebraic_slope_strip_count
  assemble_power_region_count := assemble_power_region_count
  weighted_root_multiplicity_cases := weighted_root_multiplicity_cases
  second_partial_of_two_thirds_double_root := second_partial_of_two_thirds_double_root
  three_point_cusp_value_bound := three_point_cusp_value_bound
  edge_count_of_three_point_exclusion := edge_count_of_three_point_exclusion
  assemble_irrational_line_count := assemble_irrational_line_count
  quadratic_edge_root_dichotomy := quadratic_edge_root_dichotomy
  derive_affine_offset_estimates := derive_affine_offset_estimates
  horizontal_gap_of_partial_bounds := horizontal_gap_of_partial_bounds
  assemble_scaled_affine_line_estimate := assemble_scaled_affine_line_estimate
  trailing_zero_quadratic_form := trailing_zero_quadratic_form
  swap_preserves_edge_multiplicity := swap_preserves_edge_multiplicity
  swap_power_region_containment := swap_power_region_containment
  transport := coordinate_change_transport2
  assemble_edge_root_alternatives := assemble_edge_root_alternatives
  exists_shear_with_trailing_degree := exists_shear_with_trailing_degree
  reciprocal_edge_multiplicity_bound := reciprocal_edge_multiplicity_bound
  power_region_reduction := power_region_reduction
  assemble_edge_root_induction := assemble_edge_root_induction
  all_sectors_conclusion := all_sectors_conclusion
  assemble_first_quadrant_alternative := assemble_first_quadrant_alternative
  assemble_four_quadrants := assemble_four_quadrants
  parameter := integral_parametrization_cofinite
  curve_height_bound := curve_height_bound
  curve_value_sqrt_count := curve_value_sqrt_count
  assemble_lattice_obstructions := assemble_lattice_obstructions
  quadratic_norm_character_exists := quadratic_norm_character_exists
  admissible_reciprocal_sum_bound := admissible_reciprocal_sum_bound
  count_bound_from_prime_power_sieve := count_bound_from_prime_power_sieve
  few_values_of_special_form := few_values_of_special_form
  exists_missing_nat_of_landau_bound := exists_missing_nat_of_landau_bound
  assemble_bounded_below_value_cases := assemble_bounded_below_value_cases
  natural_range_obstruction := natural_range_obstruction
  section_coverage_of_sparse_count := section_coverage_of_sparse_count
  exists_nat_pair_avoiding_curves := exists_nat_pair_avoiding_curves
  assemble_bijection_obstructions := assemble_bijection_obstructions
  total_degree_le_two_of_bijection := total_degree_le_two_of_bijection
  quadratic_case_reduction := quadratic_case_reduction
  quadratic_bijection_coefficients := quadratic_bijection_coefficients
  real_case_of_rational_case := real_case_of_rational_case

theorem binary_values_and_pairings_from_estimates (J : BinaryJacobianDeterminantBound) (K : IntegralPointBoundOffPolynomialCurves) : BinaryRangeNeNaturals ∧ sourceFewIfBelow ∧ PairingUnique2 ∧ NoIntPairing2 :=
  packingReductions.binary_values_and_pairings_from_estimates J K

end ArithmeticCore.Deduction2.BinaryValues2
