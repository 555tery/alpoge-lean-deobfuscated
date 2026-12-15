/- Reading edition
Combines bounds for orthogonal integer decompositions with parameter conversions and
assembles conditional implications involving fibre estimates, effective lifts and integral
point counts.
-/

module
public import P.Arithmetic.S.SphereEnergyAssembly
public import P.Arithmetic.E.EqualNormQuadrupleOrthogonality
public import P.Arithmetic.P.PrimitivePartFacts
public import P.Arithmetic.R.RelationEnergyFiberBound
public import P.Arithmetic.R.RelationalEnergyBasicFacts
public import P.Arithmetic.Q.QuadrupleCaseSplit
public import P.Arithmetic.D.DegenerateEnergyBound
public import P.Arithmetic.S.SumLeadEnergyCase
public import P.Arithmetic.T.ThirdDifferenceLeadEnergyCase
public import P.Arithmetic.F.FourthDifferenceLeadEnergyCase
public import P.Arithmetic.F.FourthMomentEnergyBound
public import P.Arithmetic.S.SphereEnergyLowerBound
public import P.Arithmetic.M.MomentInterpolation
public import P.Arithmetic.E.EnergyConstantAtLeastOne
public import P.Arithmetic.H.HigherMomentBound
public import P.Arithmetic.S.SphereSliceCountEpsilonBound
public import P.Arithmetic.G.GeneralSphereSetEnergyBound
public import P.Arithmetic.S.SphereCapCountingSetup
public import P.Arithmetic.D.DivisorCountForPositiveRealExponents
public import P.Arithmetic.S.SphereCapColoring
public import P.Arithmetic.E.ExplicitCapBoundFromPrimitive
public import P.Arithmetic.I.IntegerCapBoundFromReal
public import P.Arithmetic.C.CellRestrictionAndPolynomialEvaluation
public import P.Arithmetic.R.RationalFrameBoundsByPrimeSums
public import P.Arithmetic.S.SphereSystemTangentVectors
public import P.Arithmetic.S.SphereTangentMinorHeightScore
public import P.Arithmetic.S.SphereFibreHasNoPolynomialCurve
public import P.Arithmetic.S.SphereFibreDimension
public import P.Arithmetic.D.DimensionDropByOneEquation
public import P.Arithmetic.M.MaximalIdealHeightAndHypersurfaces
public import P.Arithmetic.P.PolynomialGraphIdealQuotients
public import P.Arithmetic.P.PrimitiveSphereCapThreshold
public import P.Arithmetic.C.CapConstantGrowthDomination
public import P.Arithmetic.C.CapCountMonotonicity
public import P.Arithmetic.C.CubicMomentGrowthAssembly
public import P.Arithmetic.D.DyadicDecompositionEighthMoment
public import P.Arithmetic.E.EighthMomentEnergyIdentity
public import P.Arithmetic.P.PartitionEighthMomentBound
public import P.Arithmetic.R.ReflectionMomentInvariance
public import P.Arithmetic.R.RepresentationCountMonotone
public import P.Arithmetic.L.LogarithmFactorAbsorption
public import P.Arithmetic.E.EpsilonCountConversion
public import P.Arithmetic.T.TorusIteratedIntegralForm
public import P.Arithmetic.G.GrowthLiftConstantBound
public import P.Arithmetic.S.SumAndCubeFiberCounting
public import P.Arithmetic.D.DyadicQuadrupleCoordinateBounds
public import P.Arithmetic.D.DivisorCountByPrimeFactorSplitting
public import P.Arithmetic.I.IntegralPointBoundFromCases
public import P.Arithmetic.R.RationalCaseCoverBound
public import P.Arithmetic.E.EllipticCaseCoverBound
public import P.Arithmetic.H.HigherGenusCaseCoverBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.ModularIndependence
open ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation ArithmeticCore.IntegralPointCounting2.LevelBounds
    ArithmeticCore.IntegralPointCounting2.SphereAdditiveEnergy

theorem count_bound_of_orthogonal_splits (C : ℝ → ℝ) (hP : orthogonalPairCountBound C) :
    sphereEnergyBound fun ε => 3 + 3 * C ε * 4 ^ ε :=
  sphere_energy_of_pair_count energy_relation_facts_hold (degenerate_energy_bound_holds relation_fiber_bound_holds
      energy_relation_facts_hold) cases (sum_lead_energy_bound_holds relation_fiber_bound_holds
      equal_norm_orthogonality_holds primitive_part_facts_hold)
    (third_diff_lead_energy_holds relation_fiber_bound_holds equal_norm_orthogonality_holds primitive_part_facts_hold
        energy_relation_facts_hold) (fourth_diff_lead_energy_holds relation_fiber_bound_holds
        equal_norm_orthogonality_holds primitive_part_facts_hold) C hP

theorem derived_bound_of_orthogonal_splits (C : ℝ → ℝ) (hP : orthogonalPairCountBound C) :
    sphereMomentBound fun ε => 3 + 3 * C ε * 4 ^ ε :=
  higher_moment_bound_holds fourth_moment_energy_bound_holds sphere_energy_lower_bound_holds moment_interpolation_holds _
      (energy_constant_ge_one_holds _ (count_bound_of_orthogonal_splits C hP))
    (count_bound_of_orthogonal_splits C hP)

theorem integer_bound_of_reciprocal_exponent (K : ℕ → ℕ) (hK : hyperplaneOrthogonalCountBound K) :
    sphereSumsetEnergyBound fun n => ⌈3 + 3 * (K ⌈1 / (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * 4 ^ (1 / ((n : ℝ) + 1))⌉₊ :=
  sphere_set_energy_bound_holds _ (count_bound_of_orthogonal_splits _ (plane_slice_count_bound_holds K hK))

theorem lift_bound_of_fibre_and_point_bounds (G G' : ℕ → ℕ) (lift : ArithmeticCore.V.Vojta.Lift G G') (fibre :
    ArithmeticResults.RelativeHeightBounds.UnrestrictedDenseHeightBound G)
    (saturated_of_lift_base : ArithmeticCore.IntegralPointCounting2.CellDecomposition.IntegralPointBound G) :
        ArithmeticCore.IntegralPointCounting2.SphereCaps.IntegerCapCountBound G' :=
  ArithmeticCore.IntegralPointCounting2.SphereCaps.cap_count_from_lift_of_inputs ArithmeticCore.IntegralPointCounting2.Pair.divisor_count_power_bound2 ArithmeticCore.IntegralPointCounting2.SphereCaps.cap_coloring_holds
    ArithmeticCore.IntegralPointCounting2.SphereCaps.explicit_cap_bound_holds ArithmeticCore.IntegralPointCounting2.SphereCaps.integer_cap_from_real_holds
    (ArithmeticCore.IntegralPointCounting2.CellDecomposition.cell_restriction_reduction ArithmeticCore.IntegralPointCounting2.Frames2.frame_place_bound_iff_prime_bound) ArithmeticCore.IntegralPointCounting2.SphereCaps.tangent_vectors_exist
    ArithmeticCore.IntegralPointCounting2.SphereCaps.height_score_lower_holds ArithmeticCore.IntegralPointCounting2.SphereCaps.no_polynomial_curve_on_fibre
    (ArithmeticCore.IntegralPointCounting2.SphereCaps.fibre_dim_le_one_holds ArithmeticCore.IntegralPointCounting2.CellDecomposition.dimension_le_one_of_adjoin_equation ArithmeticCore.IntegralPointCounting2.CellDecomposition.irreducible_hypersurface_dimension
      ArithmeticCore.IntegralPointCounting2.CellDecomposition.graph_ideal_prime_and_dimension)
    ArithmeticCore.IntegralPointCounting2.SphereCaps.primitive_cap_threshold_holds
        ArithmeticCore.IntegralPointCounting2.SphereCaps.cap_constant_dominated_holds
        ArithmeticCore.IntegralPointCounting2.SphereCaps.cap_count_mono_holds G G' lift fibre saturated_of_lift_base

theorem lift_bound_with_divisor_factor (K G' : ℕ → ℕ) (hP :
    ArithmeticCore.IntegralPointCounting2.SumCubeCounting.primitiveTernaryCountBound K)
    (lift : ArithmeticCore.V.Vojta.Lift (fun n => 8 * ArithmeticCore.IntegralPointCounting2.divisorBoundConstant n * K (2 * n + 1)) G') :
    ArithmeticCore.IntegralPointCounting2.SumCubeCounting.eighthMomentIntegralBound G' :=
  ArithmeticCore.IntegralPointCounting2.SumCubeCounting.cubic_moment_growth_bound_holds
    (ArithmeticCore.IntegralPointCounting2.SumCubeCounting.full_range_eighth_moment_holds ArithmeticCore.IntegralPointCounting2.SumCubeCounting.eighth_moment_energy_identity_holds ArithmeticCore.IntegralPointCounting2.SumCubeCounting.partition_eighth_moment_holds
      ArithmeticCore.IntegralPointCounting2.SumCubeCounting.reflection_moment_invariance_holds ArithmeticCore.IntegralPointCounting2.SumCubeCounting.count_mono_of_subset_holds ArithmeticCore.IntegralPointCounting2.SumCubeCounting.log_factor_absorption_holds)
    ArithmeticCore.IntegralPointCounting2.SumCubeCounting.epsilon_count_bound_holds
        ArithmeticCore.IntegralPointCounting2.SumCubeCounting.iterated_integral_form_holds
        ArithmeticCore.IntegralPointCounting2.SumCubeCounting.lift_seventh_power_bound _ G' lift
    (ArithmeticCore.IntegralPointCounting2.SumCubeCounting.sum_cube_fiber_bound_holds
        ArithmeticCore.IntegralPointCounting2.divisor_count_power_bound2
        ArithmeticCore.IntegralPointCounting2.SumCubeCounting.four_variable_cube_identity_and_bounds K hP)

theorem integral_point_bound_of_inputs : ArithmeticCore.IntegralPointCounting2.CoverCaseAnalysis.IntegralPointBoundFromCover :=
  ArithmeticCore.IntegralPointCounting2.CoverCaseAnalysis.integral_point_bound_from_cases ArithmeticCore.IntegralPointCounting2.CoverCaseAnalysis.rational_case_bound_holds
    ArithmeticCore.IntegralPointCounting2.CoverCaseAnalysis.elliptic_case_bound_holds ArithmeticCore.IntegralPointCounting2.CoverCaseAnalysis.higher_genus_case_holds

end ArithmeticCore.IntegralPointCounting2.ModularIndependence
