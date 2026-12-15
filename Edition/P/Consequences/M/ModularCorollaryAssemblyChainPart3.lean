/- Reading edition
Assembles previously established results on the j‑function, modular polynomials,
uniformization, isogeny criteria and auxiliary certificates into corollaries giving height
bounds for one or two elliptic curves over number fields.
-/

module
public import P.Consequences.S.SmallMultiplesOfModularMatricesPart3
public import P.Consequences.N.NonintegralJCriterionAndCMExamplePart3
public import P.Consequences.W.WeightedNormProductComparisonPart3
public import P.Consequences.M.ModularInvariantPolynomialWrappersPart3
public import P.Consequences.P.PrimeFieldLinearSubgroupAlternativesPart3
public import P.Consequences.B.BoundedMatrixLiftLowerBoundPart3
public import P.Consequences.R.RationalWeightsAndCountingEstimatesPart3
public import P.Consequences.S.SmallPrimeWithDegreeOneIdealPart3
public import P.Consequences.J.JRadicalHeightBoundWrappersPart3
public import P.Consequences.H.HeckeRepresentativesAndModularPolynomialsPart3
public import P.Consequences.T.TorsionProductsAndLargeImage
public import P.Consequences.J.JInvariantCorePropertiesBundlePart3
public import P.Consequences.E.ExceptionalPrimeHeightReductionsPart2
public import P.Consequences.S.SingleAndPairedJHeightEstimatesPart2
public import P.Consequences.E.ExplicitHeightConductorBoundsPart3
public import P.Consequences.H.HeckeOrbitAndLocalOrderEstimatesPart2
public import P.Consequences.S.SingleAndPairedJHeightAssemblyPart3
public import P.Consequences.F.FiniteMatrixFourierIdentitiesPart3
public import P.Consequences.P.PowerSeriesProductDerivativePart3
public import P.Consequences.P.PuiseuxRootValuationBoundPart3
public import P.Consequences.P.PairedTorsionEvaluationAssemblyPart2
public import P.Consequences.A.AlgebraicityOfPeriodMultipliersPart3
public import P.Consequences.C.ConjugationOfPeriodLatticeInvariantsPart3
public import P.Consequences.P.PeriodLatticeMapAndFixedPointBoundsPart3
public import P.Consequences.G.GaloisActionOnAffineCoordinatesPart3
public import P.Consequences.P.PrimeBoundAtIntegralJPart3
public import P.Consequences.P.PeriodBoundAndGeometricTorsionIdentity
public import P.Consequences.L.LocalToGlobalHeightEstimatePart3
public import P.Consequences.P.PositiveWeightsAndTwistedFormsPart2
public import P.Consequences.O.OrbitPolynomialQExpansionIntegralityPart3
public import P.Consequences.S.SmallFamilyMatrixAgreementRigidityPart3
public import P.Consequences.C.CyclotomicTorsionActionConsequencePart2
public import P.Consequences.K.KroneckerCongruenceFromHeckePart3
public import P.Consequences.F.FrickeAndWeierstrassRelationsPart3
public import P.Consequences.C.ComplexWeierstrassPeriodExistence
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers
public import P.Consequences.L.LargePrimeLocalEstimateAssembly
public import P.Consequences.I.IntertwinedTorsionPairPrimeBound

@[expose] public section

namespace ArithmeticResults

theorem j_invariant_core_facts : jSurjectiveOrbits ∧ jRamificationOrder ∧ jLogGrowth ∧ latticeJEqJ ∧
    jIntegralExpansion ∧ stabilizerCard :=
  j_invariant_full_properties

theorem modular_function_polynomial_in_j : orbitPolynomialIntegral :=
  orbit_polynomial_integral exists_polynomial_in_j

theorem modular_polynomial_facts : weierstrassPTransform ∧ frickeInvariance ∧ frickeIntegralExpansion ∧
    frickeGaloisAction ∧ frickeRelations ∧
    wpDifferenceUnits ∧ frickeFirstCoeffDifference :=
  fricke_and_wp_properties_of_orbits modular_function_polynomial_in_j j_invariant_core_facts.1 j_invariant_core_facts.2.2.2.1

theorem exists_auxiliary_data_large_prime : AuxiliaryFunctionExists :=
  twisted_form_construction matrix_fourier_identities modular_polynomial_facts.2.1 modular_polynomial_facts.2.2.1
      modular_polynomial_facts.2.2.2.1
    modular_polynomial_facts.2.2.2.2.2.1 j_invariant_core_facts.2.2.2.1 modular_polynomial_facts.2.2.2.2.1
        j_invariant_core_facts.1 j_invariant_core_facts.2.1
    exists_rational_weighted_truncation

theorem auxiliary_data_yields_certificate : PeriodCopiesToGoodApprox :=
  global_bound_of_hecke_orbit_data matrix_fourier_identities j_invariant_core_facts.1 j_invariant_core_facts.2.1
      j_invariant_core_facts.2.2.2.2.2
    weighted_norm_product_bound bounded_lift_count_lower_bound hecke_orbit_height_sum_bound
    weighted_sigma_log_sum_le j_invariant_core_facts.2.2.1

theorem exists_certificate_large_prime : LiftStatement := fun p _ t hp ht => by
  obtain ⟨N₀, m₀, c, F, h⟩ := exists_auxiliary_data_large_prime p t hp ht
  exact auxiliary_data_yields_certificate p t N₀ m₀ c F hp ht h

theorem uniformization_group_hom : ComplexUniformization3 :=
  uniformization_of_wp_fibers weierstrassP_surjective_and_fibers

theorem modular_relation_over_number_field : PairedTorsionEvaluationData :=
  paired_torsion_data_of_modular_inputs exists_complex_weierstrass_periods uniformization_group_hom geometric_torsion_product_identity
    weierstrassP_surjective_and_fibers (consequence_of_cyclotomic_action uniformization_group_hom geometric_torsion_product_identity)
    j_invariant_core_facts.2.2.2.2.1 modular_function_polynomial_in_j modular_polynomial_facts.2.1 modular_polynomial_facts.2.2.1
    modular_polynomial_facts.2.2.2.2.2.1 j_invariant_core_facts.1 j_invariant_core_facts.2.2.2.1 exists_bivariate_polynomial_in_j

theorem modular_polynomial_transformation : kroneckerCongruence :=
  kronecker_congruence modular_polynomial_facts.2.1 modular_polynomial_facts.2.2.1 modular_polynomial_facts.2.2.2.1

theorem isogeny_criterion_large_prime : LargePrimeGaloisImageReduction :=
  lattice_map_bound_of_fixed_point_j nonsquare_fixed_point_j_integral j_invariant_core_facts.2.2.2.1 exists_complex_weierstrass_periods
    weierstrassP_surjective_and_fibers (prime_bound_of_integral_j geometric_torsion_product_identity)

theorem relation_of_isogeny_condition : IsogenyOfBaseFieldLatticeMap :=
  galois_transfer_of_periods_and_fibers exists_complex_weierstrass_periods weierstrassP_surjective_and_fibers

theorem single_curve_height_bound : ExceptionalJPrimeSumBound :=
  local_estimate_of_fricke_and_torsion modular_relation_over_number_field local_to_global_height_estimate gl_two_subgroup_alternatives
    geometric_torsion_product_identity modular_polynomial_facts.2.1 modular_polynomial_facts.2.2.1 modular_polynomial_facts.2.2.2.1
    modular_polynomial_facts.2.2.2.2.1 modular_polynomial_facts.2.2.2.2.2.1 modular_function_polynomial_in_j matrix_agreement_rigidity
    j_invariant_core_facts.1 j_invariant_core_facts.2.1 j_invariant_core_facts.2.2.2.1
        modular_polynomial_facts.2.2.2.2.2.2 puiseux_root_bound
    exists_polynomial_in_j exists_esymm_polynomial_in_j2 exists_bivariate_polynomial_in_j
    exists_matrix_with_small_multiples traceless_part_small_multiples exists_certificate_large_prime

theorem two_curve_height_bound : PairedJPrimeSumBound :=
  fricke_estimate_of_intertwined_actions modular_relation_over_number_field local_to_global_height_estimate modular_polynomial_facts.2.1
    modular_polynomial_facts.2.2.1 modular_polynomial_facts.2.2.2.1 modular_polynomial_facts.2.2.2.2.1
        modular_polynomial_facts.2.2.2.2.2.1
    modular_function_polynomial_in_j matrix_agreement_rigidity j_invariant_core_facts.1 j_invariant_core_facts.2.1
        j_invariant_core_facts.2.2.2.1
    modular_polynomial_facts.2.2.2.2.2.2 puiseux_root_bound exists_polynomial_in_j
    exists_esymm_polynomial_in_j2 exists_bivariate_polynomial_in_j exists_matrix_with_small_multiples
    traceless_part_small_multiples exists_certificate_large_prime

end ArithmeticResults
