/- Reading edition
Assembles previously established results on the j‑function, modular polynomials,
uniformization, isogeny criteria and auxiliary certificates into corollaries giving height
bounds for one or two elliptic curves over number fields.
-/

module
public import P.Consequences.S.SmallMultiplesOfModularMatrices
public import P.Consequences.N.NonintegralJCriterionAndCMExample
public import P.Consequences.W.WeightedNormProductComparison
public import P.Consequences.M.ModularInvariantPolynomialWrappers
public import P.Consequences.P.PrimeFieldLinearSubgroupAlternatives
public import P.Consequences.B.BoundedMatrixLiftLowerBound
public import P.Consequences.R.RationalWeightsAndCountingEstimates
public import P.Consequences.S.SmallPrimeWithDegreeOneIdeal
public import P.Consequences.J.JRadicalHeightBoundWrappers
public import P.Consequences.H.HeckeRepresentativesAndModularPolynomials
public import P.Consequences.T.TorsionProductsAndLargeImage
public import P.Consequences.J.JInvariantCorePropertiesBundle
public import P.Consequences.E.ExceptionalPrimeHeightReductions
public import P.Consequences.S.SingleAndPairedJHeightEstimates
public import P.Consequences.E.ExplicitHeightConductorBounds
public import P.Consequences.H.HeckeOrbitAndLocalOrderEstimates
public import P.Consequences.S.SingleAndPairedJHeightAssembly
public import P.Consequences.F.FiniteMatrixFourierIdentities
public import P.Consequences.P.PowerSeriesProductDerivative
public import P.Consequences.P.PuiseuxRootValuationBound
public import P.Consequences.P.PairedTorsionEvaluationFromModularData
public import P.Consequences.A.AlgebraicityOfPeriodMultipliers
public import P.Consequences.C.ConjugationOfPeriodLatticeInvariants
public import P.Consequences.P.PeriodLatticeMapAndFixedPointBounds
public import P.Consequences.G.GaloisActionOnAffineCoordinates
public import P.Consequences.P.PrimeBoundAtIntegralJ
public import P.Consequences.P.PeriodBoundAndGeometricTorsionIdentity
public import P.Consequences.L.LocalToGlobalHeightEstimate
public import P.Consequences.P.PositiveWeightsAndTwistedForms
public import P.Consequences.O.OrbitPolynomialQExpansionIntegrality
public import P.Consequences.S.SmallFamilyMatrixAgreementRigidity
public import P.Consequences.C.CyclotomicActionFromUniformization
public import P.Consequences.K.KroneckerCongruenceFromHecke
public import P.Consequences.F.FrickeAndWeierstrassRelations
public import P.Consequences.C.ComplexWeierstrassPeriodExistence
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers
public import P.Consequences.L.LocalEstimateFromFrickeAndTorsion
public import P.Consequences.F.FrickeEstimateFromIntertwinedActions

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
