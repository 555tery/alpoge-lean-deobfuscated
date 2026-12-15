/- Reading edition
Assembles modular polynomial and j-invariant facts into prime bounds for one and two
curves over number fields, then derives large-prime reduction and isogeny criteria plus a
conditional uniform consequence.
-/

module
public import P.Consequences.E.ExceptionalPrimeBoundCorollariesPart2
public import P.Consequences.J.JointConclusionsAssemblyPart2
public import P.Consequences.E.ExplicitHeightConductorBoundsPart3
public import P.Consequences.S.SingleAndPairedJHeightEstimatesPart2

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem single_and_two_curve_prime_bounds : ExceptionalPrimeFourthRootBound ∧ TorsionPrimeFourthRootBound :=
  auxiliary_data_implies_joint_conclusions modular_polynomial_transformation puiseux_root_bound exists_matrix_with_small_multiples
    traceless_part_small_multiples prime_diagonal_modular_polynomial modular_function_polynomial_in_j
    exists_bivariate_polynomial_in_j exists_esymm_polynomial_in_j2 modular_polynomial_facts.2.2.2.2.2.1
    matrix_agreement_rigidity j_invariant_core_facts.1 j_invariant_core_facts.2.1 j_invariant_core_facts.2.2.2.1
        modular_polynomial_facts.2.1
    modular_polynomial_facts.2.2.1 modular_polynomial_facts.2.2.2.1 modular_polynomial_facts.2.2.2.2.1 modular_relation_over_number_field
    local_to_global_height_estimate exists_small_prime_with_norm_eq gl_two_subgroup_alternatives geometric_torsion_product_identity
    exists_certificate_large_prime

theorem large_prime_certificate_exists : LiftStatement :=
  exists_certificate_large_prime

theorem single_curve_prime_bound : ExceptionalPrimeFourthRootBound :=
  single_and_two_curve_prime_bounds.1

theorem two_curve_prime_bound : TorsionPrimeFourthRootBound :=
  single_and_two_curve_prime_bounds.2

theorem large_prime_reduction_property : LargeGaloisImageOfHeightRadicalBound :=
  combine_single_jHeight_estimates (jHeight_from_truncated_prime_sum j_height_bound_of_abc_field)
    single_curve_height_bound single_curve_prime_bound

theorem isogeny_of_large_prime_condition : IsogenyOfHeightRadicalAndTorsion :=
  combine_pair_jHeight_estimates large_prime_reduction_property two_curve_prime_bound
    two_curve_height_bound (pair_jHeight_from_truncated_prime_sum logRadical_j_div_1728_bound)
    isogeny_criterion_large_prime relation_of_isogeny_condition

theorem uniform_bounds_of_abc_family : SLContainmentImpliesFullImage → ∀ A : ℕ → ℕ, (∀ d, FieldInequalityAt d (1 / 100) (A d)) →
    NumberFieldFullImageBound (conductorBoundConstant A) ∧ RationalFullImageBound (conductorBoundConstant A 1 1) :=
  explicit_height_conductor_bounds large_prime_reduction_property

end ArithmeticResults
