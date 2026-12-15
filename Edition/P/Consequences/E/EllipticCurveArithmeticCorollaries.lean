/- Reading edition
Assembles period and local radical bounds with uniform abc estimates to derive
consequences for j-invariants, exceptional denominators and large images.
-/

module

public import P.Consequences.P.PeriodAndHeightEstimateAssembly
public import P.Consequences.C.ComplexWeierstrassPeriodExistence
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers
public import P.Consequences.S.ShortestPeriodLowerBound
public import P.Consequences.E.EvenEisensteinRecurrenceFromWeierstrassPPart2
public import P.Consequences.A.AbcConsequencesPart2
public import P.Consequences.M.MinimalModelInvariantDivisibility
public import P.Consequences.M.MinimalIntegralModelOrderComparison
public import P.Consequences.N.NormalizedJHeightBounds
public import P.Consequences.E.ExceptionalJDiscriminantEstimate
public import P.Consequences.G.GlobalConductorEstimateFromHeightBounds
public import P.Consequences.A.AbcFamilyHeightBoundsDuplicate

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

open StatementData

theorem lattice_period_lower_bound : LatticePeriodLowerBound :=
  period_lower_bound even_eisenstein_recurrence

theorem local_radical_order_bound : LocalRadicalOrderBound :=
  local_bound_of_minimal_model_bound divAt_six_of_minimal_invariants

theorem uniform_abc_implies_j_height_bound : UniformAbcImpliesJHeightBound := fun hU =>
  (height_bounds_of_abc_family fun ε hε hε' d =>
    let ⟨A, hA⟩ := hU ε hε d
    ⟨A, disc_j_height_bound_of_aux d ε A hε hε' hA local_radical_order_bound invariant_bounds_of_normalized_j
      exceptional_j_discriminant_bound⟩).2

theorem period_based_arithmetic_estimate : ExplicitExceptionalJRadicalBound :=
  arithmetic_estimate_of_period_bounds exists_complex_weierstrass_periods weierstrassP_surjective_and_fibers lattice_period_lower_bound

theorem four_bounds_of_uniform_abc : NumberFieldAbcImpliesExceptionalBounds :=
  four_bounds_of_periods_and_abc exists_complex_weierstrass_periods weierstrassP_surjective_and_fibers lattice_period_lower_bound
    disc_j_height_bound_of_aux local_radical_order_bound invariant_bounds_of_normalized_j exceptional_j_discriminant_bound

theorem paired_bounds_of_uniform_abc : NumberFieldAbcImpliesIntegralBounds :=
  paired_bounds_of_four_bounds four_bounds_of_uniform_abc

theorem bound_of_invariant_power_estimates : NaturalAbcImpliesLargeRadicalImage :=
  bound_of_periods_and_radical_estimates exists_complex_weierstrass_periods weierstrassP_surjective_and_fibers lattice_period_lower_bound
    abc_bound_implies_gcd_scaled_bound gcd_scaled_abc_implies_radical_bound minimal_model_common_scale_bound
        invariant_power_of_radical_power

theorem exceptional_denominator_estimate : ExceptionalDenominatorBound :=
  exceptional_denominator_bound exists_complex_weierstrass_periods weierstrassP_surjective_and_fibers lattice_period_lower_bound

theorem exceptional_j_bounds_of_uniform : UniformImpliesExceptionalJBounds :=
  exceptional_j_bounds_of_uniform_abc exists_complex_weierstrass_periods weierstrassP_surjective_and_fibers lattice_period_lower_bound
    uniform_abc_implies_j_height_bound

theorem large_image_from_abc : AbcImpliesLargeImage :=
  large_image_of_abc exists_complex_weierstrass_periods weierstrassP_surjective_and_fibers lattice_period_lower_bound
    abc_implies_invariant_bound

end ArithmeticResults.EllipticArithmetic
