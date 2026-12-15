/- Reading edition
Combines complex uniformization and lattice period bounds to establish a geometric torsion
product identity and derives families of arithmetic estimates under additional height
hypotheses.
-/

module

public import P.Consequences.T.TorsionProductsAndLargeImage
public import P.Consequences.A.AssemblyOfExceptionalImageEstimates
public import P.Consequences.F.FinitenessOfExceptionalJFromCounting
public import P.Consequences.C.ComputabilityOfExceptionalImageBounds
public import P.Consequences.C.ComplexTorsionProductFromPeriodBounds
public import P.Consequences.C.CountingRootsOfBoundedPolynomials
public import P.Consequences.I.IntegerPairInverseNormSumBound
public import P.Consequences.B.BoundedAnnihilatingPolynomialFromHeight
public import P.Consequences.E.ExceptionalJHeightFromJointEstimate
public import P.Consequences.L.LatticeDiscriminantViaGridEstimates
public import P.Consequences.D.DenominatorRadicalFromPoleOrders
public import P.Consequences.T.TransportOfComplexTorsionProductBounds
public import P.Consequences.T.TorsionProductDenominatorRadicalEstimate
public import P.Consequences.C.CoprimeInvariantsAndConductorSupport
public import P.Consequences.I.IntegralInvariantsFromRationalJHeight
public import P.Consequences.E.ExceptionalJHeightFromPlaceNormBounds
public import P.Consequences.C.ConductorExponentOfUnitInvariant
public import P.Consequences.G.GaloisDichotomyForExceptionalRadicals
public import P.Consequences.L.LargeRadicalImageFromInvariantPowers
public import P.Consequences.L.LargeRadicalImageFromDiscriminantBound

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

open StatementData

theorem torsion_product_of_period_bounds (hu : CompatiblePeriodPairExists) (hf : WeierstrassPFiberDescription)
    (hs : LatticePeriodLowerBound) :
    GeometricTorsionProductIdentity :=
  have hg := uniformization_of_wp_fibers hf
  have hn := discriminant_product_of_wp_fibers hf
  torsion_bound_via_complex_embedding point_op_comm_baseChange_map
    (torsion_points_from_closure isAlgebraic_of_finite_aut_stable) pTorsion_basis_of_card_sq
    (torsion_product_bounds_combined
      (product_lower_bound_of_cyclic_identity hu (uniformization_to_cyclic_identity hg hn prime_cyclic_overlattice_exists)
        lattice_discriminant_norm_bound hs)
      (torsion_structure_of_uniformization hu hg hn lattice_discriminant_scaling))

theorem arithmetic_estimate_of_period_bounds (hu : CompatiblePeriodPairExists) (hf : WeierstrassPFiberDescription)
    (hs : LatticePeriodLowerBound) : ExplicitExceptionalJRadicalBound :=
  have ht := torsion_product_of_period_bounds hu hf hs
  have hb := complex_product_bound_of_periods hu
    (uniformization_to_cyclic_identity (uniformization_of_wp_fibers hf) (discriminant_product_of_wp_fibers hf)
      prime_cyclic_overlattice_exists)
    (lattice_bound_of_integer_pair_sum integer_pair_inv_norm_sum_le) hs
  exceptional_radical_of_galois_cases exists_galois_representation exists_galois_extension_of_kernel ht
    invariant_line_or_contains_sl_two _
    (stable_cyclic_radical_of_product
      (torsion_reduction_of_galois_stability point_op_comm_baseChange_map cyclic_quantity_eq_of_generator_change)
          descended_torsion_product_bounds
      (embedded_product_bound_of_complex point_op_comm_baseChange_map _ hb)
      (torsion_radical_of_height_formulas vanishingOrder_product_formula))
    (torsion_field_radical_of_pole_orders
      (local_result_of_base_change_estimates point_op_comm_baseChange_map exists_extension_of_vanishing_order
          fixed_geometric_point_descends
        torsion_product_valuation_bounds ht)
      (radical_bound_of_pole_orders vanishingOrder_product_formula))

theorem four_bounds_of_joint_height (hr : ExplicitExceptionalJRadicalBound) (A : ℕ → ℕ → ℕ)
    (hA : ∀ d, UniformJointHeightEstimate d (1 / 3600) (A d 3599)) :
    ExceptionalJConductorHeightBound (exceptionalJHeightConstant A) ∧ UniformJHeightBound2 (linearHeightBound A) ∧
      ExceptionalJPolynomialBound (exceptionalJCoefficientBound A) ∧
      ExceptionalJCardinalityBound (exceptionalJCountBound A) :=
  have hb := exceptional_j_height_of_joint_estimate hr conductor_le_j_plus_twice_additive A hA
  have hh := exceptional_height_of_conductor_bound A hb
  have he := exceptional_polynomial_of_height (polynomial_bound_of_height_formulas vanishingOrder_product_formula) hh
  ⟨hb, hh, he, exceptional_count_of_polynomial bounded_polynomial_root_count he⟩

theorem four_bounds_of_periods_and_abc (hu : CompatiblePeriodPairExists) (hf : WeierstrassPFiberDescription)
    (hs : LatticePeriodLowerBound)
    (hz : UniformAbcImpliesJointEstimate) (hl : LocalRadicalOrderBound) (hp : GlobalInvariantHeightComparisons)
        (hj : ExceptionalJDiscriminantBound) :
    NumberFieldAbcImpliesExceptionalBounds := fun A hA =>
  four_bounds_of_joint_height (arithmetic_estimate_of_period_bounds hu hf hs) A
    (joint_estimate_of_number_field_abc hz hl hp hj hA)

theorem paired_bounds_of_four_bounds (h : NumberFieldAbcImpliesExceptionalBounds) : NumberFieldAbcImpliesIntegralBounds :=
  fun A hA =>
    have hs := integral_bounds_of_j_height_bound
      (conductor_support_zero_of_unit_bound conductor_le_one_of_unit_invariant) _ (h A hA).1
    ⟨hs, large_image_of_integral_bounds _ hs⟩

theorem paired_bounds_of_periods_and_abc (hu : CompatiblePeriodPairExists) (hf : WeierstrassPFiberDescription)
    (hs : LatticePeriodLowerBound) (hz : UniformAbcImpliesJointEstimate) (hl : LocalRadicalOrderBound) (hp :
        GlobalInvariantHeightComparisons)
    (hj : ExceptionalJDiscriminantBound) : NumberFieldAbcImpliesIntegralBounds :=
  paired_bounds_of_four_bounds (four_bounds_of_periods_and_abc hu hf hs hz hl hp hj)

theorem bound_of_periods_and_radical_estimates (hu : CompatiblePeriodPairExists) (hf : WeierstrassPFiberDescription)
    (hs : LatticePeriodLowerBound) (hi : AbcBoundImpliesGcdScaledBound) (hh : GcdScaledAbcImpliesRadicalPowerBound)
        (hm : MinimalModelCommonScaleBound)
    (hg : RadicalPowerImpliesInvariantPower) : NaturalAbcImpliesLargeRadicalImage := fun K hK =>
  large_image_of_invariant_power_bound rational_denominator_height_bounds (arithmetic_estimate_of_period_bounds hu hf hs) (K 82)
    (one_le_natural_abc_constant hK 82) (invariant_power_of_natural_abc hi hh hm hg hK)

end ArithmeticResults.EllipticArithmetic
