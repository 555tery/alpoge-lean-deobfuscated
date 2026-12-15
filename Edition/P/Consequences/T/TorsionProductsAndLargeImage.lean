/- Reading edition
Combines local torsion product estimates and complex uniformization results to derive
conditional exceptional denominator bounds, exceptional j-invariant bounds, and large
image conclusions.
-/

module

public import P.Consequences.T.TorsionDenominatorBoundAssembly
public import P.Consequences.A.AdicAbsoluteValueOnAlgebraicClosure
public import P.Consequences.N.NonarchimedeanSym2XValuationLaws
public import P.Consequences.W.WeierstrassAdditionDerivativeForm
public import P.Consequences.W.WeierstrassPAdditionByConstancy
public import P.Consequences.W.WeierstrassUniformizationAdditivity
public import P.Consequences.P.PrimePeriodCircleNormRecurrence
public import P.Consequences.L.LocalModelsForTorsionProductBounds
public import P.Consequences.C.CyclicIdentityProductLowerBound
public import P.Consequences.T.TorsionProductBoundCorollary
public import P.Consequences.L.LatticePTorsionEnumeration
public import P.Consequences.C.ConductorBoundFromJAndAdditivePrimes
public import P.Consequences.W.WeierstrassZerosAndDerivativeOrders
public import P.Consequences.O.OddIndexLatticeDiscriminantIdentity
public import P.Consequences.P.PTorsionTwoDimensionalBasis
public import P.Consequences.P.ProportionalityOfPeriodicMeromorphicFunctions
public import P.Consequences.G.GaloisDescentOfEllipticCurvePoints
public import P.Consequences.G.GaloisRepresentationOnTorsion
public import P.Consequences.H.HalfPeriodDerivativeProductIdentity
public import P.Consequences.W.WeierstrassHalfPeriodsAndDiscriminant
public import P.Consequences.E.ExceptionalJHeightAndFiniteness
public import P.Consequences.L.LatticeIndexAnnihilation
public import P.Consequences.O.OddPrimeTorsionDuplicationProduct
public import P.Consequences.F.FiniteGaloisExtensionFromKernel
public import P.Consequences.U.UniformizationCoordinateAddition
public import P.Consequences.W.WeierstrassAffineUniformization
public import P.Consequences.L.LatticeDiscriminantSeparationBound
public import P.Consequences.P.PrimeCyclicOverlattice
public import P.Consequences.L.LatticeDiscriminantScaling
public import P.Consequences.E.EllipticPointBaseChangeToAlgebraicClosure
public import P.Consequences.N.NonarchimedeanPointEstimates
public import P.Consequences.T.TruncatedXAdditionLawAssembly
public import P.Consequences.L.LocalBInvariantValuationEstimates
public import P.Consequences.N.NegLogMinMaxIdentities
public import P.Consequences.M.MixedTruncatedXAdditionCase
public import P.Consequences.L.LocalDuplicationAndTruncatedXProducts
public import P.Consequences.V.VanishingOrderProductFormula
public import P.Consequences.W.WeierstrassPrincipalPartLimits
public import P.Consequences.D.DenominatorSupportFromLocalOrders
public import P.Consequences.E.ExtensionOfNumberFieldVanishingOrders
public import P.Consequences.B.BaseChangeAndProductOrderAssembly
public import P.Consequences.C.ComplexTorsionBoundUnderEmbeddings
public import P.Consequences.L.LocalOrderWeightsToGlobalBound
public import P.Consequences.U.UniformizationCyclicIdentity
public import P.Consequences.B.BaseChangeEquivariance
public import P.Consequences.C.CyclicQuantityGeneratorIndependence
public import P.Consequences.G.GeometricTorsionValuationDescent
public import P.Consequences.G.GaloisStableTorsionReduction
public import P.Consequences.C.CyclicProductsUnderVariableChange
public import P.Consequences.R.RationalDenominatorAndHeightBounds
public import P.Consequences.C.CoprimeDiscriminantMinimalModelReduction
public import P.Consequences.G.GaloisFixedTorsionPoints
public import P.Consequences.F.FiniteInvariantSetsAreAlgebraic
public import P.Consequences.T.TorsionViaComplexEmbedding
public import P.Consequences.T.TorsionPointsOverAlgebraicClosure
public import P.Consequences.O.OddIndexWeierstrassDerivativeProduct
public import P.Consequences.P.PrimeDivisibleGLTwoSubgroupDichotomy
public import P.Consequences.W.WeierstrassVariableChangeEquivalence
public import P.Consequences.W.WeierstrassPSecondDerivative

@[expose] public section

namespace ArithmeticResults

theorem truncated_x_addition_law : TruncatedXAdditionLaw :=
  truncatedX_addition_law (mixed_addition_of_x_root_bounds nonarchimedean_sym2x_valuation_law)
    (local_estimate_of_b_invariant_bounds nonarchimedean_sym2x_valuation_law) (nonarch_point_estimate nonarchimedean_sym2x_valuation_law)

theorem local_torsion_product_dichotomy : LocalTorsionProductDichotomy :=
  local_torsion_product_of_duplication truncated_x_addition_law (boundary_distance_log_bound prime_circle_recurrence_dichotomy)

theorem descended_torsion_product_bounds : GeometricTorsionValuationBounds :=
  geometric_bounds_of_closed_field adic_absolute_value_extension discriminant_pow_le_torsion_product
    (torsion_product_bounds_of_local_models (cyclic_product_of_variable_change exists_variable_change_add_equiv)
      local_torsion_product_dichotomy discriminant_pow_le_torsion_product)

theorem torsion_product_valuation_bounds : TorsionProductValuationBounds :=
  point_result_of_algebraic_base_change point_op_comm_baseChange_map descended_torsion_product_bounds

theorem uniformization_of_wp_fibers : WeierstrassFibersImplyUniformization := fun hf =>
  have ha := weierstrassP_add_of_fiber_deriv_pole hf weierstrassP_derivative_identities weierstrass_pole_limits
  uniformization_of_addition_formula hf (affine_coordinates_of_fibres_and_zeros hf (discriminant_and_zeros_of_wp_fibers hf))
    (coordinate_addition_of_wp_formulas ha (addition_to_derivative_addition weierstrassP_derivative_identities ha))

theorem discriminant_product_of_wp_fibers : FibersImplyDiscriminantProduct := fun hf =>
  have hh := discriminant_and_zeros_of_wp_fibers hf
  have ho := zeros_to_derivative_orders hh weierstrassP_derivative_identities
  discriminant_identity_of_products lattice_index_annihilation
    (odd_index_derivative_product_of_orders periodic_meromorphic_proportionality ho weierstrass_pole_limits lattice_index_annihilation)
    (half_period_product_of_analytic_inputs hf hh weierstrassP_derivative_identities weierstrass_pole_limits
      periodic_meromorphic_proportionality ho)

theorem exceptional_denominator_bound (hu : CompatiblePeriodPairExists) (hf : WeierstrassPFiberDescription)
    (hs : LatticePeriodLowerBound) : ExceptionalDenominatorBound :=
  have hg := uniformization_of_wp_fibers hf
  have hn := discriminant_product_of_wp_fibers hf
  have hb := product_lower_bound_of_cyclic_identity hu (uniformization_to_cyclic_identity hg hn prime_cyclic_overlattice_exists)
    lattice_discriminant_norm_bound hs
  have hc := torsion_product_bounds_combined hb
    (torsion_structure_of_uniformization hu hg hn lattice_discriminant_scaling)
  have ht := torsion_bound_via_complex_embedding point_op_comm_baseChange_map
    (torsion_points_from_closure isAlgebraic_of_finite_aut_stable) pTorsion_basis_of_card_sq hc
  torsion_representation_result exists_galois_representation exists_galois_extension_of_kernel ht
    invariant_line_or_contains_sl_two
    (stable_line_bound_of_product_bounds (torsion_reduction_of_galois_stability point_op_comm_baseChange_map
        cyclic_quantity_eq_of_generator_change)
      descended_torsion_product_bounds (embedded_torsion_bound_of_complex point_op_comm_baseChange_map hb)
      (global_weight_bound_of_local_sum vanishingOrder_product_formula))
    (prime_to_p_bound_of_pole_alternative
      (local_result_of_base_change_estimates point_op_comm_baseChange_map exists_extension_of_vanishing_order
          fixed_geometric_point_descends
        torsion_product_valuation_bounds ht)
      (denominator_bound_of_local_orders vanishingOrder_product_formula))

theorem exceptional_j_bounds_of_uniform_abc (hu : CompatiblePeriodPairExists) (hf : WeierstrassPFiberDescription)
    (hs : LatticePeriodLowerBound)
    (hj : UniformAbcImpliesJHeightBound) : UniformImpliesExceptionalJBounds := fun h =>
  exceptional_j_height_and_finiteness (exceptional_denominator_bound hu hf hs) conductor_le_j_plus_twice_additive (hj h)

theorem large_image_of_denominator_inputs : DenominatorInputsImplyLargeImage :=
  combine_coprime_model_bounds rational_denominator_height_bounds

theorem large_image_of_abc (hu : CompatiblePeriodPairExists) (hf : WeierstrassPFiberDescription)
    (hs : LatticePeriodLowerBound) (hz : AbcImpliesInvariantBound) : AbcImpliesLargeImage := fun h =>
  large_image_of_denominator_inputs (exceptional_denominator_bound hu hf hs) (hz h)

end ArithmeticResults
