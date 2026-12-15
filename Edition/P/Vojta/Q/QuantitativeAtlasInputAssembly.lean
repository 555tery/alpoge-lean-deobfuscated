/- Reading edition
Organizes counting, local arithmetic, germ, and auxiliary estimates into prerequisite
structures and combines them to supply the quantitative inputs for atlas arguments.
-/

module
public import P.Vojta.D.DerivativeSpanHeightsAndFirstIntegrals
public import P.Vojta.C.ContactFrameAtlasStatements
public import P.Vojta.H.HasseResultantsAndApproximationCriteria

@[expose] public section

namespace ArithmeticCore.V.AtlasAssembly
open ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7.SubstMap

structure CountingPrerequisites : Prop where
  slot_optional_label_card_le : stages2.ProductFormulaProperties
  short : PadicMatrixStatement
  bracket : DerivationIndependence
  jacobianMatrix : DerivationRankStatement
  hDualDerivations : DualDerivationsExist
  ext : LogJacobianBounds.DerivationBasisExtensionality
  closure : TensorValuationExtension.DerivationStatement
  lift : RegularSystemExtension
  cut : RegularSystemDerivativeElimination
  baseGrowth : FourPointHypotheses.GrowthIterationProperties
  parameters : ∀ a, FourPointHypotheses.boundedAlgebraicRelation a (FourPointHypotheses.baseGrowth a)^[81]
  factor : ∀ a, FourPointHypotheses.divisorHeightBound a (FourPointHypotheses.baseGrowth a)^[81]
  lim_mem : One.TowerExponentBound

structure LocalHeightIngredients : Prop where
  rational_log_tangent_matrix_bounds : RationalLogTangentMatrixBounds
  exists_valuation_adapted_log_jacobian : ValuationAdaptedLogJacobian
  projective_level_transfer_facts : ProjectiveLevelTransferFacts
  determinant_bound_assembly : DeterminantBoundStatement
  assemble_pairing_determinant_bound : PairingDeterminantBound
  support_dichotomy_from_gap_bounds : SmallCombinationOrRowTransformReduction
  rational_height_transfer : RationalHeightTransfer
  exceptional_prime_log_weight_bound : ExceptionalPrimeValuationBound

structure GermExtensionIngredients : Prop where
  etale_size_bound_of_elimination : RegularSystemValueReduction
  assemble_sized_relation_bounds : SizedClosureReduction
  germ_weight_properties_of_bounds : GermPropertiesReduction
  germ_regularity_assembly : GermMatrixReduction
  normalized_log_frame_assembly : DualFrameReduction
  transcendence_bound_of_lift : TranscendenceBoundOfLift
  integral_relation_reduction : IntegralRelationReduction
  specialized_root_bound_of_relation : IntegralValueBoundReduction
  implicit_germ_extension_assembly : GermPointExtensionReduction
  rational_extension_by_descent : RationalExtensionReduction
  simplex_extension_and_rational_germ : GermEmbeddingBase
  assemble_differential_dependence_step : TransferPerDegreeGate

structure AssemblyHypotheses : Prop where
  controlled_approx_closure_laws : ControlledApproxClosureStatement
  root_product_differential_congruence : RootProductDifferentialCongruence
  residue_sum_assembly : ResidueSumStatement
  root_differences_controlled : RootDiffApproxReduction
  subset_product_congruence_witness : SubsetProductCongruenceWitness
  exists_small_hitting_set : HalfDensityHittingSet
  subset_product_separation_of_cover : SubsetProductSeparationAssembly
  exists_bounded_exponent_family : BoundedExponentFamily
  dual_number_point_separation : DualNumberPointSeparation
  leadingTerm : ValuationResidueRepresentation
  hasse_resultant_properties : HasseResultantProperties
  test_exponents_detect_control : ProductCoeffApproximationAssembly
  root_separation_statement : HasseResultantApproximationAssembly
  polynomial_vanishing_of_independent_derivs : DualDerivationAlgIndepStatement
  root_separation_assembly : SingleVarElimReduction
  derivation_lift_assembly : DerivationLiftStatement
  nonarchValuationChar : NonarchValuationCharStatement
  assemble_germ_lifting_criterion : GermTransferAssemblyReduction

structure DerivationReductionIngredients : Prop where
  witt_substitution_factorization2 : VandermondeTwistNonsingular
  height_to_pair_bound_step : HeightToPairBoundStep
  base6 : DerivativeBasisAssembly
  lift9 : BoundedReconstructionAssembly
  descent : DerivativeRepresentativeAssembly
  regular3 : FilteredBasisHeightAssembly
  linear3 : DerivativeSpanHeightAssembly
  dualPart : StableSpanRelationAssembly
  iterate3 : FirstIntegralRelationAssembly
  extension_or_first_integrals : ExtensionOrFirstIntegralsAssembly

structure QuantitativeBoundIngredients : Prop where
  assemble_derivation_lift_extension : DerivationFrameExtensionReduction
  assemble_germ_bracket_reduction : ContactFrameExistenceReduction
  rational_places_assembly : CrossTermBoundReduction
  assemble_bracket_volume_estimate : ContactApproximationReduction
  log_pairing_specialization_assembly : InverseJacobianHeightReduction
  assemble_volume_excess_recursion : AtlasAssemblyReduction
  growth_properties_hold2 : RankDescentGrowthBounds
  constant_row_independence_bound : FirstIntegralVolumeAssembly
  assemble_volume_excess_induction : VolumeExcessInductionAssembly
  growth_bound_assembly : GermRowTransformAssembly

structure QuantitativeInputs : Prop where
  ball : RationalLogTangentMatrixBounds
  etale : RegularSystemValueBound
  sized : SizedClosureProperties
  reg : GermBasicProperties
  linear : PerturbationStabilityStatement
  dependent : HasTranscendenceBound
  equation2 : IntegralRelationBound
  bound : IntegralValueAbsBound
  above : GermPointExtension
  adjoin : RationalExtensionExistence
  extension : GermEmbeddingBase
  lift : GermLogDerivTransferStatement
  mult : RankDescentGrowthBounds
  basis : GermRowTransformBound

theorem assemble_quantitative_inputs (k : CountingPrerequisites) (l : LocalHeightIngredients) (g : GermExtensionIngredients) (s : AssemblyHypotheses) (o : DerivationReductionIngredients)
    (c : QuantitativeBoundIngredients) : QuantitativeInputs :=
  have auxiliary_structure_of_components := l.projective_level_transfer_facts k.slot_optional_label_card_le
  have add := l.determinant_bound_assembly k.slot_optional_label_card_le l.rational_log_tangent_matrix_bounds
  have dichotomy := l.support_dichotomy_from_gap_bounds k.slot_optional_label_card_le k.short l.rational_log_tangent_matrix_bounds l.exists_valuation_adapted_log_jacobian
  have etale := g.etale_size_bound_of_elimination k.baseGrowth k.parameters
  have sized := g.assemble_sized_relation_bounds k.hDualDerivations k.ext etale
  have reg := g.germ_weight_properties_of_bounds k.ext sized
  have linear := g.germ_regularity_assembly reg
  have dual := g.normalized_log_frame_assembly reg linear
  have dependent := g.transcendence_bound_of_lift k.hDualDerivations sized reg
  have equation2 := g.integral_relation_reduction k.baseGrowth k.factor sized
  have above := g.implicit_germ_extension_assembly k.lift k.hDualDerivations k.ext etale
  have adjoin := g.rational_extension_by_descent k.cut reg above
  have gate := g.assemble_differential_dependence_step k.lim_mem auxiliary_structure_of_components reg linear dependent
  have roots := s.root_separation_statement s.controlled_approx_closure_laws s.root_product_differential_congruence s.hasse_resultant_properties (s.test_exponents_detect_control s.controlled_approx_closure_laws
    (s.residue_sum_assembly s.controlled_approx_closure_laws) (s.subset_product_separation_of_cover s.subset_product_congruence_witness s.exists_small_hitting_set) s.exists_bounded_exponent_family s.dual_number_point_separation
    s.leadingTerm) (s.root_differences_controlled s.controlled_approx_closure_laws s.root_product_differential_congruence)
  have lift := s.assemble_germ_lifting_criterion k.closure l.exists_valuation_adapted_log_jacobian reg linear dual (g.specialized_root_bound_of_relation equation2) (s.derivation_lift_assembly
    s.polynomial_vanishing_of_independent_derivs roots (s.root_separation_assembly s.controlled_approx_closure_laws roots)) s.nonarchValuationChar
  have iterates := o.base6 reg linear
  have hDichotomy4 := o.extension_or_first_integrals l.exists_valuation_adapted_log_jacobian reg linear dual (o.iterate3 dichotomy reg iterates
    (o.lift9 reg linear (o.height_to_pair_bound_step k.slot_optional_label_card_le l.exists_valuation_adapted_log_jacobian o.witt_substitution_factorization2) iterates)
    (o.linear3 (o.descent k.slot_optional_label_card_le l.rational_log_tangent_matrix_bounds) (o.regular3 k.slot_optional_label_card_le))
    (o.dualPart reg linear iterates))
  have isCartan := c.assemble_volume_excess_recursion k.slot_optional_label_card_le l.rational_log_tangent_matrix_bounds l.exists_valuation_adapted_log_jacobian auxiliary_structure_of_components add (l.rational_height_transfer k.slot_optional_label_card_le l.rational_log_tangent_matrix_bounds)
    l.exceptional_prime_log_weight_bound reg linear g.simplex_extension_and_rational_germ adjoin gate dual (c.assemble_derivation_lift_extension reg g.simplex_extension_and_rational_germ)
    (c.assemble_germ_bracket_reduction k.bracket k.jacobianMatrix reg linear) (c.assemble_bracket_volume_estimate k.bracket k.slot_optional_label_card_le add
      (l.assemble_pairing_determinant_bound k.slot_optional_label_card_le) reg linear (c.rational_places_assembly k.slot_optional_label_card_le l.rational_log_tangent_matrix_bounds)) (c.log_pairing_specialization_assembly reg dual)
  ⟨l.rational_log_tangent_matrix_bounds, etale, sized, reg, linear, dependent, equation2, g.specialized_root_bound_of_relation equation2, above, adjoin, g.simplex_extension_and_rational_germ,
    lift, c.growth_properties_hold2, c.growth_bound_assembly auxiliary_structure_of_components dichotomy reg c.growth_properties_hold2 isCartan (c.assemble_volume_excess_induction auxiliary_structure_of_components reg c.growth_properties_hold2 hDichotomy4
      (c.constant_row_independence_bound k.slot_optional_label_card_le l.rational_log_tangent_matrix_bounds reg linear dual s.polynomial_vanishing_of_independent_derivs c.growth_properties_hold2 lift gate) isCartan)⟩

end ArithmeticCore.V.AtlasAssembly
