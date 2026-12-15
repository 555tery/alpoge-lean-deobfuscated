/- Reading edition
Assembles the Shafarevich inputs and extracts the comparison between a smooth curve and
its function field, including genus and the correspondence of rational points with
valuation rings.
-/

import P.Curves.F.FieldArithmeticInputConstruction
import P.Curves.P.PoleVanishingCongruenceSubalgebra
import P.Curves.E.EtaleAtlasAdjoinRootBaseChange
import P.Curves.A.AffineAtlasExistenceReduction
import P.Curves.I.IntegralClosureChartOverlap
import P.Curves.F.FunctionFieldPullbackBySchemeIsomorphisms
import P.Curves.A.AdicLiftingForBoundedSubmodules
import P.Curves.G.GenusComparisonFromCurveModels
import P.Curves.U.UniqueValuationCentersOnProperSchemes
import P.Curves.G.GenericFiberChartLocalization
import P.Curves.E.EtaleCoordinateReduction
import P.Curves.D.DerivationFromEtaleCoordinate
import P.Curves.E.EtaleChartRingProperties
import P.Curves.E.EnumerationOfCurveFunctionFields
import P.Curves.D.DiscreteValuationRingCompletion
import P.Curves.P.PullbackOfResidueFieldValuations
import P.Curves.C.CompositumOfFieldExtensions
import P.Curves.A.AffineCurveRingsAndValuationCenters
import P.Curves.A.AlgebraicFunctionsAreConstant
import P.Curves.H.HeightAndModelInputReduction
import P.Curves.L.LocalEquationDegreeBound
import P.Curves.R.ResidueFieldDegreeReduction
import P.Curves.D.DerivationFractionFieldExtension
import P.Curves.G.GenusInputsFromGeometricData
import P.Curves.D.DimensionPreservationUnderReduction
import P.Curves.C.ComponentGermResidueIdeals
import P.Curves.S.SmoothCurveEtaleChartConstruction
import P.Curves.E.EtaleCoordinateFunctionFields
import P.Curves.D.DiscreteValuationPowerComparison
import P.Curves.R.RationalValuationsAndCurvePoints
import P.Curves.E.ExtendingFunctionFieldEmbeddings
import P.Curves.F.FunctionFieldBaseChange
import P.Curves.F.FunctionFieldBaseChangeBounds
import P.Curves.V.ValuationSubringExtensionLemmas
import P.Curves.R.ResidueFieldAlgebraicClosure
import P.Curves.S.SpecialFiberPrimesInEtaleCharts
import P.Curves.G.GenusTheoryFromTraceDualBounds
import P.Curves.D.DerivationsPreservingValuationRings
import P.Curves.V.ValuationOnFiniteAlgebraExtensions
import P.Curves.L.LocalPlaneGeneratorExistence
import P.Curves.G.GenericComponentChartLocalization
import P.Curves.C.ComponentGeneratorComparison
import P.Curves.T.TensorDomainsOverPerfectFields
import P.Curves.V.ValuationUnitLocalization
import P.Curves.G.GluingIntegralClosureCharts
import P.Curves.S.SmoothCurvesFromReciprocalCharts
import P.Curves.G.GenericFiberOfGluedCurveModels
import P.Curves.G.GeometricIntegralityOfModels
import P.Curves.V.ValuativeLiftingOnReciprocalCharts
import P.Curves.I.IntegralClosureModelSeparation
import P.Curves.D.DivisorSpaceDimensionEstimates
import P.Curves.A.AffineCoverQuotientInvariance
import P.Curves.P.PlaneModelJacobianCriterion
import P.Curves.R.ResidueConstantsAndStepCancellation
import P.Curves.A.AdicDescentOfResidueSpanningFamilies
import P.Curves.S.SmoothCurveLocalValuationRings
import P.Curves.S.SimultaneousApproximationInCurveRings
import P.Curves.C.CommonValuationForcesGermEquality
import P.Curves.M.MonicAdjoinRootModelBaseChange
import P.Curves.K.KaehlerRankOfSmoothModels
import P.Curves.S.SmoothModelGenericFibre
import P.Curves.S.SmoothnessOfParameterClosures
import P.Curves.M.MonicExtensionValuationLift
import P.Curves.C.ComponentUniquenessByContradiction
import P.Curves.L.LocalDimensionFromIntegralDichotomy
import P.Curves.S.SimultaneousSubalgebraApproximation
import P.Curves.D.DedekindValuationSubrings
import P.Curves.D.DedekindApproximationByValuationRings
import P.Curves.F.FinitePlaceValuationMembership
import P.Curves.L.LaurentExpansionsAndRationalPlaces
import P.Curves.F.FunctionFieldValuationQuotients
import P.Curves.H.HeightStatementEquivalenceProof
import P.Curves.R.ReducedPoleDivisorDegree
import P.Curves.L.LocalAlgebraForEachValuation
import P.Curves.P.PoleBoundedSpaceScaling
import P.Curves.R.RationalPointsFromStalkRetractions
import P.Curves.G.GoodReductionCriterionAssembly
import P.Curves.L.LaurentTracePairingDuality
import P.Curves.P.PoleSpaceDimensionCount
import P.Curves.R.RegularFunctionsAndValuationCentres
import P.Curves.U.UniquenessOfComponentGerms
import P.Curves.S.SeparatingParametersAndDifferentials
import P.Curves.S.SmoothnessOfDedekindCurveAlgebras
import P.Curves.P.PoleBoundsAndIntegralClosureDimensions
import P.Curves.D.DifferentAndIntegralClosure
import P.Curves.F.FunctionFieldCoordinateChange
import P.Curves.U.UnramifiedAdjoinRootDVR
import P.Curves.S.SemiabelianBasicExamples

namespace ArithmeticCore.SmoothCurveData

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  setup5 := separating_parameter_properties
  normalize3 := dedekind_valuation_dictionary
  reduction4 := scaled_approximation_of_dedekind
  lifting := closure_and_pole_space_properties
  descent3 := kernel_local_data_of_standard_charts
  transfer10 := affine_cover_quotient_invariant
  comparison7 := riemann_roch_dimension_proof
  specialisation := separable_tangent_bound
  monicRelation2 := effective_monic_relation_proof
  relationBound := jacobian_criterion_proof
  integrality2 := gauge_estimate
  conjugates := genus_theory_of_trace_dual_bounds
  galoisBounds := dedekind_curve_algebra_smoothness
  companion := separable_differential_holds
  secondCompanion := base_change_function_field_proof
  heightBound8 := genus_base_change_of_inputs
  rootBound := exists_compositum
  discriminant2 := local_dimension_of_integral_dichotomy
  resultant2 := divisor_dimension_bounds
  normBound4 := pole_order_reduction
  traceBound := pole_space_finite_proof
  degreeBound12 := laurent_expansions_and_places
  degreeLe := reduction_degree_bound_proof
  coefficients3 := coordinate_change_transport
  estimates2 := valuation_pullback_through_residue
  auxiliary2 := valuation_extension_of_inputs
  interpolation := chart_ring_properties
  extrapolation := etale_coordinate_proof
  vanishing2 := etale_coordinate_derivation
  nonvanishing := dvr_completion_exists
  bounded4 := bounded_of_adic_completeness
  valuationPower := chinese_remainder_holds
  generate2 := generate_of_uniformizer
  generated3 := generic_fiber_chart_properties
  closure4 := special_fiber_prime_of_chart_cover
  finiteness4 := generic_component_properties
  conclusion5 := chart_reduction_etale
  baseInput5 := local_germs_of_unit_localization
  fieldInput := component_germ_uniqueness
  curveInput := component_germ_main
  modelInput := approximation_from_scaled_estimates
  coordinateInput2 := germ_equality_of_common_valuation
  divisorInput := pole_congruence_from_approximation
  degreeInput2 := local_equation_degree_bound
  heightInput2 := scaled_periods_from_chart_inputs
  localInput4 := reduction_dimension_of_scaled_periods
  valuationInput5 := component_germ_exists
  extensionInput2 := reduced_pole_divisor_degree
  ramificationInput := components_agree_by_contradiction
  ramificationModulus := unramified_extension_dvr_proof
  modulusInput := atlas_adjoin_root_base_change
  differentialInput2 := model_adjoin_root_base_change
  formInput := unique_valuation_above_component
  derivationInput := component_residue_properties
  linearInput := derivation_integrality_proof
  basisInput2 := component_derivation_preserves_forms
  pairingInput := component_generator_comparison
  orthogonalityInput := step_cancellation_of_genus_bound
  projectionInput := finite_place_valuation_membership
  subspaceInput := good_reduction_criterion_proof
  coreInput := smooth_finite_parameter_closures
  orthogonalCore2 := exists_unique_center_of_proper
  chartInput2 := regular_functions_and_affine_centres
  jacobianChart := jacobian_chart_exists
  atlasExistenceReduction := atlas_existence_reduction
  atlasInput := generic_fibre_open_immersion
  chartReduction := kaehler_rank_of_model
  kernelInput := curve_valuation_properties_of_charts
  penultimateReduction := algebraic_functions_are_constant
  kernelReduction := localRing_points
  mapReduction := affine_cover_ring_properties
  birationalInput := exists_morphism_of_field_embedding
  birationalWitness := curve_iso_iff_field_iso
  matrixInput := integral_closure_chart_overlap
  globalMatrixApproximationBound := presentation_exists
  approximationInput := integral_closure_model_separated
  globalInput := model_properness_and_smoothness
  localBound2 := generic_fiber_of_glued_model
  globalBound := model_geometrically_integral
  groupInput := smooth_curve_of_integral_closure
  semiabelianInput := finite_curve_field_enumeration
  semiabelianBasicExamples := curve_function_field
  exampleInput := rational_valuation_correspondence
  structureInput2 := reduce_height_and_model_inputs
  comparisonInput6 := genus_comparison_of_model_inputs
  finalReduction := genus_inputs_of_geometric_data
  conclusion6 := height_statement_equivalence_proof

theorem effective_height_results : ExplicitBoundsAndTwoVarietyInputs := slope_one_ingredients.top field_arithmetic_inputs

theorem curveFieldComparison : CurveFunctionFieldComparison := effective_height_results.curveFieldComparison

theorem curve_model_input : LocalExpansionsExist := effective_height_results.curve_model_input

theorem genus_input : GoodReductionCharacterization := effective_height_results.genus_input

theorem reduction_input : CurveFromFunctionField := effective_height_results.reduction_input

theorem pushout_input : GenusComparison := effective_height_results.pushout_input

theorem birational_input : Birational2 := effective_height_results.birational

theorem classes_input : GenusAndRegularFormsDimension := effective_height_results.classes_input

end ArithmeticCore.SmoothCurveData
