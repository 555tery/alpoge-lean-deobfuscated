/- Reading edition
Combines slope bounds, height transfer, lifting constructions, and parameter estimates
into the bounded slope input and auxiliary parameter estimates.
-/

import P.NumberFields.A.AlmostSuperadditivityAssembly
import P.NumberFields.G.GoodPrimeCountingFilter
import P.NumberFields.L.LogHouseAndLogNormLaws
import P.NumberFields.P.PrimeLogSumsAndGlobalHeightTransfer
import P.NumberFields.B.BlockGramDistanceUpperBounds
import P.NumberFields.F.FiltrationTruncationAndFrameShears
import P.NumberFields.U.UnimodularCoordinateReduction
import P.NumberFields.P.PartialCoordinateShiftProfileBounds
import P.NumberFields.S.ScaledUniformIntegerSumProfiles
import P.NumberFields.C.CommonPrimeRepresentationTransfer
import P.NumberFields.Z.ZeroRepresentationAndDistanceTransfer
import P.NumberFields.B.BoundedIntegerReductionEstimates
import P.NumberFields.F.FramePreservationUnderPairedRowShears
import P.NumberFields.S.SurjectiveModularMapsAndCenteredNorms
import P.NumberFields.I.IndependentPairExchangeAndRenaming
import P.NumberFields.R.RenamingAndSingleLevelLifting
import P.NumberFields.I.IteratedRenamingLevelEstimates
import P.NumberFields.C.CenteredFiltrationDistanceComparison
import P.NumberFields.D.DirectSumFrameRepresentations
import P.NumberFields.C.ConeMetricHalvingEstimate
import P.NumberFields.R.RecursiveScaleCardinalityAndRange
import P.NumberFields.F.FrobeniusModelFromWittHomCounts
import P.NumberFields.L.LiftTransportErrorBounds
import P.NumberFields.B.BasicLiftConstructionAndMonotonicity
import P.NumberFields.N.NonexceptionalScaleAssembly
import P.NumberFields.C.CenteredAveragedLiftEstimatePart2
import P.NumberFields.R.ReplicatedBlockLiftDistanceReduction
import P.NumberFields.S.ScaledSumLiftReduction
import P.NumberFields.I.IntegralBasisHouseEstimates
import P.NumberFields.O.OrderWeightIndicatorIdentities
import P.NumberFields.O.OrderRespectingMatrixInduction
import P.NumberFields.L.LocalRepresentationRowOperations
import P.NumberFields.P.PairedFrameGramAndDistanceBounds
import P.NumberFields.B.BoundedIntegralBlockShears
import P.NumberFields.L.LiftCombineStepEstimatesPart2
import P.NumberFields.P.PrimeSelectionAndTransferBounds
import P.NumberFields.F.FiltrationComparisonFromClosure
import P.NumberFields.C.CutParameterChainStep
import P.NumberFields.O.OrderedLiftEstimateAssembly
import P.NumberFields.P.PrimeSelectionClosureLaws
import P.NumberFields.P.PrimeSelectionLiftCombination
import P.NumberFields.A.AdjacentLevelLiftConstruction
import P.NumberFields.L.LiftIterationSingleCoordinates
import P.NumberFields.O.OrderedLiftSquarefreeMonomialFramesPart2
import P.NumberFields.L.LiftMergeStepWithSubsetCountingPart2
import P.NumberFields.F.FinalLiftByBlockOrderReductionPart2
import P.NumberFields.B.BoundedFiltrationLawsFromTransfer
import P.NumberFields.S.SeparatedRowShearTransfer
import P.NumberFields.S.ShearFrameLaws
import P.NumberFields.R.ReindexedRepresentationTransfer
import P.NumberFields.S.SeparatedDigitPairRepresentation
import P.NumberFields.P.ProfileRenamingAndFreeCoordinateCosts
import P.NumberFields.R.RepresentationMetricReduction
import P.NumberFields.L.LocalityAndSingleStepContraction
import P.NumberFields.B.BoundedWittRepresentativesFromCoordinates
import P.NumberFields.A.ArithmeticShearConstantEstimates
import P.NumberFields.I.IntegralRepresentationDistanceBounds
import P.NumberFields.D.DuplicatedWeightSlopeTransfer
import P.NumberFields.I.IteratedDisjointCopyNormBounds
import P.NumberFields.C.CenteredFiltrationConstrainedValueBound
import P.NumberFields.E.EquivariantActionCompatibility
import P.NumberFields.L.LayeredChainIndexAdmissibleBounds
import P.NumberFields.L.LayeredChainPowerSumShears
import P.NumberFields.L.LayeredWeightGramEstimates
import P.NumberFields.S.SupportedWeightExtensionBounds
import P.NumberFields.B.BoundedProductsFromEntropyProfiles
import P.NumberFields.U.UniformIntegralGroupContractions
import P.NumberFields.P.PartialTransferContractionChain
import P.NumberFields.S.ScaledTowerPointDistanceEstimates
import P.NumberFields.L.LayeredShearRenamingReduction
import P.NumberFields.M.MidpointRenamingPairingBound
import P.NumberFields.T.TowerHeightReductionCore
import P.NumberFields.T.TowerEstimateAssemblyReduction
import P.NumberFields.E.ExpansionWeightedBoundReduction
import P.NumberFields.S.SmallShearDisplacementByRenaming
import P.NumberFields.T.TowerPointComparisonByCentering
import P.NumberFields.T.TowerPointShearReduction
import P.NumberFields.E.ExponentAndRenamingReduction
import P.NumberFields.R.ReductionStabilizerConstruction
import P.NumberFields.L.LayeredFrameRepresentationEstimates
import P.NumberFields.S.StepValueExistenceReduction
import P.NumberFields.B.BoundedFrameEvaluationExistence
import P.NumberFields.S.ShiftedWeightValueSeparation
import P.NumberFields.R.ReductionLatticeDistanceLaws
import P.NumberFields.L.LocalApproximationLatticeLawsPart2
import P.NumberFields.S.ShearedLocalNetworkTransfer
import P.NumberFields.R.RenamingInvarianceAndAtomErrorsPart2
import P.NumberFields.C.CenteredIndicatorPerturbationBoundsPart2
import P.NumberFields.R.RectangleThresholdReductionProof
import P.NumberFields.P.PrimeFrameCoefficientAndNormBounds
import P.NumberFields.S.StageValuesFromLocalApproximation
import P.NumberFields.U.UniformityBoundsAssemblyPart2
import P.NumberFields.L.LiouvilleFromFiltrationBoundsPart2
import P.NumberFields.S.SimultaneousGoodPrimeListBoundsPart2
import P.NumberFields.L.LatticeExpressionAtomCountingPart2
import P.NumberFields.E.EvaluationInputScalingReduction
import P.NumberFields.B.BoundedCoreSlopeAssemblyPart2
import P.NumberFields.P.PairedUnitRowScalingForFrames
import P.NumberFields.L.LatticeEvalCongruenceAndFrameAssemblyPart2
import P.NumberFields.A.AuxiliaryBaseNumericBounds
import P.NumberFields.D.DyadicRescalingParameterBounds
import P.NumberFields.F.FrobeniusParameterBounds
import P.NumberFields.E.EntropyAndPrimeParameterBoundsPart2
import P.NumberFields.F.FrobeniusCountingErrorEstimates
import P.NumberFields.P.ParameterAssemblyStep
import P.NumberFields.F.FrobeniusHeightViaTwentiethRootsPart2
import P.NumberFields.F.FrobeniusLiftErrorAssemblyPart2

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

theorem reductionAxioms_holds : SlopeAndTransferHypotheses where
  inputAux := good_primes_filter_holds
  baseBound10 := log_house_laws_hold
  transfer := global_height_reduction
  modelSetup := block_gram_distance_bounds
  modelPointGeometry := model_point_geometry
  frameApproximation2 := coordinate_change_holds
  slopeBase := coordinate_shift_profile_estimates
  slopeAux := scaled_sum_profile_estimates
  localShift := common_prime_transfer
  geometryStep := representation_distance_transfer
  genericFiberReduction := bounded_integer_reduction_estimate
  intermediateOrder := row_shear_reduction
  transferStep4 := modular_input_estimates
  displacement := equivariant_renaming_transfer
  level_step_of_indep_and_displacement := level_step_lifting
  transferAux := iterated_level_lifting
  midpoint := busemann_dist_estimate
  slopeEstimate2 := local_approx_sum_holds
  baseInput12 := cone_halving_distance_bound
  preliminaryHeights := preliminary_bounds_holds
  intervalModel2 := heights_combination_holds

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  finish := lift_transfer_of_inputs
  slopeChain := basic_lift_properties_of_inputs
  transferStep3 := scale_assembly_reduction
  intermediate := centered_lift_estimate
  finalStep2 := lift_distance_reduction
  stepFinish := scaled_sum_lift_reduction
  stepEstimate3 := integral_basis_consequence
  stepLimit := order_weight_identities
  exponentStep := weight_vector_gram_consequence
  swapAt := local_row_operations_of_inputs
  tensorBound2 := frame_gram_order_step
  stepAux := bounded_block_shear_of_base
  exponentOrderStep := lift_combine_step
  transferBound2 := transfer_bound_step
  stepPrelim := local_proximity_estimate
  slopeTransferStep := long_chain_step
  slopePrelim := shear_chain_step
  orderStep := prime_selection_closure_laws
  chainStep3 := lift_combination_step
  finishStep := lift_doubling_step_holds
  pairedProcess := lift_iteration_step
  pairStep2 := ordered_lift_step
  sumBound4 := lift_merge_step
  filtrationLaws := lift_final_step
  bounded_filtration_laws := value_context_transfer_reduction
  valueRep := value_representation_reduction
  representationInput := shear_frame_laws_holds
  pairedRep := paired_representation_reduction
  contractionLaws := paired_weight_shear_reduction
  slopeControlStep := profile_renaming_reduction
  orderBound3 := representation_metric_reduction
  contraction3 := single_step_contraction_reduction
  expansionInput2 := bounded_witt_representatives_reduction
  slopeStep := arithmetic_shear_estimate_reduction
  integralRep2 := integral_representation_reduction
  filtrationStep2 := disjoint_scale_transfer_reduction
  replicate2 := disjoint_copy_system_of_inputs
  upperBound := upper_length_reduction
  initialData10 := local_liouville_inequality_holds
  chainIndexLaws := layered_chain_index_reduction
  projection3 := layered_chain_shear_reduction
  layeredWeight := layered_weight_reduction
  firstStep := supported_weight_extension_reduction
  productExpansion := bounded_product_expansion_exists
  uniform_integral_group_laws := uniform_integral_group_laws2
  layeredContraction := layered_contraction_reduction
  chainContraction := chain_contraction_conclusion
  degreeBound26 := layered_shear_renaming_reduction
  midpointBound := midpoint_averaging_reduction
  towerHeight := tower_height_reduction
  towerEstimate := tower_estimate_assembly_reduction
  weightedLowerBound := step_scale_estimate_reduction
  frameBound := small_shear_displacement_reduction
  towerComparison := tower_point_comparison_reduction
  shearDisplacement := tower_point_shear_reduction
  independence2 := exponent_and_renaming_reduction
  stabilizerLaws2 := shear_transfer_laws
  degreeLower := expansion_weighted_stage_reduction
  uniformInput := coordinate_bound_assembly
  frameExistence3 := weighted_filtration_data_construction
  scaledReduction2 := step_reduction_of_filtration_bounds
  jointInput := reduction_lattice_laws_of_slope
  localLattice2 := local_approximation_lattice_laws
  frameEvaluation := renamed_filtration_reduction
  renamingControl := renaming_control_of_stabilizer
  towerBound8 := indicator_perturbation_of_inputs
  corner := rectangle_threshold_reduction
  pairComparison := bounded_expression_reduction
  stageLowerBound := stage_value_lower_bound_reduction
  congruence := uniformity_bounds_holds
  liouville := liouville_reduction
  reduction := normalization_to_ideal_reduction
  atomBound := expression_atom_bound_holds
  evaluationInput := evaluation_input_reduction
  pairedConsequence := bounded_core_slope_reduction
  pairedProcess2 := scaled_shear_nondegenerate_and_translate
  finalConclusion := frame_and_liouville_assembly
  chartBounds := auxiliary_base_statement
  chartSize := recursive_scale_transfer_reduction
  frameReduction2 := frobenius_parameter_bounds
  presentation2 := parameter_consequence_step
  auxSizes := frobenius_counting_reduction
  liftCondition := parameter_assembly_step
  stepCorner := frobenius_height_reduction
  stageInput := frobenius_lift_assembly_reduction

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
