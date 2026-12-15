/- Reading edition
Combines slope bounds, height transfer, lifting constructions, and parameter estimates
into the bounded slope input and auxiliary parameter estimates.
-/

import P.NumberFields.A.AlmostSuperadditivityAssemblyVariant
import P.NumberFields.G.GoodPrimeCountingFilterPart2
import P.NumberFields.L.LogHouseAndLogNormLawsPart2
import P.NumberFields.P.PrimeLogSumsAndGlobalHeightTransferPart2
import P.NumberFields.B.BlockGramDistanceUpperBoundsPart2
import P.NumberFields.F.FiltrationTruncationAndFrameShearsPart2
import P.NumberFields.U.UnimodularCoordinateReductionPart2
import P.NumberFields.P.PartialCoordinateShiftProfileBoundsPart2
import P.NumberFields.S.ScaledUniformIntegerSumProfilesPart2
import P.NumberFields.C.CommonPrimeRepresentationTransferPart2
import P.NumberFields.Z.ZeroRepresentationAndDistanceTransferPart2
import P.NumberFields.B.BoundedIntegerReductionEstimatesPart2
import P.NumberFields.F.FramePreservationUnderPairedRowShearsPart2
import P.NumberFields.S.SurjectiveModularMapsAndCenteredNormsPart2
import P.NumberFields.C.CenteredFiltrationDistanceComparisonPart2
import P.NumberFields.D.DirectSumFrameRepresentationsPart2
import P.NumberFields.C.ConeMetricHalvingEstimatePart2
import P.NumberFields.R.RecursiveScaleCardinalityAndRangePart2
import P.NumberFields.F.FrobeniusModelFromWittHomCountsPart2
import P.NumberFields.L.LiftTransportErrorBoundsPart2
import P.NumberFields.B.BasicLiftConstructionAndMonotonicityPart2
import P.NumberFields.N.NonexceptionalScaleAssemblyPart2
import P.NumberFields.C.CenteredAveragedLiftEstimatePart3
import P.NumberFields.R.ReplicatedBlockLiftDistanceReductionPart2
import P.NumberFields.S.ScaledSumLiftReductionPart2
import P.NumberFields.I.IntegralBasisHouseEstimatesVariant
import P.NumberFields.O.OrderWeightIndicatorIdentitiesPart2
import P.NumberFields.O.OrderRespectingMatrixInductionPart2
import P.NumberFields.L.LocalRepresentationRowOperationsPart2
import P.NumberFields.P.PairedFrameGramAndDistanceBoundsPart2
import P.NumberFields.B.BoundedIntegralBlockShearsPart2
import P.NumberFields.L.LiftCombineStepEstimatesPart3
import P.NumberFields.P.PrimeSelectionAndTransferBoundsPart2
import P.NumberFields.F.FiltrationComparisonFromClosurePart2
import P.NumberFields.C.CutParameterChainStepPart2
import P.NumberFields.O.OrderedLiftEstimateAssemblyPart2
import P.NumberFields.P.PrimeSelectionClosureLawsPart2
import P.NumberFields.P.PrimeSelectionLiftCombinationPart2
import P.NumberFields.A.AdjacentLevelLiftConstructionPart2
import P.NumberFields.L.LiftIterationSingleCoordinatesPart2
import P.NumberFields.O.OrderedLiftSquarefreeMonomialFramesPart3
import P.NumberFields.L.LiftMergeStepVariant
import P.NumberFields.W.WeightedFlagFinalLift
import P.NumberFields.B.BlockDiagonalWeightsAndShiftLift
import P.NumberFields.R.RelabelingAndModularDistance
import P.NumberFields.E.ExchangeBasedEquivariantRenaming
import P.NumberFields.L.LevelLiftingWithNestedIndexSets
import P.NumberFields.I.IteratedLiftingWithRetainedIndices
import P.NumberFields.B.BoundedFiltrationLawsFromTransferPart2
import P.NumberFields.S.SeparatedRowShearTransferPart2
import P.NumberFields.S.ShearFrameLawsCopy
import P.NumberFields.R.ReindexedRepresentationTransferPart2
import P.NumberFields.S.SeparatedDigitPairRepresentationPart2
import P.NumberFields.P.ProfileRenamingErrorBounds
import P.NumberFields.R.RepresentationMetricReductionPart2
import P.NumberFields.L.LocalityAndSingleStepContractionPart2
import P.NumberFields.W.WittRepresentativeHeightAssembly
import P.NumberFields.A.ArithmeticShearConstantEstimatesPart2
import P.NumberFields.I.IntegralRepresentationDistanceCopy
import P.NumberFields.D.DisjointScaleTransferWithSharedColumns
import P.NumberFields.D.DisjointCopiesWithFixedCoordinates
import P.NumberFields.C.CenteredFiltrationConstrainedValueBoundPart2
import P.NumberFields.E.EquivariantActionCompatibilityPart2
import P.NumberFields.T.TopIndexedChainIndexBounds
import P.NumberFields.C.ChainShearsAtIndexZero
import P.NumberFields.L.LayeredWeightNormAndApproximation
import P.NumberFields.Z.ZeroExtensionAndAffineHeightEstimates
import P.NumberFields.B.BoundedProductsFromDisjointProfiles
import P.NumberFields.U.UniformIntegralGroupContractionsPart2
import P.NumberFields.T.TopIndexedPartialTransfer
import P.NumberFields.S.ScaledTowerPointDistanceEstimatesPart2
import P.NumberFields.S.SplitEmptyFinsetEquivAndRenaming
import P.NumberFields.M.MidpointRenamingPairingBoundPart2
import P.NumberFields.T.TowerHeightReductionCorePart2
import P.NumberFields.T.TowerEstimateAssemblyVariant
import P.NumberFields.E.ExpansionWeightedBoundVariant
import P.NumberFields.S.SmallShearDisplacementByRenamingPart2
import P.NumberFields.T.TowerPointComparisonByCenteringPart2
import P.NumberFields.T.TowerPointShearReductionVariant
import P.NumberFields.E.ExponentRenamingReductionVariant
import P.NumberFields.R.ReductionStabilizerConstructionPart2
import P.NumberFields.L.LayeredFrameRepresentationEstimatesPart2
import P.NumberFields.S.StepValueExistenceReductionPart2
import P.NumberFields.B.BoundedFrameEvaluationExistencePart2
import P.NumberFields.S.ShiftedWeightValueSeparationPart2
import P.NumberFields.R.ReductionLatticeDistanceLawsPart2
import P.NumberFields.L.LocalApproximationLatticeLawsPart3
import P.NumberFields.S.ShearedLocalNetworkTransferPart2
import P.NumberFields.R.RenamingInvarianceAndAtomErrorsPart3
import P.NumberFields.C.CenteredIndicatorPerturbationBoundsPart3
import P.NumberFields.R.RectangleThresholdReductionProofPart2
import P.NumberFields.P.PrimeFrameCoefficientAndNormBoundsPart2
import P.NumberFields.S.StageValuesFromLocalApproximationPart2
import P.NumberFields.U.UniformityBoundsShiftedHouse
import P.NumberFields.L.LiouvilleFromFiltrationBoundsPart3
import P.NumberFields.S.SimultaneousGoodPrimeListBoundsPart3
import P.NumberFields.L.LatticeExpressionAtomCountingPart3
import P.NumberFields.I.IntegerHouseBoundsAndValuation
import P.NumberFields.B.BoundedCoreSlopeAssemblyPart3
import P.NumberFields.P.PairedUnitRowScalingForFramesPart2
import P.NumberFields.L.LatticeEvalCongruenceAndFrameAssemblyPart3
import P.NumberFields.A.AuxiliaryBaseSplitBudgetVariant
import P.NumberFields.R.RecursiveScaleTransferBounds
import P.NumberFields.F.FrobeniusParameterBoundsVariant
import P.NumberFields.E.EntropyAndPrimeParameterBoundsPart3
import P.NumberFields.F.FrobeniusCountingErrorEstimatesPart2
import P.NumberFields.P.ParameterAssemblyStepCopy
import P.NumberFields.F.FrobeniusHeightViaTwentiethRootsPart3
import P.NumberFields.F.FrobeniusLiftErrorAssemblyPart3

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

theorem bounded_slope_input : SlopeInputs where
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
  hBaseTransfer := modular_input_estimates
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
  hStepFinish := scaled_sum_lift_reduction
  omega_exists := integral_basis_consequence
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
  hOrderConclusion := lift_merge_step
  baseProperty := weighted_shift_lift_step
  hFinalOrder := lift_final_step
  relabel_preserves_independence := relabel_preserves_independence
  slope_estimate_of_combined_bounds := slope_estimate_of_combined_bounds
  structureProperty := good_primes_lift_holds
  compatibility4 := equivariant_renaming_of_exchange
  transferProperty := level_step_lifting_of_subset
  comparisonProperty2 := iterated_lifting_with_retained_indices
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
  slope_transfer := disjoint_scale_transfer_reduction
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
  hPullbackInput := frobenius_height_reduction
  hStepConclusion3 := frobenius_lift_assembly_reduction

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
