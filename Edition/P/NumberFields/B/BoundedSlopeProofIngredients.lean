/- Reading edition
Collects transfer results and other auxiliary estimates into the input and proof
structures used in the bounded slope argument.
-/

import P.NumberFields.A.AlmostSuperadditivityAssemblyAltLevel
import P.NumberFields.I.IntegerCoordinateChanges
import P.NumberFields.S.SlopeReductionAndMetricFoundations
import P.NumberFields.F.FrameShearsAndModelPointGeometry
import P.NumberFields.P.ProfileShiftsAndArithmeticReduction
import P.NumberFields.M.ModularMapsAndIteratedLevelLifting
import P.NumberFields.B.BusemannAndAveragedLiftBounds
import P.NumberFields.L.LiftErrorBoundsAndOrderWeights
import P.NumberFields.S.ScaledSumLiftAndIntegralBasis
import P.NumberFields.C.CenteredAveragedLiftEstimate
import P.NumberFields.B.BlockShiftsAndLiftDistanceBounds
import P.NumberFields.O.OrderedTransvectionMatrixInduction
import P.NumberFields.L.LocalRowOperationsAndBlockShears
import P.NumberFields.A.AdjacentOrderFrameGeometry
import P.NumberFields.L.LiftCombineStepEstimates
import P.NumberFields.T.TransferBoundPrimeSelection
import P.NumberFields.C.CutParameterChainStepCopy
import P.NumberFields.S.ShearChainAndLiftOrderSteps
import P.NumberFields.L.LiftCombinationAndWittRepresentatives
import P.NumberFields.A.AdjacentLevelLiftBounds
import P.NumberFields.F.FiltrationApproximationAndLiftIteration
import P.NumberFields.O.OrderedLiftSquarefreeMonomialFrames
import P.NumberFields.L.LiftMergeStepWithSubsetCounting
import P.NumberFields.F.FinalLiftByBlockOrderReduction
import P.NumberFields.R.RowShearsAndPairedRepresentations
import P.NumberFields.R.RepresentationMetricsAndChainShears
import P.NumberFields.D.DisjointCopyDoublingIteration
import P.NumberFields.R.RectangleThresholdNetworkReduction
import P.NumberFields.B.BlockGramBoundsForLayeredWeights
import P.NumberFields.W.WeightExtensionAndTowerPointComparison
import P.NumberFields.U.UniformIntegralGroupTransfer
import P.NumberFields.T.TowerHeightAndMidpointReduction
import P.NumberFields.T.TowerFiltrationAndShearEstimates
import P.NumberFields.S.ShearTransferAndCoordinateAssembly
import P.NumberFields.W.WeightedFiltrationReductionEstimates
import P.NumberFields.L.LocalApproximationLatticeLaws
import P.NumberFields.R.RenamingInvarianceAndAtomErrors
import P.NumberFields.C.CenteredIndicatorPerturbationBounds
import P.NumberFields.S.StageValuesAndRecursiveScaleTransfer
import P.NumberFields.U.UniformityBoundsAssembly
import P.NumberFields.L.LiouvilleFromFiltrationBounds
import P.NumberFields.S.SimultaneousGoodPrimeListBounds
import P.NumberFields.L.LatticeExpressionAtomCounting
import P.NumberFields.B.BoundedCoreSlopeAssembly
import P.NumberFields.L.LatticeEvalCongruenceAndFrameAssembly
import P.NumberFields.A.AuxiliaryBaseNumericBoundsCopy
import P.NumberFields.F.FrobeniusParametersAndCounting
import P.NumberFields.E.EntropyAndPrimeParameterBounds
import P.NumberFields.F.FrobeniusHeightViaTwentiethRoots
import P.NumberFields.F.FrobeniusLiftErrorAssembly

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

theorem bounded_slope_input : SlopeAndTransferHypotheses where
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
  hTransferFinish := scale_assembly_reduction
  hPrelimFinish := centered_lift_estimate
  finalStep2 := lift_distance_reduction
  stepFinish := scaled_sum_lift_reduction
  stepEstimate3 := integral_basis_consequence
  stepLimit := order_weight_identities
  exponentStep := weight_vector_gram_consequence
  swapAt := local_row_operations_of_inputs
  tensorBound2 := frame_gram_order_step
  stepAux := bounded_block_shear_of_base
  hIntermediateOrder := lift_combine_step
  hOrderTransfer := transfer_bound_step
  hStageBase := local_proximity_estimate
  slopeTransferStep := long_chain_step
  slopePrelim := shear_chain_step
  hOrderFinish2 := prime_selection_closure_laws
  chainStep3 := lift_combination_step
  finishStep := lift_doubling_step_holds
  pairedProcess := lift_iteration_step
  pairStep2 := ordered_lift_step
  hOrderConclusion := lift_merge_step
  filtrationLaws := lift_final_step
  bounded_filtration_laws := value_context_transfer_reduction
  firstConsequence := value_representation_reduction
  representationInput := shear_frame_laws_holds
  pairedRep := paired_representation_reduction
  stepConsequence := paired_weight_shear_reduction
  slopeControlStep := profile_renaming_reduction
  secondConsequence := representation_metric_reduction
  extraInput := single_step_contraction_reduction
  expansionInput2 := bounded_witt_representatives_reduction
  slopeStep := arithmetic_shear_estimate_reduction
  combinedConsequence := integral_representation_reduction
  filtrationStep2 := disjoint_scale_transfer_reduction
  replicate2 := disjoint_copy_system_of_inputs
  upperBound := upper_length_reduction
  towerBound5 := local_liouville_inequality_holds
  initialInput := layered_chain_index_reduction
  initialAux := layered_chain_shear_reduction
  hInitialConsequence := layered_weight_reduction
  initialStep := supported_weight_extension_reduction
  initialFirstConsequence := bounded_product_expansion_exists
  uniform_integral_group_laws := uniform_integral_group_laws2
  initialExtraConsequence := layered_contraction_reduction
  hLocalShift := chain_contraction_conclusion
  stage_reduction := layered_shear_renaming_reduction
  midpointBound := midpoint_averaging_reduction
  secondaryConsequence := tower_height_reduction
  hTop11 := tower_estimate_assembly_reduction
  combinedInitialStep := step_scale_estimate_reduction
  secondarySideConsequence := small_shear_displacement_reduction
  combinedInitialConsequence := tower_point_comparison_reduction
  combinedStepConsequence := tower_point_shear_reduction
  initialSideConsequence := exponent_and_renaming_reduction
  auxiliaryStep := shear_transfer_laws
  hWeightedDegree2 := expansion_weighted_stage_reduction
  firstStepConsequence := coordinate_bound_assembly
  hFrameEvaluation := weighted_filtration_data_construction
  linkedConsequence := step_reduction_of_filtration_bounds
  jointInput := reduction_lattice_laws_of_slope
  initialJointConsequence := local_approximation_lattice_laws
  linkedStepConsequence := renamed_filtration_reduction
  jointConclusion := renaming_control_of_stabilizer
  upperBoundConsequence := indicator_perturbation_of_inputs
  corner := rectangle_threshold_reduction
  independentConsequence := bounded_expression_reduction
  jointStepConsequence := stage_value_lower_bound_reduction
  congruence := uniformity_bounds_holds
  liouville := liouville_reduction
  reduction := normalization_to_ideal_reduction
  first_ingredient := expression_atom_bound_holds
  second_ingredient := evaluation_input_reduction
  pairedConsequence := bounded_core_slope_reduction
  hPairedProcess := paired_process_existence_reduction
  hCombinedIngredients := frame_and_liouville_assembly
  chartBounds := auxiliary_base_statement
  chartSize := recursive_scale_transfer_reduction
  stepOne := frobenius_parameter_bounds
  presentation2 := parameter_consequence_step
  auxSizes := frobenius_counting_reduction
  liftCondition := parameter_assembly_step
  hPullbackInput := frobenius_height_reduction
  hStepConclusion3 := frobenius_lift_assembly_reduction

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
