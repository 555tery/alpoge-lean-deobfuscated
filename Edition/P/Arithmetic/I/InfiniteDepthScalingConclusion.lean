/- Reading edition
Combines auxiliary parameter estimates with the scaling laws and model to establish lifted
constraints and derive the scaling conclusion for the imported auxiliary constant.
-/

import P.Arithmetic.L.LiftedConstraintsFromScalingModel
import P.Arithmetic.I.InfiniteDepthScalingLawAssemblyPart2
import P.Arithmetic.G.GaussianModelAndFrameSpreadReduction
import P.Arithmetic.T.TenthRootScaleBounds
import P.Arithmetic.A.AuxiliaryParameterPowerEstimates
import P.Arithmetic.M.MassAndAffineHeightBounds
import P.Arithmetic.P.PreliminaryScaleParameterAssembly
import P.Arithmetic.E.ExponentialHeightAndScaleEstimates
import P.Arithmetic.B.BoundedFiltrationArithmetic
import P.Arithmetic.Z.ZeroWittRepresentationAndNetworks
import P.Arithmetic.G.GradedFamilyRenamingAndAdaptation
import P.Arithmetic.P.PairedLocalFactorComparison
import P.Arithmetic.G.GeodesicProfileShearError
import P.Arithmetic.W.WittRepresentationShearInvariance
import P.Arithmetic.S.SignedDigitShearReduction
import P.Arithmetic.L.LocalFamilyTransformationComposition
import P.Arithmetic.R.RescaledPrimeMapDistanceBounds
import P.Arithmetic.C.CenteredFiltrationCrossTermBound
import P.Arithmetic.E.EquivarianceOfCenteredIndicators
import P.Arithmetic.L.LayeredChainWeightEstimates
import P.Arithmetic.C.ChainTransferEndpointIdentities
import P.Arithmetic.F.FiberwiseGramDistanceEstimates
import P.Arithmetic.E.EmbeddedGramAndAffineHeightBounds
import P.Arithmetic.E.EntropyCostZeroGeodesicProfile
import P.Arithmetic.A.AdjacentChainStepEstimates
import P.Arithmetic.P.PartialTransferByChainShears
import P.Arithmetic.R.RenamingScaledPrimeImages
import P.Arithmetic.D.DistinctPrimePowerUnits
import P.Arithmetic.L.LatticeLogarithmicErrorBound
import P.Arithmetic.D.DyadicExponentBoundsForPrimeFrames
import P.Arithmetic.S.ScaledGramErrorBudget
import P.Arithmetic.P.PointwiseSurvivalAndRenaming
import P.Arithmetic.C.CenteredFiltrationQuadraticError
import P.Arithmetic.M.MatchedEndpointWeightFibers
import P.Arithmetic.G.GrowthBoundsForEndpointShears
import P.Arithmetic.R.RenamingConjugationAndScalingLaws
import P.Arithmetic.M.ModularShearAndScalingSurjectivity
import P.Arithmetic.D.DistinctPrimePowerUnitTransfer
import P.Arithmetic.W.WeightedFrameEstimateAssembly
import P.Arithmetic.P.PrimeFrameWeightedInputTransfer
import P.Arithmetic.B.BoundedPrimeFrameNetworkWitness
import P.Arithmetic.S.ShearedResiduesAndStepEstimates
import P.Arithmetic.P.PrimeFrameTowerLatticeOperations
import P.Arithmetic.P.PrimeFrameTowerEvaluationBounds
import P.Arithmetic.R.RenamedFrameNetworkTransfer
import P.Arithmetic.F.FixedIndicatorsAndAtomErrorBounds
import P.Arithmetic.C.CenteredIndicatorPerturbationBounds
import P.Arithmetic.R.RoundedWeightFactorNetworks
import P.Arithmetic.C.CenteredIndicatorNormEstimate
import P.Arithmetic.C.ConstrainedValueApproximationErrors
import P.Arithmetic.D.DepthOneShearCancellation
import P.Arithmetic.L.LiouvilleRelationErrorAssembly
import P.Arithmetic.S.SimultaneousPrimeIdealReduction
import P.Arithmetic.P.PositiveListSumAndSizeBounds
import P.Arithmetic.P.PrimeFrameAuxiliaryComparison
import P.Arithmetic.N.NormalizedRuleLiouvilleBounds
import P.Arithmetic.H.HeightCongruenceAndIdealReduction
import P.Arithmetic.L.LargeScalePowerComparisons
import P.Arithmetic.D.DoubleExponentialAuxiliaryBounds

namespace ArithmeticCore.E.InfiniteDepthScaling

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  frameReduction2 := sizeParameter_holds
  stepTwo := parameter_estimates_of_growth_bounds
  stepThree := height_bounds_of_parameter_estimates
  stepFour := parameter_bounds_of_preconditions
  stepFive := scale_estimates_of_preconditions
  bounded_filtration_laws := baseLattice_holds
  valueRep := setupLattice_holds
  auxiliaryInput := graded_family_transfer_of_input
  orderBound3 := congruenceStep_holds
  sideInput := shear_profile_bound_of_input
  stepInput := shear_invariance_of_input
  contractionLaws := survives_bound_of_shear_bound
  contraction3 := localEval_holds
  integralRep2 := consequencePair_holds
  upperBound := distanceReduction_holds
  initialData10 := projectionBound_holds
  chainIndexLaws := chainLayout_exists
  projection3 := rectangleRepresentation_holds
  layeredWeight := weightBudget_holds
  firstStep := weightDecomposition_holds
  productExpansion := boxApprox_holds
  uniform_integral_group_laws := matrixBound_holds
  layeredContraction := shearStep_holds
  chainContraction := shearContraction_holds
  degreeBound26 := offDiagonal_holds
  towerHeight := latticeLipschitz_holds
  towerEstimate := fixedPointLattice_holds
  weightedLowerBound := initialStage_holds
  frameBound := exists_transfer_of_input
  towerComparison := exceptionalPrime_holds
  shearDisplacement := primeException_holds
  independence2 := growthControl_holds
  independentInput := renaming_result_of_scaling_laws
  pairedProcess2 := scaled_shear_nondegenerate_and_translate
  stabilizerLaws2 := frameLemma_holds
  degreeLower := transfer_of_initial_consequences
  uniformInput := normBound_holds
  frameExistence3 := descentStep_holds
  scaledReduction2 := weightLowerBound_holds
  jointInput := intersectionBound_holds
  localLattice2 := frame_approximation_properties
  frameEvaluation := step_approximation_of_frame
  renamingControl := atomCount_holds
  towerBound8 := scaledDistance_holds
  corner := rectangleThreshold_holds
  pairComparison := witnessExistence_holds
  stageLowerBound := witnessCase_holds
  congruence := masterChain_holds
  liouville := liouville_of_reductions
  reduction := weightedColumn_holds
  atomBound := sizeBound_holds
  evaluationInput := primeSelection_holds
  pairedConsequence := distanceStep_holds
  finalConclusion := liouvilleCongruence_holds
  chartSize := parameterChoice_holds
  auxiliary_constant_growth_bounds := auxiliary_growth_bounds_of_input

theorem lifted_constraints_for_imported_bound : LiftedConstraints.uniformLiftedModelRealization importedAuxiliaryConstant := lifted_constraints_of_scaling_model G.bounded_plane_model_exists2 infinite_depth_scaling_laws slope_one_ingredients

theorem scaling_for_imported_bound : uniformRulePrimeRealization importedAuxiliaryConstant := LiftedConstraints.rule_estimates_of_lattice_models importedAuxiliaryConstant lifted_constraints_for_imported_bound

end ArithmeticCore.E.InfiniteDepthScaling
