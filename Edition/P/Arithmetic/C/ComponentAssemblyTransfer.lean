/- Reading edition
Combines previously established independence splitting, extension and prime parameter
bounds to prove the main transfer statement for the given variant.
-/

import P.Arithmetic.P.PrimeCombinationLiftsFromDegreeEstimates
import P.Arithmetic.P.PrimeParameterBoundsFromScaleGrowth
import P.Arithmetic.P.PreliminaryScaleInequalitiesPart2
import P.Arithmetic.I.IndependentExtensionExistence
import P.Arithmetic.S.StabilizerProjectionDistanceBound
import P.Arithmetic.A.ApproximateShiftTransferOnGrids
import P.Arithmetic.P.PrependDigitLevelComparison
import P.Arithmetic.S.ShiftedParameterLevelComparisonPart2
import P.Arithmetic.E.EquivariantProjectedCutExistence
import P.Arithmetic.P.ProjectedThreePointCutComparison
import P.Arithmetic.V.VarianceDistanceBetweenOrderedLevels
import P.Arithmetic.F.FirstDigitLineDecompositionPart2
import P.Arithmetic.P.PreTransformOrderBounds
import P.Arithmetic.T.ThreePointSplitUnderDigitExtension
import P.Arithmetic.S.ScaledMeetAndPreTransformCommutation
import P.Arithmetic.D.DiagonalDigitPartitionIdentityPart2
import P.Arithmetic.I.IteratedDigitLevelComparison
import P.Arithmetic.E.EquivariantShiftLevelExistence
import P.Arithmetic.N.NearbyPartitionsDistanceBound
import P.Arithmetic.P.PairedPartitionDepthStep
import P.Arithmetic.L.LevelDepthSuccessorStatement
import P.Arithmetic.P.ProjectedUpperComparison
import P.Arithmetic.S.ShiftBoundsFromLevelApproximationPart2
import P.Arithmetic.I.InitialChainTransferForTranslatedCopies
import P.Arithmetic.I.IndependentSumSplitting
import P.Arithmetic.C.CombinationTranslationLinearity
import P.Arithmetic.C.CombinationDistanceIdentity
import P.Arithmetic.C.CoordinateTransferViaComplementaryIndependence
import P.Arithmetic.S.ShearedChainTranslationEstimate
import P.Arithmetic.B.BoxAverageEstimateAssembly
import P.Arithmetic.C.ChainShiftAndLowerComparison
import P.Arithmetic.S.SampledFiberAverageViaNodeEncoding
import P.Arithmetic.E.EnergyStepFromShearedFiberSamples
import P.Arithmetic.A.ApproximateFixedPointIterationPart2
import P.Arithmetic.R.RationalApproximationFromShiftModels
import P.Arithmetic.T.ThreePointCutEnergyApproximation
import P.Arithmetic.I.InitialColumnFromChainEstimates
import P.Arithmetic.S.SuccessorColumnFromProjectedCuts
import P.Arithmetic.D.DiagonalApproximationFromVarianceBounds

namespace ArithmeticCore.ExtendedVars.canTransfer

open ArithmeticCore.E.PreliminaryApproximation

theorem transfer_of_components : primeCombinationLiftStatement := by
  have hBase : IndependentSumSplit := split_independent_sum
  have hExtend : IndependentExtension := extend_independence
  have hPrimeBounds : PrimeParameterBounds := prime_parameter_bounds
  have hScaleBounds : ScaleBounds := scale_bounds
  have hPreBounds : PreTransformBounds := pre_bounds_of_addition pre_addition
  have hBoxAvg : BoxAverageEstimate := box_average_estimate (coordinate_average hBase extract_constant_term
      line_average_distance) shifted_box_estimate
  have hBoxConsequence : EnergyStep := energy_step choose_samples hPrimeBounds hScaleBounds hBoxAvg
  have hScaleAux : ApproximateFixedPoint := find_approximate_fixed_point hPrimeBounds hScaleBounds initialize_box hBoxConsequence
  have hExtensionAux : RationalApproximation := rational_approximation hPrimeBounds hScaleBounds hExtend
      (evaluate_independent_input hExtend)
  have hApproxAux : InitialColumn := initial_column hPrimeBounds hScaleBounds hScaleAux
      (initial_box_comparison hBase) choose_model hExtensionAux
    compare_model_to_reference compare_approximation_to_model diagonal_identity
  have hPreTransformAux : IteratedPreEstimate := iterate_pre single_pre_step hPreBounds
      (preserve_relation_under_pre pre_addition hPreBounds) commute_pre_and_scaling
  have hPrimeApproxAux : SuccessorColumn := successor_column hPrimeBounds hScaleBounds
      (combine_adjacent_models hPrimeBounds hScaleBounds hExtend preserve_distance_under_projection) hExtensionAux
    choose_fourth_term control_fourth_term choose_intermediate_model hPreTransformAux transfer_model_error
        (scaled_model_estimates hExtend) choose_model compare_approximation_to_model compare_scaled_model
  have instAux : DiagonalApproximation := approximation_on_diagonal hPrimeBounds hScaleBounds compare_scales
  exact @prime_combination_lifts_explicit hPrimeBounds hApproxAux hPrimeApproxAux instAux

end ArithmeticCore.ExtendedVars.canTransfer
