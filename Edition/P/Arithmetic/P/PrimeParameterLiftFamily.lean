/- Reading edition
Combines an independent sum decomposition, an extension of independence and numerical
prime parameter bounds to establish the lifting family.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationFramework
import P.Arithmetic.I.IntervalCombinationAndTowerConstruction
import P.Arithmetic.M.MonotoneLiftBoundsAndCombinations
import P.Arithmetic.P.PrimeParameterEstimates
import P.Arithmetic.P.PreliminaryScaleInequalities
import P.Arithmetic.I.IndependentExtensionExistence
import P.Arithmetic.P.ProjectionDistanceBoundTransfer
import P.Arithmetic.A.ApproximateShiftInvarianceTransfer
import P.Arithmetic.P.PrependDigitLevelComparison
import P.Arithmetic.S.ShiftedParameterLevelComparison
import P.Arithmetic.E.EquivariantProjectedCutExistence
import P.Arithmetic.P.ProjectedThreePointCutComparison
import P.Arithmetic.V.VarianceControlOfLevelDistance
import P.Arithmetic.F.FirstDigitLineDecomposition
import P.Arithmetic.D.DigitPrependingPreservesOrder
import P.Arithmetic.L.LiftingComparisonsByDigitPrepending
import P.Arithmetic.P.ProjectionCommutesWithDigitPrepending
import P.Arithmetic.D.DiagonalDigitPartitionIdentity
import P.Arithmetic.I.IteratedDigitLevelComparison
import P.Arithmetic.E.EquivariantShiftLevelExistence
import P.Arithmetic.N.NearbyPartitionsDistanceBound
import P.Arithmetic.P.PairedPartitionDepthStep
import P.Arithmetic.L.LevelDepthSuccessorStatement
import P.Arithmetic.P.ProjectedUpperComparison
import P.Arithmetic.S.ShiftBoundsFromLevelApproximation
import P.Arithmetic.I.InitialChainTransferBound
import P.Arithmetic.I.IndependentSumSplitting
import P.Arithmetic.C.CombinationTranslationLinearity
import P.Arithmetic.C.CombinationDistanceIdentity
import P.Arithmetic.I.IndependentCoordinateTransferSplitting
import P.Arithmetic.S.ShearedChainTransferEstimate
import P.Arithmetic.B.BoxAverageEstimateAssembly
import P.Arithmetic.C.ChainCoordinateShiftAndLowerBounds
import P.Arithmetic.S.SampledGenericFiberAverage
import P.Arithmetic.B.BoxEnergyStepByFiberAveraging
import P.Arithmetic.A.ApproximateFixedPointIteration
import P.Arithmetic.R.RationalApproximationByLevelReduction
import P.Arithmetic.B.BoxCutApproximationAtSix
import P.Arithmetic.I.InitialColumnConstruction
import P.Arithmetic.S.SuccessorColumnConstruction
import P.Arithmetic.D.DiagonalApproximationFromVariance
import P.Arithmetic.H.HalfScaleDistanceEstimate
import P.Arithmetic.L.LineTestFamilyConstruction
import P.Arithmetic.W.WeightedNormDefectEstimate
import P.Arithmetic.T.TwoNodeTruncationEstimate
import P.Arithmetic.L.LineFamilyNormAndInterpolation
import P.Arithmetic.S.SuccessiveLevelSymmetry
import P.Arithmetic.T.TwoNodeLineIdentities
import P.Arithmetic.H.HarmonicLevelDistanceEstimates
import P.Arithmetic.N.NumericalSlackForLineDefects
import P.Arithmetic.G.GoodPrimeLineParameterBounds
import P.Arithmetic.I.IntegerStepLiftsOfLevelWitnesses
import P.Arithmetic.R.ReductionOfLiftedCombinations
import P.Arithmetic.W.WeightedCombinationRationalModel
import P.Arithmetic.L.LineFiberFromWeightedAverage
import P.Arithmetic.R.RadiusDoublingFromLineFibers
import P.Arithmetic.I.InitialRadiusFromPreliminaryInduction
import P.Arithmetic.L.LevelApproximationByRadiusGrowth
import P.Arithmetic.D.DensityApproximationFromLevelBounds

namespace ArithmeticCore.E.PrimeLifting

open ArithmeticCore.E.PreliminaryApproximation

theorem provide_lifts : LiftFamily := by
  have hBase : IndependentSumSplit := split_independent_sum
  have hExtend : IndependentExtension := extend_independence
  have hPrimeParameters : PrimeParameterBounds := prime_parameter_bounds
  have hScaleBounds : ScaleBounds := scale_bounds
  have hPreBounds : PreTransformBounds := pre_bounds_of_addition pre_addition
  have hBoxAvg : BoxAverageEstimate := box_average_estimate (coordinate_average hBase extract_constant_term
      line_average_distance) shifted_box_estimate
  have hBoxConsequence : EnergyStep := energy_step choose_samples hPrimeParameters hScaleBounds hBoxAvg
  have hApproximateFixedPoint : ApproximateFixedPoint :=
      find_approximate_fixed_point hPrimeParameters hScaleBounds initialize_box hBoxConsequence
  have hExtensionAux : RationalApproximation := rational_approximation hPrimeParameters hScaleBounds hExtend
      (evaluate_independent_input hExtend)
  have hApproxAux : InitialColumn := initial_column hPrimeParameters hScaleBounds hApproximateFixedPoint
      (initial_box_comparison hBase) choose_model hExtensionAux
    compare_model_to_reference compare_approximation_to_model diagonal_identity
  have hIteratedPreEstimate : IteratedPreEstimate :=
    iterate_pre single_pre_step hPreBounds (preserve_relation_under_pre pre_addition hPreBounds) commute_pre_and_scaling
  have hPrimeApproxAux : SuccessorColumn := successor_column hPrimeParameters hScaleBounds
      (combine_adjacent_models hPrimeParameters hScaleBounds hExtend preserve_distance_under_projection) hExtensionAux
    choose_fourth_term control_fourth_term choose_intermediate_model hIteratedPreEstimate transfer_model_error
        (scaled_model_estimates hExtend) choose_model compare_approximation_to_model compare_scaled_model
  have hDiagonalApproximation : DiagonalApproximation := approximation_on_diagonal hPrimeParameters hScaleBounds compare_scales
  exact @assemble_lifts hPrimeParameters hApproxAux hPrimeApproxAux hDiagonalApproximation half_scale_distance
      choose_test_family tail_distance level_induction_of_width_params adjacent_level_order line_norm_bounds
      parameters_at_each_prime
    approximate_weighted_points reduction_distance control_sum_defect two_point_identities normalized_average_distance
        approximate_weighted_sum approximate_fibre extend_to_larger_size small_size_lifts
    induct_on_size conclude_lift_family

end ArithmeticCore.E.PrimeLifting
