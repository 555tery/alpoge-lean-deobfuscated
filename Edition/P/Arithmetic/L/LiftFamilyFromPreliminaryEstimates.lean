/- Reading edition
Assembles independence results, prime parameter bounds, and the remaining level induction
estimates to establish the lift family conclusion under the prescribed growth assumptions.
-/

import P.Arithmetic.C.ComponentAssemblyTransfer
import P.Arithmetic.H.HalfScaleDistanceEstimatePart3
import P.Arithmetic.L.LineTestFamilyConstructionPart3
import P.Arithmetic.W.WeightedNormDefectEstimatePart3
import P.Arithmetic.T.TwoNodeTruncationEstimatePart3
import P.Arithmetic.J.JoinedRayLineEstimatesPart2
import P.Arithmetic.S.SuccessiveLevelSymmetryPart3
import P.Arithmetic.T.TwoNodeJoinedRayIdentitiesPart2
import P.Arithmetic.H.HarmonicLevelDistanceEstimatesPart3
import P.Arithmetic.N.NumericalSlackForLineDefectsPart3
import P.Arithmetic.G.GoodPrimeLineParameterBoundsPart3
import P.Arithmetic.I.IntegerStepLiftsOfLevelWitnessesPart3
import P.Arithmetic.R.ReductionOfLiftedCombinationsPart3
import P.Arithmetic.W.WeightedCombinationRationalModelPart3
import P.Arithmetic.L.LineFiberFromWeightedAveragePart3
import P.Arithmetic.R.RadiusDoublingFromLineFibersPart3
import P.Arithmetic.I.InitialRadiusFromPreliminaryInductionPart3
import P.Arithmetic.A.AllLevelsByRadiusDoublingPart2
import P.Arithmetic.L.LiftFamilyFromLevelApproximations

namespace ArithmeticCore.E.PrimeLifting

open ArithmeticCore.E.PreliminaryApproximation ArithmeticCore.ExtendedVars.canTransfer

theorem provide_lifts : PrimeCombinationFrameLifts := by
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
  have hPreTransformAux : IteratedPreEstimate :=
    iterate_pre single_pre_step hPreBounds (preserve_relation_under_pre pre_addition hPreBounds) commute_pre_and_scaling
  have hPrimeApproxAux : SuccessorColumn := successor_column hPrimeBounds hScaleBounds
      (combine_adjacent_models hPrimeBounds hScaleBounds hExtend preserve_distance_under_projection) hExtensionAux
    choose_fourth_term control_fourth_term choose_intermediate_model hPreTransformAux transfer_model_error
        (scaled_model_estimates hExtend) choose_model compare_approximation_to_model compare_scaled_model
  have hFinalAux : DiagonalApproximation := approximation_on_diagonal hPrimeBounds hScaleBounds compare_scales
  exact @assemble_lifts hPrimeBounds hApproxAux hPrimeApproxAux hFinalAux half_scale_distance choose_test_family
      tail_distance level_induction_of_width_params adjacent_level_order line_norm_bounds parameters_at_each_prime
    approximate_weighted_points reduction_distance control_sum_defect two_point_identities normalized_average_distance
        approximate_weighted_sum approximate_fibre extend_to_larger_size small_size_lifts
    induct_on_size conclude_lift_family

end ArithmeticCore.E.PrimeLifting
