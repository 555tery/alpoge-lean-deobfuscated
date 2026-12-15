/- Reading edition
Combines auxiliary estimates to obtain a box estimate and then uses it with further inputs
to establish the concluding bound.
-/

import P.NumberFields.A.AllDegreesBoxEstimateAssembly
import P.NumberFields.U.UnitIntervalIntegrationForIntegerSteps
import P.NumberFields.E.ExtendedFiltrationGradedFamily
import P.NumberFields.G.GroupActionPreservesLocalHeights
import P.NumberFields.L.LocalFiltrationValueOnIndicators
import P.NumberFields.S.SummingLocalRelativeHeightTriangles
import P.NumberFields.B.BoxDefectBoundAssemblyPart3
import P.NumberFields.W.WeightedMapVectorSumBoundPart3
import P.NumberFields.I.IntegerStepMapVectorFormulaPart3
import P.NumberFields.C.ConvolutionStepDefectSummabilityPart3
import P.NumberFields.R.ReductionConvolutionStepBoundPart3
import P.NumberFields.R.ReductionConvolutionIntegralBoundPart3
import P.NumberFields.R.ReductionDistanceAndGramEstimatesPart3
import P.NumberFields.R.ReductionDistancesControlledByJoinDefect
import P.NumberFields.G.GlobalJoinDefectBoundsFromComponents
import P.NumberFields.A.AdjustedDegreeAndIntervalRemovalResultsPart3
import P.NumberFields.L.LocalLipschitzBoundsCopy
import P.NumberFields.S.ShearMatrixJoinMeetDegreeBound
import P.NumberFields.W.WeightedJoinDefectSummabilityPart3
import P.NumberFields.L.LocalBoxDefectConsequencesPart3
import P.NumberFields.G.GramGapCorrectionForBusemannSums
import P.NumberFields.W.WeightedGridConvolutionEstimatePart3
import P.NumberFields.D.DyadicLiftedConvolutionEstimatePart3
import P.NumberFields.G.GrowthFunctionLatticeIdentitiesPart3
import P.NumberFields.G.GridFormulaForLiftedConvolutionPart3
import P.NumberFields.R.RelativeHeightFinalTheoremsMirror
import P.NumberFields.A.ArithmeticSupportEstimateAssemblyPart3
import P.NumberFields.E.EvaluationDefectAndFiberBoundAssemblyPart3

namespace ArithmeticCore.NumberFields.BoxEstimates
open ArithmeticCore.NumberFields.SlopeEstimates

theorem box_estimate_of_components : BoxDefectLowerBound :=
  Box.box_defect_bound_of_sum_and_reduction
    (Box.map_vector_sum_bound_of_merge
      (LiftedConvolution.grid_bound_of_dyadic_and_grid_sum LiftedConvolution.growth_function_lattice_laws
          (LiftedConvolution.dyadic_bound_of_growth_laws LiftedConvolution.growth_function_lattice_laws)
          LiftedConvolution.map_vector_grid_sum_formula)
      JoinMeetEstimates.index_weight_join_meet_lower_bound (Box.map_vector_step_sum_of_grid_formula
          LiftedConvolution.map_vector_grid_sum_formula) (Box.step_defect_summable_of_growth_laws
          LiftedConvolution.growth_function_lattice_laws))
    (Box.reduction_bounds_of_l1_bound
      (Box.reduction_l1_bound_of_step_bound (Box.reduction_step_bound_of_finiteness
          (Box.step_defect_summable_of_growth_laws LiftedConvolution.growth_function_lattice_laws))
        (Box.map_vector_step_sum_of_grid_formula LiftedConvolution.map_vector_grid_sum_formula)))

theorem combined_bound_of_box_estimate : allDataBoxEstimates :=
  box_estimates_of_components box_estimate_of_components (join_meet_bounds_of_parts
      ⟨JoinMeetEstimates.index_weight_join_meet_lower_bound, JoinMeetEstimates.summable_log_mul_local_join_defect,
      Box.join_meet_reduction_distance_bounds⟩) neg_step_index_weight_le_degree
    extension_labeled_graded_family local_value_invariance local_continuity_bounds local_value_smul_indicator
        (LiftedConvolution.box_sum_upper_bound_of_box_defect box_estimate_of_components)
    JoinMeetEstimates.adjusted_degree_join_meet_bound JoinMeetEstimates.interval_removal_bounds3
        busemann_box_sum_lower_bound2 LiftedConvolution.scaled_local_bound_of_box_sum
        StrictMeasuredSystem.strict_measured_system_holds relative_height_away_triangle
    StrictMeasuredSystem.rel_height_triangle_bounds GenericFiberDegreeEstimates.exists_saturated_filtration
        GenericFiberDegreeEstimates.generic_fiber_degree_bound GenericFiberDegreeEstimates.weighted_fiber_reduction_error_bound
        TowerAuxiliary.generic_fiber_degree_upper_bound
    TowerAuxiliary.prime_power_fiber_bound TowerAuxiliary.shifted_fiber_comparison_bound

end ArithmeticCore.NumberFields.BoxEstimates
