/- Reading edition
Combines section degree, evaluation defect and local pairing estimates to establish total
defects at zero, fiber degree bounds, prime power estimates and shifted fiber comparisons.
-/

import P.NumberFields.D.DegreeAsIntegerStepWeightSum
import P.NumberFields.Z.ZeroEvaluationAndFiberBoundFramework
import P.NumberFields.S.SectionHeightAndAdaptedEvaluationStep
import P.NumberFields.F.FiberPairingsAndShearedStepComparisons
import P.NumberFields.S.ScaledInverseDegreeBounds
import P.NumberFields.S.SupportValuationEvaluationDefect
import P.NumberFields.A.AdaptedEvaluationTowerSummation
import P.NumberFields.N.NegativeShiftEstimatesCopy
import P.NumberFields.A.ArithmeticSupportEstimateAssemblyPart3

namespace ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary

theorem total_zero_eval_defect_bound : TotalZeroEvalDefectBound :=
  torsionSum (step_defect_of_eval_and_shift (eval_degree_bound_holds GenericFiberDegreeEstimates.matrix_volume_degree_bound)
      zero_shift_degree_upper_bound) GenericFiberDegreeEstimates.section_degree_lower_bound
      degree_eq_neg_sum_index_weight

theorem generic_fiber_degree_upper_bound : PositiveEvaluationDegreeBound :=
  negative_shift_estimate_holds (tower_bound_of_step_volume_and_sum (eval_step_of_shift_and_local_defect
      (coprime_eval_degree_bound_holds GenericFiberDegreeEstimates.matrix_volume_degree_bound)
      local_eval_defect_lower_bound)
    (fiber_step_degree_bound_holds GenericFiberDegreeEstimates.matrix_volume_degree_bound) degree_eq_neg_sum_index_weight)
        GenericFiberDegreeEstimates.section_degree_lower_bound

theorem prime_power_fiber_bound : PrimePowerFiberDistanceBound :=
    prime_power_distance_of_aux_bounds total_zero_eval_defect_bound (fiber_pairing_of_section_heights
    section_eval_local_height_lower_bound)

theorem shifted_fiber_comparison_bound : ExistsLevelRelativeHeightBound :=
    tower_comparison_holds total_zero_eval_defect_bound (fiber_rel_bound_of_sheared_sections
    sections_le_sheared_fiber_steps)

end ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
