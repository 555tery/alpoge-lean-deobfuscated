/- Reading edition
Combines tangent matrix estimates, finite-place rectangle conditions, injective form
evaluation, nonsingular column choices and torsion scale admissibility to establish the
stage chain construction.
-/

import P.Arithmetic.S.StageChainConstructionAssembly
import P.Arithmetic.T.TorsionScalingStageConstruction
import P.Arithmetic.T.TangentJacobianCramerBound
import P.Arithmetic.R.RectanglePlaceMatrixConditions
import P.Arithmetic.I.InjectiveLogTangentFormEvaluation
import P.Arithmetic.F.FiniteRectangleAndOrderEncoding
import P.Arithmetic.F.FieldConstantBoundFromGrowth
import P.Arithmetic.Z.ZeroCodimensionSmallTangent
import P.Arithmetic.C.CoordinateHeightLowerBound
import P.Arithmetic.L.LocalDerivativeParameterBounds
import P.Arithmetic.N.NonsingularColumnChoices
import P.Arithmetic.T.TorsionCutParameterBounds
import P.Arithmetic.T.TorsionScaleAdmissibility
import P.Arithmetic.P.PivotedFactorDiagonalNonvanishing
import P.Arithmetic.T.TorsionCoordinateHeightEstimates
import P.Arithmetic.T.TorsionChartEquationVanishing
import P.Arithmetic.I.InfinitePlaceChartEstimates
import P.Arithmetic.F.FinitePlaceChartBoundPart2
import P.Arithmetic.I.IndexedBetaLogSumLowerBound
import P.Arithmetic.P.PivotedStageDiagonalLogLowerBound
import P.Arithmetic.S.SectionMassInequalityFromGrowth
import P.Arithmetic.F.FiniteScaleLogSumBound
import P.Arithmetic.U.UnindexedBetaLogSumBound
import P.Arithmetic.C.CoordinatePowerLocalHeightBound

namespace ArithmeticCore.FixedDegree2

theorem combine_component : StageChainConstructionAssembly :=
  assemble_stage_construction tangent_cramer_bound_holds finite_place_rectangle_condition injective_form_evaluation_holds
      finite_rectangle_order_encoding field_constant_bound_from_growth
    (assemble_torsion_with_growth small_tangent_of_zero_codimension exists_coordinate_height_lower_bound
        local_derivative_bounds nonsingular_column_choices_exist torsion_cut_parameter_bound torsion_scale_admissibility
      torsion_nonvanishing_condition torsion_coordinate_height_bound torsion_chart_equations_vanish
          infinite_place_chart_bound_from_growth finite_place_chart_bound2
      (fun _ => indexed_beta_log_sum_lower_bound) (fun _ =>
          diagonal_log_sum_lower_bound) section_mass_inequality_from_growth finite_scale_log_sum_bound
          unindexed_beta_log_sum_lower_bound local_sign_height_estimate)

end ArithmeticCore.FixedDegree2
