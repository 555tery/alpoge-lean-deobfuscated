/- Reading edition
Combines auxiliary results to show that every well-formed rule system admits a pair of
natural numbers witnessing grade exposure.
-/

import P.Arithmetic.G.GaussianModelAndFrameSpreadReduction
import P.Arithmetic.S.ScaleEvaluationAndResidueReduction
import P.Arithmetic.S.ScaledWittDimensionComparison
import P.Arithmetic.I.InfiniteDepthModelFromPairedProcesses
import P.Arithmetic.C.ConstraintReductionAndLimitComparison
import P.Arithmetic.L.LatticeRealizationByFiniteIndexBounds
import P.Arithmetic.R.RuleInequalityApproximationTransfer

namespace ArithmeticCore

theorem hRule : gradeExposedConj :=
  G.thresholds_of_frame_spread_inputs (G.witt_comparison_of_scale_compatibility G.scale_eval_compat_holds)
      (G.infinite_depth_model_of_adapted _)
    (G.limit_comparison_of_stage_comparison _) (G.lattice_realization _) (B.rule_system_approximation_transfer _)

end ArithmeticCore
