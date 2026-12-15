/- Reading edition
Packages seven previously established assertions into a conjunction, including the
existence of Witt coordinate representatives and compatible lifts.
-/

import P.NumberFields.W.WittDualityLifting
import P.NumberFields.L.LabelSymmetryWittTransport
import P.NumberFields.S.StageFrameValuationInvariance
import P.NumberFields.G.GaussianWittActionApproximation
import P.NumberFields.T.TranslatedPairDistanceReductionPart4
import P.NumberFields.A.AffineWeightedLatticeComparison
import P.NumberFields.W.WittComparisonFinalAssembly

namespace ArithmeticCore.NumberFields.CMFieldProperties2

theorem witt_lifting_results :
    wittDualityLiftingStatement ∧ asymptoticWittTransportStatement ∧ stageFrameInvariance ∧
        gaussianWittActionApproximation ∧ translatedPairDistanceReduction ∧ latticeExpressionComparisonReduction ∧
      ScaledWittComparisonReduction :=
  ⟨WittCharacterDuality.witt_duality_lifting, HasLabelSymmetry.asymptotic_witt_transport, stage_frame_invariance,
      GaussianWittApproximation.gaussian_witt_action_approximation, translated_pair_distance_reduction2,
    lattice_expression_comparison_reduction, ScaledWittComparison.final_glue_reduction⟩

end ArithmeticCore.NumberFields.CMFieldProperties2
