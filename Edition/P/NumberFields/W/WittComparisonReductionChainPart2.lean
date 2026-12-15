/- Reading edition
Combines eleven conditional comparison, evaluation, filtration and lifting statements to
derive the final reduction for the auxiliary estimate.
-/

import P.NumberFields.W.WittComparisonReductionStatementsPart2

namespace ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison

theorem final_reduction_of_witt_comparisons (h₁ : scaledComparisonOfFrameComparison) (h₂ : frameComparisonOfStandard)
    (h₃ : standardFrameComparisonReduction) (h₄ : translatedFiltrationReduction)
    (h₅ : StandardFrameEvaluation) (h₆ : translatedConstraintEvaluation) (h₇ : constraintPlaneModelReduction)
        (h₈ : translatedDualityLiftExistence) (h₉ : curveImageInTranslatedStage)
    (h₁₀ : translatedStageDimensionEquality) (h₁₁ : LiesOverExistence) : ScaledWittComparisonReduction :=
  fun hC hM hF hB hS => h₁ (h₂ hF (h₃ (h₄ hC hM hF hB h₈ h₉ h₁₀ h₁₁) h₅ h₆ h₇ hS))

end ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
