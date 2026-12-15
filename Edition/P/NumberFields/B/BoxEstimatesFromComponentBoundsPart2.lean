/- Reading edition
Combines filtration, local value, Busemann, relative height, and generic fiber estimates
to establish the full box estimates with constant 2000.
-/

import P.NumberFields.B.BoxDefectStatementsPart2
import P.NumberFields.L.LocalFiltrationAndBusemannEstimatesPart2
import P.NumberFields.R.RelativeHeightAwayFromPrimeBoundsPart2
import P.NumberFields.S.SaturatedFiltrationFiberBoundsPart2

namespace ArithmeticCore.NumberFields.BoxEstimates
open ArithmeticCore.NumberFields.SlopeEstimates

theorem box_estimates_of_components (boxDefect : BoxDefectLowerBound) (subspaceDefect : SubspaceDefectBounds) (step : StepDegreeLowerBound) (extension : BaseGradedFamilyBound)
    (invariant : LocalValueInvariance) (lipschitz : LocalContinuityBounds) (indicator : LocalValueScaledIndicator) (boundedTwist : LocalValueBoxSumUpperBound)
    (pairingNonneg : ConstrainedValueJoinDefectBound) (parameter_bounds : IntervalFiltrationValueBound) (upperRay : BusemannBoxSumLowerBound2) (cross : ScaledBusemannGramGapBound)
    (awayBounds : RelativeHeightAwayBounds) (triangle : RelativeHeightAwayTriangle) (index : RelativeHeightAwayJoinMeetBounds)
    (exists_of_lt_card : IntegralSupportDataExist) (height : HeightSumEstimate) (reduction : TowerExcessBound) (auxiliary_structure_of_components : PositiveEvaluationDegreeBound)
    (auxBound10 : PrimePowerFiberDistanceBound) (level : ExistsLevelRelativeHeightBound) : allDataBoxEstimates := fun A =>
  { nonneg := by norm_num
    box := ⟨boxDefect A, subspaceDefect A, step A, extension A⟩
    twist := ⟨invariant A, lipschitz A, indicator A, boundedTwist A, pairingNonneg A, parameter_bounds A, upperRay A, cross A⟩
    len := ⟨awayBounds A, triangle A, index A⟩
    saturated_of_lift_base := ⟨exists_of_lt_card A, @height A, @reduction A, @auxiliary_structure_of_components A, @auxBound10 A, @level A⟩ }

end ArithmeticCore.NumberFields.BoxEstimates
