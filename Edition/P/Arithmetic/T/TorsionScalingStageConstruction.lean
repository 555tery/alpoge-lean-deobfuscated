/- Reading edition
Combines tangent alternatives, nonsingular column choices, torsion chart conditions and
local logarithmic estimates to establish stage construction from scaling.
-/

import P.Arithmetic.S.StageConstructionViaTorsionChartBounds
import P.Arithmetic.S.SectionMassGrowthImplication
import P.Arithmetic.G.GrowthConditionedStatementAliases

namespace ArithmeticCore.FixedDegree2

theorem assemble_torsion_with_growth (hz : SmallTangentOfZeroCodimension) (hh : LargeCoordinateOfNoSmallTangent) (hb : ParameterBoundStatement) (hfc : NonsingularColumnChoicesExist) (hn : TorsionCutParameterBound) (hfi : TorsionScaleAdmissibility)
    (hu : TorsionNonvanishingCondition) (he : TorsionCoordinateHeightBound) (hrel : TorsionChartEquationsVanish) (hinf : InfinitePlaceChartBoundFromGrowth) (hfin : FinitePlaceChartBound)
    (hBetaLogSum : IndexedBetaLogSumBoundFromGrowth) (hg : DiagonalLogSumBoundFromGrowth) (hm : SectionMassInequalityFromGrowth) (hx : FiniteScaleLogSumBound) (productConfig : UnindexedBetaLogSumLowerBound) (hLocalLowerBound : CoordinatePowerLocalLogLowerBound) : StageConstructionFromScaling := fun hF =>
  assemble_torsion_evaluation hz hh hb hfc hn hfi hu he hrel
    (hinf hF) hfin (hBetaLogSum hF) (hg hF) (hm hF) hx productConfig hLocalLowerBound hF

end ArithmeticCore.FixedDegree2
