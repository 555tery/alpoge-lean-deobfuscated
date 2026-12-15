/- Reading edition
The explicit degree bound agrees definitionally with the imported bound obtained by
sixteen iterations of the jump operation. The equivalence for uniform point counts then
transfers the bound on rational points of smooth curves of genus at least two over number
fields.
-/

import Statements.UniformMordellCountDefinitions
import P.Curves.I.ImportedPointAndModelBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace Uniformity

theorem bound : @UniformMordellCount.Arithmetic.CurveBounds.degreeBound = @_root_.ArithmeticCore.CurveBounds2.sixteenJumpPointBound := rfl

theorem target_matches : UniformMordellCount.Statement ↔ (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedUniformMordellCount) := by
  unfold UniformMordellCount.Statement
  rw [bound]
  exact PointData2.points _

theorem published_result : UniformMordellCount.Statement := target_matches.mpr _root_.ArithmeticCore.SmoothCurveData.importedUniformMordellCount

end Uniformity

end
