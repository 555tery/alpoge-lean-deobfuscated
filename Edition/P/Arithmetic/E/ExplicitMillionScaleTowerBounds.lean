/- Reading edition
Extracts an abc triple tower bound with multiplier one million and a height double tower
bound with multiplier half a million from a common transfer result.
-/

import P.Arithmetic.C.ConditionalExplicitAbcAndHeightBounds
import P.Arithmetic.C.ComponentAssemblyTransfer

namespace ArithmeticCore

theorem abc_triple_tower_million : StatementData.AbcTripleTowerMillion :=
    (HasUniformCoordinateApproximation.explicit_bounds_of_preliminary ExtendedVars.canTransfer.transfer_of_components).1

theorem height_double_tower_half_million : StatementData.HeightDoubleTowerHalfMillion :=
    (HasUniformCoordinateApproximation.explicit_bounds_of_preliminary ExtendedVars.canTransfer.transfer_of_components).2

end ArithmeticCore
