/- Reading edition
Combines the amplification scale bounds with the uniform approximation reduction to
establish the length to selection implication for tower constants.
-/

import P.Arithmetic.S.SelectionFromLargePointScaleBounds
import P.Arithmetic.A.AmplificationFactorScaleEstimates

namespace ArithmeticCore.ConstantTuple2.Sized2

theorem length_to_selection_reduction : TowerConstants2.lengthToSelectionReduction :=
    length_to_selection_of_large_point_bound amplification_scale_bounds

end ArithmeticCore.ConstantTuple2.Sized2
