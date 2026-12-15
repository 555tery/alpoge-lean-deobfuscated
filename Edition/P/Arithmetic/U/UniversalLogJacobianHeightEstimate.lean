/- Reading edition
Combines dual derivation existence and pointwise logarithmic Jacobian bounds to establish
the universal height estimate with a linear error term.
-/

import P.Arithmetic.P.PairHeightAndGeneralizedAbcConsequences
import P.Arithmetic.W.WeightedDifferentialsAndHeightStatements

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

theorem frames_of_log_jacobian_bounds : Frames2 := V.SmallHeight.towerHeightBound_holds
    V.LogJacobianBounds.finite_dual_derivations_exist V.LogJacobianBounds.log_jacobian_point_bound Set.univ
    V.binomialRowFactor

end ArithmeticCore.ImportedLogarithmicSpecialAck
