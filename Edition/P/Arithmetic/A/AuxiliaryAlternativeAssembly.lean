/- Reading edition
Combines height transfer, auxiliary vanishing, generator existence and definability
results to establish that tangent systems admit either an auxiliary polynomial or bounded
tangent generators.
-/

import P.Arithmetic.Q.QuotientSizeBound
import P.Arithmetic.H.HouseOfOneAndMaximalIndex
import P.Arithmetic.P.PointBoundFromAuxiliaryEstimates
import P.Arithmetic.E.ExceptionalSetFieldTransfer
import P.Arithmetic.S.SmallSolutionHeightBound
import P.Arithmetic.C.CertificateLevelSizeEstimate
import P.Arithmetic.S.ScaledPointBoundAssembly

namespace ArithmeticCore.PointBounds2
open ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound

theorem auxiliary_alternative_holds : ScaledPointBound :=
  rounding_balance_identity (point_bound_from_aux quot_of_size_bound direction_selection) exceptional_transfer
      small_solution_height_bound level_size_estimate

end ArithmeticCore.PointBounds2
