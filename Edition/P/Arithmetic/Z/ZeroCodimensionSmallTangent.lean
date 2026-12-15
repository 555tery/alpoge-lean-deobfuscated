/- Reading edition
Establishes the small tangent condition in zero codimension for nonzero coordinates, an
identity tangent matrix and a nonnegative bound.
-/

import P.Arithmetic.S.SmallTangentAndLogSumStatements
import P.Arithmetic.K.KernelLocalHeightAndCountingEstimates

namespace ArithmeticCore.FixedDegree2

theorem small_tangent_of_zero_codimension : SmallTangentOfZeroCodimension :=
  fun _ _ _ _ _ _ _ hs hX hx hV => StageChainConstructionAssembly.NumberFieldCase.exists_bounded_vecMul_of_identity hs hx hV hX

end ArithmeticCore.FixedDegree2
