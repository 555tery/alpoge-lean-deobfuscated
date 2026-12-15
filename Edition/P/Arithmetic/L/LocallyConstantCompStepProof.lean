/- Reading edition
Proves composition preserves local constancy over copy families by mapping two locally
constant functions through a base-change map.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

namespace ArithmeticCore.ValuedFunctionFields

theorem locally_constant_comp_step : LocallyConstantCompStep := fun _ hMapBase L Ω _ _ _ t hb f _ _ hf hφ hψ => IsAdmissiblePlaceFunction.map₂ (hMapBase L Ω t hb) f hf hφ hψ

end ArithmeticCore.ValuedFunctionFields
