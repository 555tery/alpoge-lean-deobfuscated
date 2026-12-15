/- Reading edition
Shows that an element of a larger intermediate field generated over a smaller one by
algebraic constants requires only constants belonging to the larger field.
-/

import P.Hypersurfaces.A.ArithmeticOrbitFinitenessAssembly
import P.Hypersurfaces.A.AlgebraicConstantJoinDescent
set_option autoImplicit false

namespace SmoothHypersurfaces2
theorem descend_algebraic_constants : ConstantAdjoinDescent := fun _ _ _ _ _ _ _ _ _ _ _ _ => AlgebraicConstantDescent.mem_sup_adjoin_algebraic_inter
end SmoothHypersurfaces2
