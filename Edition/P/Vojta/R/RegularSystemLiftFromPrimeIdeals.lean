/- Reading edition
Combines restricted Jacobian nonvanishing, a prime ideal preserving free variables, and
lifting through a prime quotient to establish regular system lifting.
-/

import P.Vojta.K.KernelRelationsAndPrimeLifting
import P.Arithmetic.P.PrimeWithIndependentFreeVariables
import P.Arithmetic.P.PrimeQuotientLocalPointLift

section

noncomputable section
namespace ArithmeticCore.V.HeightBounds3.SubstMap
open ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting

theorem regular_system_lift_holds : RegularSystemExtension :=
  regular_system_lift_reduction jacobian_eval_ne_zero_of_regular exists_prime_below_of_jacobian_not_mem prime_point_specialization

end ArithmeticCore.V.HeightBounds3.SubstMap
