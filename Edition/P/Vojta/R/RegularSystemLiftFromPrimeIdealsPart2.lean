/- Reading edition
Combines restricted Jacobian nonvanishing, a prime ideal preserving free variables, and
lifting through a prime quotient to establish regular system lifting.
-/

module
public import P.Vojta.R.RationalExtensionAndRelationReductions
public import P.Arithmetic.R.RestrictedJacobianNonvanishing
public import P.Arithmetic.F.FreeVariablePreservingPrimeConstruction
public import P.Arithmetic.L.LocalPointFromPrimeQuotient
public import P.Arithmetic.R.RegularLiftFromPrimeQuotient

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.SubstMap
open ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting

theorem regular_system_lift_holds : RegularSystemExtension :=
  regular_system_lift_reduction jacobian_eval_ne_zero_of_regular exists_prime_below_of_jacobian_not_mem prime_point_specialization

end ArithmeticCore.V.Main7.SubstMap
