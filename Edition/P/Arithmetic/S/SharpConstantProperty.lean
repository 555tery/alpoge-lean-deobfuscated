/- Reading edition
Establishes the stated property for a composite bound built from the imported sharp
constant by applying an imported general lemma.
-/

import P.Arithmetic.E.ExplicitPolynomialValueApplications

namespace ArithmeticCore.Effective.SharpConstantFact

open ArithmeticResults ArithmeticResults.PolynomialSieveBounds

theorem sharp_constant_property :
    EffectivePowerFreeBoxDensity (powerFreeBoxThreshold (composedConstSharp polynomialTransferDenominator
        polynomialTransferConstant ExplicitConstantsForm2.importedSharpConstant)) :=
  multivariate_parametric_bound _ PolynomialValueApplications.sharp_composed_bound

end ArithmeticCore.Effective.SharpConstantFact
