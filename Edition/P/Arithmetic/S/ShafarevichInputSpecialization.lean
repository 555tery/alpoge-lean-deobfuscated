/- Reading edition
Supplies a Jacobian determinant estimate outside a polynomial zero set and a bound on
integral points of a plane curve after excluding points reached by nonconstant polynomial
parametrisations over ℚ.
-/

import P.Arithmetic.C.ClosedFormAckermannDiophantineBoundsPart2
import P.Arithmetic.F.FinalExplicitBounds
import P.Arithmetic.J.JacobianHeightEstimate
import P.Arithmetic.P.PlaneCurveDimensionCounting

namespace ArithmeticCore.Deduction2.BinaryValues2

theorem binary_jacobian_determinant_bound : BinaryJacobianDeterminantBound := jacobian_estimate_holds _ _ ArithmeticCore.EffectiveDiophantineBounds2.Closed2.ack_twelve_base_height_bound

theorem auxiliary_arithmetic_input : IntegralPointBoundOffPolynomialCurves := uniform_count_of_curve_dimension _ ArithmeticCore.FinalExplicitBounds.auxiliary_arithmetic_input

end ArithmeticCore.Deduction2.BinaryValues2
