/- Reading edition
Defines the proposition that primitive recursive exponentiation and arithmetic closure
imply computability of the integral coordinate transfer bound.
-/

import P.Arithmetic.N.NaturalArithmeticComputabilityStatements
import P.ExplicitBounds.N.NumberFieldReductionParameters
import P.ExplicitBounds.I.IntegralCoordinateTransferDefinitions

namespace ArithmeticCore.E.AdmissibleBounds

def transferBoundComputability : Prop := NatPowPrimrec → ComputableNatArithmetic →
    Computable ArithBounds.IntegralCoordinateTransfer.transferBound

end ArithmeticCore.E.AdmissibleBounds
