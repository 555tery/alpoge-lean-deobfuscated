/- Reading edition
Defines the proposition that two height-tail inputs together imply the cell decomposition
property for algebraically independent parameters over valuation rings.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates
import P.Arithmetic.W.WeightedDifferentialsAndHeightStatements

namespace SmoothHypersurfaces2.Vojta

def heightTailImpliesCellDecomposition : Prop := ArithmeticCore.ImportedLogarithmicSpecialAck.ExistsMaximalLogJacobian → ArithmeticCore.ImportedLogarithmicSpecialAck.ValuationCoverCompactness → CellDecomposition

end SmoothHypersurfaces2.Vojta
