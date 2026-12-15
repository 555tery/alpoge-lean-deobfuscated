/- Reading edition
Defines a height multiplier from a two-argument prime selection bound evaluated at an
auxiliary size and the imported block size.
-/

import P.Arithmetic.C.CoordinateDualGrowthParameters
import P.Arithmetic.E.ExplicitTowerGrowthConstants
import P.Arithmetic.T.TowerBoundReductionStatements

namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
open ArithmeticCore.Gadget

def dualDegreeBound (d q t : ℕ) : ℕ := (exponentR2 q t ^ 2 + 10) * (d + 1) + specializedCertificateDepth q t + 1

def primeSelectionMultiplier (B : ℕ → ℕ → ℕ) (d q t : ℕ) : ℕ :=
  parameterBound4 factorizationConstant (LocalCertificateExistence.rootAuxiliaryOffset q) (specializedCertificateDepth q t) d q t (B (dualDegreeBound d q t) (importedBlockSize (dimensionBound2 d q t)))
    ((B (dualDegreeBound d q t) (importedBlockSize (dimensionBound2 d q t)) + 1) * importedBlockSize (dimensionBound2 d q t))

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
