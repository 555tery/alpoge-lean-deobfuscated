/- Reading edition
Defines the specialized length, certificate depth, elimination bound, imported threshold
and combined input size for the coordinate dual estimates.
-/

import P.Arithmetic.S.SquarefreeHeightRecursionParameters
import P.Arithmetic.A.AuxiliaryPolynomialGrowthParameters
import P.Arithmetic.S.ShearedBinaryFormFactorizationData
import P.Arithmetic.N.NumberFieldCoordinateReductionData
import P.Arithmetic.E.ExplicitTowerBoundsForAbcConstants

namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
open ArithmeticCore.Gadget

def auxiliaryLength2 (q t : ℕ) : ℕ := auxiliaryLength (LocalCertificateExistence.rootAuxiliaryOffset q) q t

def specializedCertificateDepth (q t : ℕ) : ℕ := LocalCertificateExistence.certificateDepth q (auxiliaryLength2 q t)

def specializedEliminationBound (q t : ℕ) : ℕ := LocalCertificateExistence.certificateSizeBound q (auxiliaryLength2 q t)

def dimensionBound2 (d q t : ℕ) : ℕ := auxiliaryLengthBound (LocalCertificateExistence.rootAuxiliaryOffset q) (LocalCertificateExistence.certificateDepth q) (LocalCertificateExistence.certificateSizeBound q) d q t

def importedHeightMultiplier (d q t : ℕ) : ℕ :=
  squarefreeHeightConstant factorizationConstant E.importedConstantZero importedBlockSize (LocalCertificateExistence.rootAuxiliaryOffset q) (LocalCertificateExistence.certificateDepth q) (LocalCertificateExistence.certificateSizeBound q) d q t

def towerInput2 (d q t : ℕ) : ℕ := d + q + auxiliaryLength2 q t

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
