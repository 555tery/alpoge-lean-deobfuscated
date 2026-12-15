/- Reading edition
Defines amplification and squaring operations on growth bounds and combines them with
block sizes and height thresholds to specify an abc variant constant.
-/

import P.Arithmetic.U.UniformRuleSystemThresholds
import P.Arithmetic.E.ExplicitQuadraticGrowthParameters
import P.Arithmetic.N.NumberFieldCoordinateReductionData
import P.Arithmetic.C.ComputableBoundsFromUniformExposure
import P.Arithmetic.A.AbcHeightStatementsAndReductions

namespace ArithmeticCore.TowerConstants2
open E HeightElimination

def amplificationFactor (a k : ℕ) : ℕ := (2 * k + 2) ^ 3 ^ (a ^ 2 + a + 8)

def amplifiedGrowth (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (F (5 * a ^ 2) (amplificationFactor a k) + 1) * amplificationFactor a k

def squareEnvelope (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (6 * a ^ 2) (1000 * k ^ 8) + 1)) ^ 2

def enlargeGrowth : ℕ → ℕ → ℕ := squareEnvelope (amplifiedGrowth InfiniteDepthScaling.ruleSystemThreshold)

def rectangleParameter (d t : ℕ) : ℕ := max ((17 + 3 * exponentR d t ^ 2) * d)
    (LocalCertificateExistence.basePowerFourBound (certificateScaleIndex
    LocalCertificateExistence.mul_integer_log_height_zero_le2 d t) + 1)

def size (d t : ℕ) : ℕ := importedBlockSize (encodedLevelBound LocalCertificateExistence.mul_integer_log_height_zero_le2
    LocalCertificateExistence.basePowerFourBound LocalCertificateExistence.auxiliaryDegreeBound d t)

def stageHeightThreshold (B : ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  auxiliaryBound4 F.auxParamThreshold d t (B (rectangleParameter d t) (size d t)) ((B (rectangleParameter d t) (size d t) + 1) * size d t)

def abcVariantConstant (d t : ℕ) : ℕ := stageHeightThreshold enlargeGrowth d t

end ArithmeticCore.TowerConstants2
