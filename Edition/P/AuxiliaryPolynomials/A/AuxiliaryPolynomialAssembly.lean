/- Reading edition
Combines grid, weighting, support and elimination ingredients to prove existence of
auxiliary polynomials and certificates of bounded depth and degree obtained from
polynomial elimination.
-/

import P.AuxiliaryPolynomials.G.GeometricDigitSumFirstMoment
import P.AuxiliaryPolynomials.G.GeometricDigitWeightTailBound
import P.AuxiliaryPolynomials.E.ExponentialTailSummationBound
import P.AuxiliaryPolynomials.W.WeightedTupleCountingReduction
import P.AuxiliaryPolynomials.D.DyadicHarmonicParameterEstimates
import P.AuxiliaryPolynomials.W.WittMatrixActionSupportBounds
import P.AuxiliaryPolynomials.W.WittChartMonomialSupportEstimates
import P.AuxiliaryPolynomials.W.WittDigitRowsAndVanishingPolynomials
import P.AuxiliaryPolynomials.W.WittChartParameterDivisibility
import P.AuxiliaryPolynomials.W.WittTranslationAndDerivativeDivisibility
import P.AuxiliaryPolynomials.S.SectorSubstitutionsAndAuxiliaryVanishing
import P.AuxiliaryPolynomials.A.AuxiliaryPolynomialLevelReduction

namespace ArithmeticCore.AuxiliaryPolynomials

theorem auxiliary_polynomial : AuxiliaryPolynomialExistence :=
  (assemble_auxiliary_polynomial_and_certificates weightedMeanLowerBound tailEstimate tailToExcessBound
      weightedDimensionCount explicitHarmonicInequality linearChangeWeights substitutionSupport
      existsPolynomialWithSupport supportToDivisibility derivativeDivisibilityLoss supportToVanishing
      eliminationToCertificates).1

theorem certificate_family_of_elimination : PolynomialElimination.Elimination →
    CertificateFamily 4 certificateDepth certificateDegreeAtLevel :=
  (assemble_auxiliary_polynomial_and_certificates weightedMeanLowerBound tailEstimate tailToExcessBound
      weightedDimensionCount explicitHarmonicInequality linearChangeWeights substitutionSupport
      existsPolynomialWithSupport supportToDivisibility derivativeDivisibilityLoss supportToVanishing
      eliminationToCertificates).2

end ArithmeticCore.AuxiliaryPolynomials
