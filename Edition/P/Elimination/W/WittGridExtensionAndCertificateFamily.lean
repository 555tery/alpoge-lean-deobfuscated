/- Reading edition
Combines grid extension and Witt elimination with the auxiliary polynomial implication and
extracts a certificate family for the specified growth parameters.
-/

import P.Elimination.P.PolynomialTowerTranscendenceBound
import P.Elimination.P.ProjectionPreservingNormalization
import P.Elimination.W.WeightedPurePowerDivisionBasis
import P.Elimination.W.WeightPreservingPolynomialRemainders
import P.Elimination.N.NormalizationYieldsLeadingEliminant
import P.Elimination.Q.QuotientMonomialBasisAndDeterminantBounds
import P.Elimination.I.IdealPowerReductionByNormalization
import P.Elimination.F.FrobeniusSlicesAndIdealPowerBounds
import P.Elimination.D.DivisorsPreserveVariableSupport
import P.Elimination.E.EliminateOneVariableFromTwoPolynomials
import P.Elimination.W.WittDerivativesPreserveSupportPart3
import P.Elimination.W.WittAdditionComplementShearPart3
import P.Elimination.W.WittMonomialWeightConversionPart2
import P.Elimination.W.WittDerivativeBoundsForIdealPowersPart3
import P.Elimination.E.ExtremalWeightsOfPolynomialProductsPart3
import P.Elimination.W.WittDerivativeWeightsModuloIdealsPart3
import P.Elimination.N.NonzeroLowestWittDerivativePart3
import P.Elimination.S.SingleHigherWittCoordinateEliminationPart3
import P.Elimination.I.IteratedHigherWittCoordinateEliminationPart3
import P.Elimination.L.LowestWittLayerFrobeniusExtractionPart3
import P.Elimination.L.LowestWittCoordinateGridVanishingPart3
import P.Elimination.S.SingleSlotWittCoefficientExtractionPart3
import P.Elimination.O.OneDimensionalWittGridVanishingPart3
import P.Elimination.G.GridVanishingFromSingleSlotPart3
import P.Elimination.P.PolynomialGridExtensionFromVanishingPart3
import P.Elimination.A.AlgebraicallyClosedWittEliminationPart3
import P.Elimination.W.WittEliminationScalarDescentPart3
import P.Elimination.E.EliminationToAuxiliaryEstimatePart2
import P.Elimination.E.EliminationCertificateReductionPart2

noncomputable section
namespace ArithmeticCore.PolynomialElimination

theorem elimination_main_results : GridExtension gridBound ∧ Elimination ∧ AuxiliaryToBoundedConclusion ∧
    CertificateFamily E.LocalCertificateExistence.mul_integer_log_height_zero_le2
    E.LocalCertificateExistence.basePowerFourBound certificateSizeBound :=
  elimination_conclusions_of_inputs2
    polynomialDependence reduceSubspacePreservingImage uniqueBoxRemainder weightedRemainderBound divisorPreservesSupport
        eliminateOneVariableFromPair constructLeadingCoefficientRelation determinantIdealPowerBound reduceIdealPowers
        descendFromIdealPower
    derivativePreservesClosedSupport translationOnComplement powerBoundForClosedSupport idealPowerDerivativeBound
        productWeightExtremes extractIrreducibleFactor nonzeroLevelZeroDerivative removeHigherCoordinate
        reduceToLevelZero homogeneousLiftFromLevelZero
    oneSlotGridVanishing sliceCommutesWithTranslation oneSlotZeroCriterion extendZeroCriterionToAllDimensions
        gridExtensionFromZeroCriterion eliminationOverAlgebraicClosure descendEliminationToBaseField
        auxiliary_of_elimination auxiliaryToCertificateFamily_holds

theorem extend_from_bounded_grid : GridExtension gridBound := elimination_main_results.1

theorem elim : Elimination := elimination_main_results.2.1

theorem auxiliaryToBoundedConclusion_holds2 : AuxiliaryToBoundedConclusion := elimination_main_results.2.2.1

theorem parameter_elimination_certificates : CertificateFamily E.LocalCertificateExistence.mul_integer_log_height_zero_le2
    E.LocalCertificateExistence.basePowerFourBound certificateSizeBound := elimination_main_results.2.2.2

end ArithmeticCore.PolynomialElimination
