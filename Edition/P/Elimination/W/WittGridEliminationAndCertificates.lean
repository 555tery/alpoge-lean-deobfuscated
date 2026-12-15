/- Reading edition
Establishes a joint result and extracts grid extension, Witt elimination, the auxiliary
polynomial implication, a parameterized certificate family and grid vanishing in every
dimension.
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
import P.Elimination.W.WittDerivativesPreserveSupportPart2
import P.Elimination.W.WittAdditionComplementShearPart2
import P.Elimination.W.WittMonomialWeightConversion
import P.Elimination.W.WittDerivativeBoundsForIdealPowersPart2
import P.Elimination.E.ExtremalWeightsOfPolynomialProductsPart2
import P.Elimination.W.WittDerivativeWeightsModuloIdealsPart2
import P.Elimination.N.NonzeroLowestWittDerivativePart2
import P.Elimination.S.SingleHigherWittCoordinateEliminationPart2
import P.Elimination.I.IteratedHigherWittCoordinateEliminationPart2
import P.Elimination.L.LowestWittLayerFrobeniusExtractionPart2
import P.Elimination.L.LowestWittCoordinateGridVanishingPart2
import P.Elimination.S.SingleSlotWittCoefficientExtractionPart2
import P.Elimination.O.OneDimensionalWittGridVanishingPart2
import P.Elimination.G.GridVanishingFromSingleSlotPart2
import P.Elimination.P.PolynomialGridExtensionFromVanishingPart2
import P.Elimination.A.AlgebraicallyClosedWittEliminationPart2
import P.Elimination.W.WittEliminationScalarDescentPart2
import P.Elimination.E.EliminationToAuxiliaryEstimate
import P.Elimination.E.EliminationCertificateReduction

noncomputable section
namespace ArithmeticCore.PolynomialElimination

theorem grid_extension_and_elimination : GridExtension gridBound ∧ Elimination ∧ AuxiliaryToBoundedConclusion ∧
    CertificateFamily E.LocalCertificateExistence.mul_integer_log_height_zero_le2
    E.LocalCertificateExistence.basePowerFourBound certificateSizeBound ∧
    ∀ d, GridVanishing d :=
  elimination_conclusions_of_inputs
    polynomialDependence reduceSubspacePreservingImage uniqueBoxRemainder weightedRemainderBound divisorPreservesSupport
        eliminateOneVariableFromPair constructLeadingCoefficientRelation determinantIdealPowerBound reduceIdealPowers
        descendFromIdealPower
    derivativePreservesClosedSupport translationOnComplement powerBoundForClosedSupport idealPowerDerivativeBound
        productWeightExtremes extractIrreducibleFactor nonzeroLevelZeroDerivative removeHigherCoordinate
        reduceToLevelZero homogeneousLiftFromLevelZero
    oneSlotGridVanishing sliceCommutesWithTranslation oneSlotZeroCriterion extendZeroCriterionToAllDimensions
        gridExtensionFromZeroCriterion eliminationOverAlgebraicClosure descendEliminationToBaseField
        auxiliary_of_elimination auxiliaryToCertificateFamily_holds

theorem extend_from_bounded_grid : GridExtension gridBound := grid_extension_and_elimination.1

theorem elim : Elimination := grid_extension_and_elimination.2.1

theorem auxiliaryToBoundedConclusion_holds : AuxiliaryToBoundedConclusion := grid_extension_and_elimination.2.2.1

theorem parameter_elimination_certificates : CertificateFamily E.LocalCertificateExistence.mul_integer_log_height_zero_le2
    E.LocalCertificateExistence.basePowerFourBound certificateSizeBound := grid_extension_and_elimination.2.2.2.1

theorem grid_vanishing (d : ℕ) : GridVanishing d := grid_extension_and_elimination.2.2.2.2 d

end ArithmeticCore.PolynomialElimination
