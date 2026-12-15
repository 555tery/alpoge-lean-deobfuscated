/- Reading edition
Extracts Witt elimination and grid vanishing in every dimension from a joint theorem that
also supplies grid extension and bounded certificates.
-/

import P.Elimination.P.ProjectionPreservingIdealReduction
import P.Elimination.W.WeightedDivisionAndUniqueRemainders
import P.Elimination.N.NormalizationToLeadingCoefficientElimination
import P.Elimination.Q.QuotientBasisAndDeterminantElimination
import P.Elimination.C.CoefficientSlicesAndVariableElimination
import P.Elimination.W.WittShearsAndPositiveLevelElimination
import P.Elimination.W.WittDerivativeBoundsAndFactorExtraction
import P.Elimination.B.BaseCoordinateFrobeniusAndGridVanishing
import P.Elimination.W.WittTranslationAndGridVanishing
import P.Elimination.G.GridExtensionAndEliminationDescent

noncomputable section
namespace ArithmeticCore.PolynomialElimination

theorem grid_extension_and_elimination : GridExtension gridBound ∧ Elimination ∧ AuxiliaryToBoundedConclusion ∧
    CertificateFamily E.GrowthParameters.extendedOffset E.GrowthParameters.basePowerFourBound parameterEliminationBound ∧
    ∀ d, GridVanishing d :=
  elimination_conclusions_of_inputs
    polynomialDependence reduceSubspacePreservingImage uniqueBoxRemainder weightedRemainderBound divisorPreservesSupport
        eliminateOneVariableFromPair constructLeadingCoefficientRelation determinantIdealPowerBound reduceIdealPowers descendFromIdealPower
    derivativePreservesClosedSupport translationOnComplement powerBoundForClosedSupport idealPowerDerivativeBound productWeightExtremes extractIrreducibleFactor nonzeroLevelZeroDerivative
        removeHigherCoordinate reduceToLevelZero homogeneousLiftFromLevelZero
    oneSlotGridVanishing sliceCommutesWithTranslation oneSlotZeroCriterion extendZeroCriterionToAllDimensions gridExtensionFromZeroCriterion eliminationOverAlgebraicClosure descendEliminationToBaseField auxiliary_of_elimination
        auxiliaryToCertificateFamily_holds

theorem elim : Elimination := grid_extension_and_elimination.2.1

theorem grid_vanishing (d : ℕ) : GridVanishing d := grid_extension_and_elimination.2.2.2.2 d

end ArithmeticCore.PolynomialElimination
