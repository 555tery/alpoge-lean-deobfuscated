/- Reading edition
Combines polynomial elimination and Witt coordinate estimates to establish the explicit
grid extension bound and homogeneous Frobenius elimination theorem.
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
import P.Elimination.W.WittDerivativesPreserveSupport
import P.Elimination.W.WittAdditionComplementShear
import P.Elimination.W.WeightedEliminationForWittShears
import P.Elimination.W.WittDerivativeBoundsForIdealPowers
import P.Elimination.E.ExtremalWeightsOfPolynomialProducts
import P.Elimination.W.WittDerivativeWeightsModuloIdeals
import P.Elimination.N.NonzeroLowestWittDerivative
import P.Elimination.S.SingleHigherWittCoordinateElimination
import P.Elimination.I.IteratedHigherWittCoordinateElimination
import P.Elimination.L.LowestWittLayerFrobeniusExtraction
import P.Elimination.L.LowestWittCoordinateGridVanishing
import P.Elimination.S.SingleSlotWittCoefficientExtraction
import P.Elimination.O.OneDimensionalWittGridVanishing
import P.Elimination.G.GridVanishingFromSingleSlot
import P.Elimination.P.PolynomialGridExtensionFromVanishing
import P.Elimination.A.AlgebraicallyClosedWittElimination
import P.Elimination.W.WittEliminationScalarDescent

noncomputable section
namespace ArithmeticCore.PolynomialElimination

theorem grid_extension_and_elimination : GridExtension gridBound ∧ Elimination :=
  elimination_of_auxiliary_bounds
    polynomialDependence reduceSubspacePreservingImage uniqueBoxRemainder weightedRemainderBound divisorPreservesSupport
        eliminateOneVariableFromPair constructLeadingCoefficientRelation determinantIdealPowerBound reduceIdealPowers
        descendFromIdealPower
    derivativePreservesClosedSupport translationOnComplement powerBoundForClosedSupport idealPowerDerivativeBound
        productWeightExtremes extractIrreducibleFactor nonzeroLevelZeroDerivative removeHigherCoordinate
        reduceToLevelZero homogeneousLiftFromLevelZero
    oneSlotGridVanishing sliceCommutesWithTranslation oneSlotZeroCriterion extendZeroCriterionToAllDimensions
        gridExtensionFromZeroCriterion eliminationOverAlgebraicClosure descendEliminationToBaseField

theorem extend_from_bounded_grid : GridExtension gridBound := grid_extension_and_elimination.1

theorem elim : Elimination := grid_extension_and_elimination.2

end ArithmeticCore.PolynomialElimination
