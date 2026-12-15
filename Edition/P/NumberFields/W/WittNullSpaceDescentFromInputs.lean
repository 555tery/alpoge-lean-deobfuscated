/- Reading edition
Assembles Witt null space descent from homogenization and substitution laws, coefficient
and weight laws, transfer reductions, level bounds, scaling and evaluation laws.
-/

import P.NumberFields.W.WittHomogenizationTransferStatements

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open ArithmeticCore.E.PositivelyHomogeneous (HomogenizationLaws SubstitutionLaws2 InversePowCoeffBounds WittMulSupportWeights)

theorem witt_null_space_descent_of_inputs (hH : HomogenizationLaws) (hΦ : SubstitutionLaws2) (hB : InversePowCoeffBounds) (hW : WittMulSupportWeights) (hInput36 : RelationCoefficientSubstitutionLaws) (hAux53 : HomogenizedRelationExactWeights)
    (hRT : RelationProductTransferReduction) (hInput38 : SelectedFrobeniusPowerTransfer) (hInput37 : BoundedSlotBezoutIdentity) (hN : LevelExponentAndDegreeBounds) (hC : NullSpaceTransferReduction) (hSc : ExactWeightScalingLaw)
    (hHomogEval2 : HomogenizedEvaluationAtOne) (hScaledEval3 : ScaledSubstitutionEvaluation) (hE : HomogenizationSubstitutionImplication) (hDescent9 : WittNullSpaceDescentReduction) : WittVanishingDescent :=
  hDescent9 (hC hH hΦ (hRT hH hΦ hB hW hInput36 hAux53) hInput38 hInput37 hN) (hE hH hΦ hSc hHomogEval2 hScaledEval3)

end ArithmeticCore.NumberFields.PositivelyHomogeneous
