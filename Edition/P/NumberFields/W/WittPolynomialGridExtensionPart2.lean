/- Reading edition
Combines substitution properties with small-point vanishing criteria to establish
polynomial evaluation bounds using the dimension-depth threshold or its minimum with the
grid threshold.
-/

import P.Elimination.W.WittGridEliminationAndCertificates
import P.NumberFields.W.WittSubstitutionEvaluationIdentityPart2
import P.NumberFields.W.WittSubstitutionDegreeControlPart2
import P.NumberFields.W.WittSubstitutionTranslatedWeightPart2
import P.NumberFields.G.GridExtensionFromSmallPointVanishingPart2

namespace ArithmeticCore.NumberFields.PrimeSelectionBound

theorem polynomial_evaluation : FiltrationTransfer := grid_interpolation_of_zero_test GridInterpolation.eval_compose_compatible_holds GridInterpolation.compose_weight_bound_holds GridInterpolation.compose_vanishing_transfer_holds
  fun d n M p _ hp => ConstantTuple2.eq_zero_of_vanishing_on_small_points d n M p hp _

open AuxiliaryTheory.CoordinateModels.WittPolynomials in
theorem grid_interpolation_min_bound : GridInterpolationBound fun d n M => min (PolynomialElimination.gridBound d n M) (ConstantTuple2.dimensionDepthBound d n M) := by
  refine grid_interpolation_of_zero_test GridInterpolation.eval_compose_compatible_holds GridInterpolation.compose_weight_bound_holds GridInterpolation.compose_vanishing_transfer_holds fun d n M p _ => ?_
  rcases le_total (PolynomialElimination.gridBound d n M) (ConstantTuple2.dimensionDepthBound d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => PolynomialElimination.grid_vanishing d n M p hp _ θ Q hθ
      (mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => ConstantTuple2.eq_zero_of_vanishing_on_small_points d n M p hp _

end ArithmeticCore.NumberFields.PrimeSelectionBound
