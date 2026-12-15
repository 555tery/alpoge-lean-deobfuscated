/- Reading edition
Derives the spanning principle for the concrete size instance from a polynomial
elimination grid bound, and deduces uniform coordinate approximation from the large-point
scale bound reduction.
-/

import P.Arithmetic.L.LargePointBoundFromRuleSystems
import P.Arithmetic.C.ConcreteAmplifiedSizeInstance
import P.Arithmetic.V.VanishingPolynomialFinitenessArgument

namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing

theorem spanning_of_gridBound (a : ℕ) (h : PolynomialElimination.GridExtension PolynomialElimination.gridBound) :
    @hTwoLeC (amplifiedSize3 a) := by
  intro d n M
  show ∀ (p : ℕ) [Fact p.Prime], min _ _ < p → _
  rcases le_total (PolynomialElimination.gridBound d n M) (dimensionDepthBound d n M) with hle | hle
  · simpa only [Size2.exists_bounded_coeffs_det_ne_zero, min_eq_left hle] using h d n M
  · simpa only [Size2.exists_bounded_coeffs_det_ne_zero, min_eq_right hle] using finiteness_statement_holds d n M

theorem uniformApprox_of_scaleReduction (h : AmplifiedScaleBounds) : HasUniformCoordinateApproximation.lengthToSelectionReduction := by
  intro hS F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  letI := amplifiedSize3 a
  have a1 : 1 ≤ a := hn.trans_le hna
  refine pointBound_of_ruleSystem_bounds (spanning_of_gridBound a hS) (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn (hna.trans hak)
    (h ι κ φ n s a k hι hκ hφ hn hna hs hak) fun x wf hτ => hF _ (5 * a ^ 2) wf hτ ?_ ?_
  · show Fintype.card (AuxiliaryBounds ι κ φ s) ≤ 5 * a ^ 2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  · show n ≤ 5 * a ^ 2
    nlinarith

end ArithmeticCore.ConstantTuple2.CoordinateVanishing
