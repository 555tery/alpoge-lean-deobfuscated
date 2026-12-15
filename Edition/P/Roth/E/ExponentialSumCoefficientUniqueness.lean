/- Reading edition
Applies a finite vanishing criterion with length equal to the sum of polynomial degrees
plus one per term to obtain coefficient uniqueness over ℂ.
-/

import P.Roth.C.ClassificationProofPlanStatements
import P.Roth.E.ExponentialPolynomialInitialVanishing

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

theorem exp_poly_coefficients_unique : ExpPolyVanishingUnique := by
  intro s β Q hβ hBeta hQ
  exact exp_poly_initial_vanishing ℂ (∑ i, ((Q i).natDegree + 1)) s β Q hβ hBeta le_rfl
    fun k _ => hQ k

end ArithmeticCore.Roth2.Positivity2
