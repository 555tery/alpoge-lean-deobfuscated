/- Reading edition
States that four elements of a genus at most one complex function field satisfying a0⁸ +
a3⁸ = a1⁸ + a2⁸, not all proportional, fall into degenerate cases or a radical bound, and
records the reduction chain.
-/

import P.Arithmetic.D.DiagonalOcticFinitenessReductions

namespace ArithmeticCore.GaussNorm
open ArithmeticCore.PadicCubicGrowth

def LowGenusFermatClassification : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L] (a : Fin 4 →
    L), IsCurveFunctionField ℂ L → genus2 ℂ L ≤ 1 →
  a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 → (¬ ∃ (g : L) (c : Fin 4 → ℂ), ∀ i, a i = algebraMap ℂ L (c i) * g) →
  a 0 ^ 8 = a 1 ^ 8 ∨ a 0 ^ 8 = a 2 ^ 8 ∨ a 0 ^ 8 + a 3 ^ 8 = 0 ∨ OctavicParametrization (pairing_radical_bound a)

def FermatClassificationReduction : Prop := LowGenusModelExistence → TwoAdicDerivationAndComplexExistence →
    ExistsOcticWithUniqueSingularRoot.OcticMinorNonvanishingAndPlaceRegularity →
    ExistsOcticWithUniqueSingularRoot.RationalFieldDerivationExists → PairingCriterionOfMatchedBasic →
    LowGenusFermatClassification

end ArithmeticCore.GaussNorm
