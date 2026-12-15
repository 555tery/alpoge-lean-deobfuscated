/- Reading edition
Proves the one-jump algebraic estimate from the box-size property supplied by the
base-good hypotheses at the function itself.
-/

import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
import P.Arithmetic.H.HeightBoundsFromEffectiveGatePart2

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

theorem one_jump_algebraic_estimate_holds : OneJumpAlgebraicEstimate := by
  intro A hA G' hG'
  have additionLawsExistIff : Size2.BoxEstimates A := (hA.2.2.1 A fun _ => le_rfl).1.1
  refine ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.rational_extension_prerequisites.minpoly A G' ⟨hA.1, fun b => ?_⟩ additionLawsExistIff
  have h := hA.1.iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG' b)

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
