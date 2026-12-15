/- Reading edition
Derives the one-jump auxiliary estimate by unpacking base-good hypotheses and applying the
local property of the function itself to an imported estimate.
-/

import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
import P.Arithmetic.H.HeightBoundsFromEffectiveGatePart2

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

theorem one_jump_auxiliary_estimate_holds : OneJumpAuxiliaryEstimate := by
  intro A hA G hG
  obtain ⟨hA₀, -, hloc, -⟩ := hA
  have hI := (hloc A fun _ => le_rfl).1
  refine ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.rational_extension_prerequisites.transfer A G ⟨hA₀, fun b => ?_⟩ hI.1 hI.2.2.2.2.2.2.1
  have h := hA₀.iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG b)

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
