/- Reading edition
Proves the one-jump bounded kernel vector statement, giving nonzero kernel vectors of
height at most G(g)·(1 + Σ heights) from the base-good height property.
-/

import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
import P.Arithmetic.H.HeightBoundsFromEffectiveGatePart2

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

theorem one_jump_bounded_kernel_holds : OneJumpBoundedKernelVector := by
  intro A hA G' hG'
  have hq : QuotientHeightBound A := (hA.2.2.1 A fun _ => le_rfl).1.2.2.1
  refine ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.rational_extension_prerequisites.kernel A G' ⟨hA.1, fun b => ?_⟩ hq
  have h := hA.1.iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG' b)

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
