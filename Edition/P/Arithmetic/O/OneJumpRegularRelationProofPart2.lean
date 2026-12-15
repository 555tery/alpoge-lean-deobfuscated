/- Reading edition
Proves the one-jump regular coordinate relation from the base-good hypotheses, extracting
the needed height property at the zeroth iterate level.
-/

import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
import P.Arithmetic.H.HeightBoundsFromEffectiveGatePart2

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 SubstMap

theorem one_jump_regular_relation_holds : OneJumpRegularCoordinateRelation := by
  intro A hA
  have h₀ : Good A := hA.1
  have paired_bounds_of_height_and_growth : QuotientHeightBound A^[99 ^ 0] := (hA.2.2.1 _ fun _ => le_rfl).1.2.2.1
  have ke : HoldsAbove A^[99 ^ 1] SmallKernelVectorBound :=
    h₀.holds_above_succ_of_lift 0 fun _ h => ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.rational_extension_prerequisites.kernel _ _ h paired_bounds_of_height_and_growth
  have invLogPow : HoldsAbove A^[99 ^ 2] RegularPointHeightBound :=
    h₀.holds_above_succ_of_lift 1 fun _ h => ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.rational_extension_prerequisites.relative _ _ h (ke.at h₀ 1)
  exact invLogPow.next h₀

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
