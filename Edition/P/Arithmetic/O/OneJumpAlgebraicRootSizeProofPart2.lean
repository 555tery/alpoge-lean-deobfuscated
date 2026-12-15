/- Reading edition
Establishes the one-jump algebraic root size bound by building a lift from a base-good
function to any function dominating its jump.
-/

module
public import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
import P.Vojta.A.AlgebraicRootSizeViaRegularSystemsPart2
import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

theorem one_jump_root_size_holds : OneJumpAlgebraicRootSize := by
  intro A hA G' hG'
  have hGood : Good A := hA.1
  have hlift : Lift A G' := ⟨hGood, fun b => by
    have h := hGood.iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b
    rw [pow_one] at h
    exact h.trans (hG' b)⟩
  exact HeightTransfer2.heightTransfer_holds A G' hlift (hA.2.2.1 A fun _ => le_rfl).1.1

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
