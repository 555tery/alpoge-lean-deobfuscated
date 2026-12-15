/- Reading edition
Bounds ninety-nine iterates of the nine-jump function by the ten-jump function and derives
the ten-jump reduction input from the nine-jump height bounds.
-/

import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
import P.Arithmetic.H.HeightBoundsFromEffectiveGatePart2

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

namespace TenJumpReductionInput

theorem nine_jump_iterate_le_ten_jump {A : ℕ → ℕ} (hA : Good A) (b : ℕ) :
    (jump2^[9] A)^[99] b ≤ jump2^[10] A b := by
  have h := (hA.jump_iterate_step_bounded 9).iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b
  rw [pow_one] at h
  rwa [Function.iterate_succ_apply' jump2 9 A]

end TenJumpReductionInput

open TenJumpReductionInput in
theorem of_nine_jump_height (all : NineJumpHeightBounds) : TenJumpReductionInput := by
  intro A hA G' hG'
  have hK : ∀ b, A b ≤ jump2^[9] A b := fun b => by
    simpa using hA.1.jump_iterate_mono 0 9 b
  exact ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.rational_place_prerequisites.quot (jump2^[9] A) G'
    ⟨hA.1.jump_iterate_step_bounded 9, fun b => (nine_jump_iterate_le_ten_jump hA.1 b).trans (hG' b)⟩
    (hA.2.1 _ hK).height_bounds_of_growth_lift.2.2.1 (all A hA _ fun _ => le_rfl).1

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
