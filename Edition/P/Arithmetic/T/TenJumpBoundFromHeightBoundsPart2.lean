/- Reading edition
Combines local estimates at the ninth jump with the nine-jump height bounds to derive a
bound above the tenth jump.
-/

module
public import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
public import P.Vojta.A.AdmissiblePairPlaceSumFromTangentsPart2

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

namespace TenJumpHeightConsequence

theorem lift_iterate_jump_of_succ_le {G G' : ℕ → ℕ} (hG : Good G) (i : ℕ) (h : ∀ b, jump2^[i + 1] G b ≤ G' b) :
    Lift (jump2^[i] G) G' := by
  refine ⟨hG.jump_iterate_step_bounded i, fun b => ?_⟩
  have hl : (jump2^[i] G)^[99] b ≤ jump2 (jump2^[i] G) b := by
    simpa using (hG.jump_iterate_step_bounded i).iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b
  rw [← Function.iterate_succ_apply' jump2 i G] at hl
  exact hl.trans (h b)

end TenJumpHeightConsequence

open TenJumpHeightConsequence in
theorem ten_jump_bound_of_height_bounds (all : NineJumpHeightBounds) : TenJumpHeightConsequence := by
  intro A hA G' hG'
  have hLoc : Local2 (jump2^[9] A) := hA.2.2.1 _ fun b => by simpa using hA.1.jump_iterate_mono 0 9 b
  exact Compatibility.pair_place_sum_of_tangent_sum _ _ (lift_iterate_jump_of_succ_le hA.1 9 hG') hLoc.1.1 hLoc.1.2.2.2.2.2.2.2.2.1
    (all A hA _ fun _ => le_rfl).1

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
