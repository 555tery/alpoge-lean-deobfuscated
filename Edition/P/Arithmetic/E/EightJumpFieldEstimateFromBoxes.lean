/- Reading edition
Lifts three jumps of a growth function to any function dominating eight jumps, then
derives the eight-jump field estimate from the three-jump box estimates.
-/

module
public import P.Arithmetic.G.GrowthThresholdsForBoxAndFieldBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.E.EffectiveHomogeneousIdealRelations

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta

namespace EightJumpFieldEstimate

private theorem lift_three_jumps_of_eight {G G' : ℕ → ℕ} (hG : Good G) (hG' : ∀ b, (jump2^[8] G) b ≤ G' b) :
    Lift (jump2^[3] G) G' := by
  refine ⟨hG.jump_iterate_step_bounded 3, fun b => ?_⟩
  have h4 : jump2^[4] G = jump2 (jump2^[3] G) := Function.iterate_succ_apply' jump2 3 G
  calc (jump2^[3] G)^[99] b = (jump2^[3] G)^[99 ^ 1] b := by rw [pow_one]
    _ ≤ jump2 (jump2^[3] G) b := (hG.jump_iterate_step_bounded 3).iterate_le_of_le_ninety_nine (by   norm_num) b
    _ = jump2^[4] G b := by rw [h4]
    _ ≤ jump2^[4 + 4] G b := hG.jump_iterate_mono 4 4 b
    _ ≤ G' b := hG' b

end EightJumpFieldEstimate

theorem of_three_jump_box2 : ∀ (hAssumption : ThreeJumpBoxEstimates), EightJumpFieldEstimate := by
  intro size G hG hC G' hG'
  exact ExplicitBoundsAndTwoVarietyInputs.homogeneous_relations_of_box_bounds (jump2^[3] G) G'
      (EightJumpFieldEstimate.lift_three_jumps_of_eight hG hG')
    (size G hG hC (jump2^[3] G) fun _ => le_rfl)

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
