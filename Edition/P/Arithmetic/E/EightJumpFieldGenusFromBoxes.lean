/- Reading edition
Bounds ninety-nine iterates of the three-jump function by the eight-jump function, then
derives the eight-jump field genus bound from the three-jump box estimates.
-/

module
public import P.Arithmetic.G.GrowthThresholdsForBoxAndFieldBounds
public import P.Vojta.A.AssembledLogJacobianBounds
public import P.Vojta.R.RegularSystemsFromSumProductData
public import P.Vojta.G.GenericRegularPointViaAdjugate
public import P.Vojta.R.RegularityViaAugmentedJacobian

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta

namespace EightJumpFieldGenusBound

private theorem three_jump_iterate_le_eight_jump {G : ℕ → ℕ} (hG : Good G) (b : ℕ) :
    (jump2^[3] G)^[99] b ≤ jump2^[8] G b := by
  have h := (hG.jump_iterate_step_bounded 3).iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' jump2 3 G] at h
  exact h.trans (hG.jump_iterate_mono 4 4 b)

end EightJumpFieldGenusBound

theorem of_three_jump_box (size : ThreeJumpBoxEstimates) : EightJumpFieldGenusBound := by
  intro G hG hRelation G' hG'
  exact Field.sum_product_lift_of_regular_system ArithmeticCore.V.LogJacobianBounds.finite_dual_derivations_exist
      Field.regular_system_generic_lift Field.regularity_of_specialisation (jump2^[3] G) G'
    ⟨hG.jump_iterate_step_bounded 3, fun b => (EightJumpFieldGenusBound.three_jump_iterate_le_eight_jump hG b).trans (hG' b)⟩
    (size G hG hRelation _ fun _ => le_rfl)

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
