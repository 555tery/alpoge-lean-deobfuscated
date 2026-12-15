/- Reading edition
Shows functions dominating jump iterates of a base-good function satisfy the full
predicate and lift ninety-nine iterates, then combines nine-jump height bounds with a
height reduction to get the ten-jump conclusion.
-/

import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
import P.Arithmetic.H.HeightBoundsFromEffectiveGatePart2
import P.Vojta.E.EulerIdentityForMissingBlocks

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 Compatibility

private theorem holds_full_of_jump_iterate {A G : ℕ → ℕ} (base : ArithmeticStartingBounds A) (k : ℕ)
    (hG : ∀ b, jump2^[k] A b ≤ G b) : WeakArithmeticEstimates G :=
  base.2.1 G fun b => by
    have h := base.1.jump_iterate_mono 0 k b
    rw [Nat.zero_add] at h
    exact h.trans (hG b)

private theorem lift_iterate_ninety_nine_of_jump {K G : ℕ → ℕ} (hK : Good K) (hG : ∀ b, jump2 K b ≤ G b) :
    Lift K^[99] G := by
  refine ⟨hK.iterate (by norm_num), fun b => ?_⟩
  have e : 99 * 99 = 99 ^ 2 := by norm_num
  rw [← Function.iterate_mul, e]
  exact (hK.iterate_le_of_le_ninety_nine (by norm_num) b).trans (hG b)

theorem ten_jump_conclusion_of_inputs : NineJumpHeightBounds → ArithmeticCore.V.Main7.ShiftedBoundsOfSystemReduction → TenJumpReductionConclusion := by
  intro all coneMetricMatrix A base G' hG'
  have hK : Good (jump2^[9] A) := base.1.jump_iterate_step_bounded 9
  have transfer_of_forall : CombinedArithmeticBounds (jump2^[9] A) := all A base _ fun _ => le_rfl
  have hJumpBase : WeakArithmeticEstimates (jump2^[9] A) := holds_full_of_jump_iterate base 9 fun _ => le_rfl
  have hJumpIter : WeakArithmeticEstimates (jump2^[9] A)^[99] :=
    holds_full_of_jump_iterate base 9 fun b => by
      have h := hK.iterate_growth_le_tower (i := 1) (j := 99) (b := b) (b' := b) (by norm_num) le_rfl
      rw [Function.iterate_one] at h
      exact h
  have hJumpQuot : RationalTangentPlaceSumBound (jump2^[9] A)^[99] :=
    HeightBoundAssembly.rational_place_prerequisites.quot _ _ ⟨hK, fun _ => le_rfl⟩ hJumpBase.height_bounds_of_growth_lift.2.2.1 transfer_of_forall.1
  have lift : Lift (jump2^[9] A)^[99] G' := lift_iterate_ninety_nine_of_jump hK fun b => by
    have h := hG' b
    rw [Function.iterate_succ_apply'] at h
    exact h
  exact coneMetricMatrix ArithmeticCore.V.CenteredGaussianCombinations.coordinate_zero_of_missing_block _ _ lift hJumpQuot hJumpIter.slot_optional_label_card_le hJumpIter.homogenizeOn

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
