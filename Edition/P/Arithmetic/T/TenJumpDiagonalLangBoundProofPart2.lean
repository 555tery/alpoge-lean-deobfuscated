/- Reading edition
Combines the nine-jump height bounds with the Lang height reduction to prove the ten-jump
diagonal Lang bound, using monotonicity of jump iterates.
-/

module
public import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
public import P.Arithmetic.L.LangSumBoundFromBoxEstimatesPart2

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Bounded2.ExplicitInequalities2 EightJumpLangSumBound

theorem ten_jump_diagonal_lang_of_nine_jump (all : NineJumpHeightBounds) (lang : LangHeightBoundReduction) : TenJumpDiagonalLangBound := by
  intro A hA G' hG'
  have weak : WeakArithmeticEstimates (jump2^[8] A) := hA.2.1 _ fun b => by simpa using hA.1.jump_iterate_mono 0 8 b
  have sections : Lang2.PolynomialSectionHeightBound (jump2^[9] A) :=
    coordinate_bound_of_relation_polys _ _ (lift_iterate_jump_of_succ_le2 hA.1 8 fun _ => le_rfl) weak.height_bounds_of_growth_lift.1 weak.height_bounds_of_growth_lift.2.2.2.2.2.2.2.1
      weak.hSections5
  have periodBounds_simplify : chartBoundsStatement (jump2^[9] A) (jump2^[9] A) := (all A hA _ fun _ => le_rfl).2.2
  exact lang _ _ (lift_iterate_jump_of_succ_le2 hA.1 9 hG') sections periodBounds_simplify

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
