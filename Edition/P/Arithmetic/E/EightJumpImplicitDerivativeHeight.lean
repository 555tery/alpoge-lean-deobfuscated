/- Reading edition
Proves the eight-jump implicit derivative height statement by lifting from seven jumps of
a growth function to a function dominating the eighth jump.
-/

module
public import P.Arithmetic.G.GrowthThresholdsForBoxAndFieldBounds
public import P.Vojta.H.HeightBoundForQuotientRepresentations
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.C.CoefficientHeightFromQuotientBounds

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta

theorem eight_jump_implicit_derivative_holds : EightJumpImplicitDerivativeHeight := by
  intro G hG _ H hH
  have hK : Good (jump2^[7] G) := hG.jump_iterate_step_bounded 7
  have hM : Lift (jump2^[7] G) (jump2^[7] G)^[99] := ⟨hK, fun _ => le_rfl⟩
  refine ArithmeticCore.V.Bounded2.ExplicitInequalities2.coeff_height_bound_of_quotient_bounds _ H ⟨hK.iterate
      (by norm_num), fun b => ?_⟩ (quot_height_bound_holds _ _ hM)
  rw [← Function.iterate_mul]
  refine (hK.iterate_le_of_le_ninety_nine (i := 2) (by norm_num) b).trans ?_
  have hAuxBound : jump2^[8] G b = jump2 (jump2^[7] G) b := by rw [Function.iterate_succ_apply']
  exact hAuxBound ▸ hH b

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
