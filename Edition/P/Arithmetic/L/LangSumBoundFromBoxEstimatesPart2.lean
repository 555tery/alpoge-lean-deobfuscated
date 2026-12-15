/- Reading edition
Uses box estimates at the fifth jump and a seven-jump hypothesis to derive the eight-jump
Lang statement involving the sum function.
-/

module
public import P.Arithmetic.G.GrowthThresholdsForBoxAndFieldBounds
public import P.Vojta.G.GrowthBoundsAndHeightAbsorption
public import P.Vojta.C.CoordinateBoundsFromPolynomialRelationsPart2
public import P.Vojta.C.CoefficientHeightFromQuotientBounds
public import P.Vojta.S.SpecialisationByCommonDenominator
public import P.Vojta.H.HeightBoundForQuotientRepresentations
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Bounded2.ExplicitInequalities2

namespace EightJumpLangSumBound

theorem lift_iterate_jump_of_succ_le2 {G H : ℕ → ℕ} (hG : Good G) (j : ℕ) (hH : ∀ b, jump2^[j + 1] G b ≤ H b) :
    Lift (jump2^[j] G) H := by
  refine ⟨hG.jump_iterate_step_bounded j, fun b => ?_⟩
  have h := (hG.jump_iterate_step_bounded j).iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b
  rw [pow_one] at h
  rw [Function.iterate_succ_apply'] at hH
  exact h.trans (hH b)

end EightJumpLangSumBound

open EightJumpLangSumBound in
theorem lang_sum_bound_of_box_estimates (size : ThreeJumpBoxEstimates) (all : SevenJumpCombinedHypothesis) : EightJumpLangSumBound := by
  intro G hG hC G' hG'
  have hBoxFive : Size2.BoxEstimates (jump2^[5] G) := size G hG hC _ fun b => hG.jump_iterate_mono 3 2 b
  have hBoxSix : Size2.BoxEstimates (jump2^[6] G) := size G hG hC _ fun b => hG.jump_iterate_mono 3 3 b
  have point : Field.finiteFamilyBounds (jump2^[6] G) := Field.specialization_of_bounded_quotients _ _
      (lift_iterate_jump_of_succ_le2 hG 5 fun _ => le_rfl) hBoxFive
  have quot : QuotientHeightBound (jump2^[5] G) := quot_height_bound_holds _ _ (lift_iterate_jump_of_succ_le2 hG 4 fun _ => le_rfl)
  have root : Lang2.ImplicitDerivativeHeightBound (jump2^[6] G) := coeff_height_bound_of_quotient_bounds _ _
      (lift_iterate_jump_of_succ_le2 hG 5 fun _ => le_rfl) quot
  have sections : Lang2.PolynomialSectionHeightBound (jump2^[7] G) :=
    coordinate_bound_of_relation_polys _ _ (lift_iterate_jump_of_succ_le2 hG 6 fun _ => le_rfl) hBoxSix point root
  have periodBounds_simplify : PeriodHeightTruncatedCountBound (jump2^[7] G) (growthValue (jump2^[7] G)) :=
      (all G hG hC _ fun _ => le_rfl).2.2.2.2.2
  exact explicit_bound_of_coupled_estimates _ _ (lift_iterate_jump_of_succ_le2 hG 7 hG') sections periodBounds_simplify

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
