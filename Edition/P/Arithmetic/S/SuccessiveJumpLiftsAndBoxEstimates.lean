/- Reading edition
Constructs lifts between successive jumps of a growth function and combines box estimates
with a seven-jump hypothesis to obtain an eight-jump bound.
-/

module
public import P.Arithmetic.G.GrowthThresholdsForBoxAndFieldBounds
public import P.Vojta.F.FrameBoundsFromSpecialisedRelations
public import P.Vojta.S.SpecializationOfBoundedQuotients
public import P.Vojta.H.HeightBoundForQuotientRepresentations

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta

namespace EightJumpBoxConsequence

theorem lift_to_next_jump {G : ℕ → ℕ} (hG : Good G) (i : ℕ) : Lift (jump2^[i] G) (jump2^[i + 1] G) := by
  refine ⟨hG.jump_iterate_step_bounded i, fun b => ?_⟩
  have h : (jump2^[i] G)^[99] b ≤ jump2 (jump2^[i] G) b := by
    simpa using (hG.jump_iterate_step_bounded i).iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b
  rw [Function.iterate_succ_apply' jump2 i G]
  exact h

theorem lift_iterate_of_jump_iterate_le {G G' : ℕ → ℕ} (hG : Good G) (i : ℕ) (h : ∀ b, jump2^[i + 1] G b ≤ G' b) :
    Lift (jump2^[i] G) G' :=
  ⟨hG.jump_iterate_step_bounded i, fun b => ((lift_to_next_jump hG i).2 b).trans (h b)⟩

end EightJumpBoxConsequence

open EightJumpBoxConsequence in
theorem eight_jump_bound_of_box_estimates (size : ThreeJumpBoxEstimates) (all : SevenJumpCombinedHypothesis) :
    EightJumpBoxConsequence := by
  intro G hG hC G' hG'
  have hS : ∀ i, Size2.BoxEstimates (jump2^[i + 3] G) := fun i =>
    size G hG hC _ fun b => by simpa [Nat.add_comm] using hG.jump_iterate_mono 3 i b
  have hQ : QuotientHeightBound (jump2^[6] G) := quot_height_bound_holds _ _ (lift_to_next_jump hG 5)
  have hR : Field.finiteSetHeightStatement (jump2^[7] G) :=
    Field.independence_of_quotient_bounds _ _ (lift_to_next_jump hG 6) (hS 3) hQ
  exact ExplicitBoundsAndTwoVarietyInputs.specialised_frame_bound_of_estimates _ _
      (lift_iterate_of_jump_iterate_le hG 7 hG') (hS 4) hR (all G hG hC _ fun _ => le_rfl).1

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
