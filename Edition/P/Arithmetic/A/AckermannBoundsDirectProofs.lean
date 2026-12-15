/- Reading edition
Gives direct proofs that the explicit Ackermann bound functions are computable and
dominate the lifted Vojta bound, comparing jump iterates with iterates of ack 13 to derive
the integral point and Thue bounds.
-/

import P.Arithmetic.C.CombinedBoundsAtHeightThreshold
import P.Consequences.C.ComputableLiftedVojtaBound
import P.Consequences.C.ComputableIntegralAndThueBounds
import P.Consequences.I.IntegralPointsOnMordellCurves
import P.Consequences.D.DiscriminantAndNorthcottBounds
import P.Consequences.T.TwoChartIntegralBasisConstruction
import P.Consequences.T.TraceDualityByClearingDenominators
import P.Consequences.T.TwoChartRegularTraceDualBasis
import P.Consequences.R.RegularDifferentialsFromTraceDuality
import P.Consequences.I.IntegralBasisGenusAndChartCorollaries

namespace ArithmeticCore.ExplicitAckermannBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticResults ArithmeticResults.Curves2 ArithmeticResults.RelativeHeightBounds

def ackFourteenBound (g : ℕ) : ℕ := ack 14 (g + 5)

def elevenJumpBound : ℕ → ℕ := jump2^[11] fun b => ack (4 * b + 21) (b + 5)

theorem computable_ack_fourteen_bound : Computable ackFourteenBound :=
  computable₂_ack.comp (Computable.const 14) (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

theorem eleven_jump_eq_jump_jump_base : elevenJumpBound = jump2 (jump2 heightThreshold5) := by
  have h : ∀ {α : Type} (f : α → α) x, f^[11] x = f (f (f^[9] x)) := fun _ _ => rfl
  rw [elevenJumpBound, heightThreshold5, h]

theorem computable_eleven_jump_bound : Computable elevenJumpBound := by
  rw [eleven_jump_eq_jump_jump_base]
  exact computable_amplify_growth _ (computable_amplify_growth _ (height_bound_function_computable computable_amplify_growth))

private theorem iterate_one_jump_seven_eq_nine {α : Type} (f : α → α) (x : α) : f^[1] (f (f^[7] x)) = f^[9] x := by
  rw [Function.iterate_one, ← Function.iterate_succ_apply' f 7 x, ← Function.iterate_succ_apply' f 8 x]

private theorem jump_seven_le_ack_thirteen (G : ℕ → ℕ) (hG : ∀ b, G b ≤ (ack 4)^[5] b) (b : ℕ) :
    jump2^[1] (jump2 (jump2^[7] G)) b ≤ (ack 13)^[5] b := by
  have hGrowth := iterate_amplify_le_ack_iterate hG 9 b
  rw [show (4 + 9 : ℕ) = 13 from rfl] at hGrowth
  rw [iterate_one_jump_seven_eq_nine]
  exact hGrowth

private theorem lifted_vojta_bound_unfold : liftedVojtaBound = jump2 (jump2^[7] (importedBaseBound E.importedConstantZero importedBlockSize)) := rfl

private theorem lifted_vojta_jump_le_ack_thirteen (b : ℕ) : jump2^[1] liftedVojtaBound b ≤ (ack 13)^[5] b :=
  (Eq.le (congrArg (fun F : ℕ → ℕ => jump2^[1] F b) lifted_vojta_bound_unfold)).trans
    (jump_seven_le_ack_thirteen (importedBaseBound E.importedConstantZero importedBlockSize) imported_base_le_ack_four_iterate b)

theorem lifted_vojta_lift_ack_fourteen : IteratedLift 1 liftedVojtaBound ackFourteenBound := by
  have hG : Good liftedVojtaBound := by
    rw [liftedVojtaBound]
    exact imported_vojta_const_is_growth.jump2
  refine ⟨hG, fun b => ?_⟩
  have hA := iterate_ack_le_ack_succ 13 5 b
  rw [show (13 + 1 : ℕ) = 14 from rfl, Nat.add_comm 5 b] at hA
  rw [ackFourteenBound]
  exact (lifted_vojta_jump_le_ack_thirteen b).trans hA

theorem base_bound_is_growth : Good heightThreshold5 := by
  have h : Good fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((imported_vojta_const_is_growth.2 b).trans (imported_vojta_le_ack_twelve b)).trans (ack_le_ack (by omega) le_rfl)⟩
  rw [heightThreshold5]
  exact h.jump_iterate_step_bounded 9

theorem iterated_lift_one_jump {G : ℕ → ℕ} (h : Good G) : IteratedLift 1 G (jump2 G) := ⟨h, fun _ => le_rfl⟩

theorem frame_bound_jump_base : BoundedDegreeDenseHeightBound (jump2 heightThreshold5) :=
  (height_bound_implications_of_lift (iterated_lift_one_jump base_bound_is_growth)).2 HeightBounds12.combined_bounds_at_height_threshold.1

theorem quantitative_bounds_of_pipeline : Integral.QuantitativeIntegralAndThueBounds :=
  Integral.quantitative_integral_thue_bounds discriminant_and_northcott_bounds (integral_basis_to_regular_dual_basis exists_two_chart_integral_basis trace_dual_denominator_bounds) (differential_basis_of_trace_duality trace_dual_denominator_bounds)
    trace_dual_denominator_bounds

theorem rational_integral_point_bound_ack : Integral.rationalIntegralPointBoundWith (ackFourteenBound 0) := ((quantitative_bounds_of_pipeline _ _ lifted_vojta_lift_ack_fourteen).1 lifted_vojta_height_bound).1

theorem uniform_integral_point_bound_ack : UniformPowerValues.IntegralPointBound2 (ackFourteenBound 0) :=
  UniformPowerValues.integral_point_bound_of_integral rational_integral_point_bound_ack

theorem scaling_height_bound_ack : Integral.scalingHeightBoundWith ackFourteenBound :=
  ((quantitative_bounds_of_pipeline _ _ lifted_vojta_lift_ack_fourteen).1 lifted_vojta_height_bound).2.1

theorem thue_int_family_ack_fourteen : Integral.UniformPrimitiveThueSolutionBound ackFourteenBound := ((quantitative_bounds_of_pipeline _ _ lifted_vojta_lift_ack_fourteen).1 lifted_vojta_height_bound).2.2

theorem discr_point_count_ack : Integral.discrBoundedIntegralPointCount ackFourteenBound :=
  Integral.discr_point_bound_of_iterate_le discriminant_and_northcott_bounds _ _ lifted_vojta_lift_ack_fourteen.1
    (fun b => (lifted_vojta_lift_ack_fourteen.1.iterate_le_of_le_ninety_nine (by norm_num) b).trans
      (by have h := lifted_vojta_lift_ack_fourteen.2 b; rwa [Function.iterate_one] at h)) lifted_vojta_height_bound

theorem integral_point_bound_eleven_jump : Integral.integralPointBoundWith elevenJumpBound := by
  rw [eleven_jump_eq_jump_jump_base]
  exact (quantitative_bounds_of_pipeline _ _ (iterated_lift_one_jump base_bound_is_growth.jump2)).2.1 frame_bound_jump_base

theorem integral_basis_corollaries : HyperellipticGenusFormula ∧ PoleSpaceDimensionFormula :=
  integral_basis_corollaries_reduction exists_two_chart_integral_basis trace_dual_denominator_bounds (differential_basis_of_trace_duality trace_dual_denominator_bounds)

end ArithmeticCore.ExplicitAckermannBounds
