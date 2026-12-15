/- Reading edition
Defines explicit Ackermann-type bound functions, proves they are computable and growth
functions, and combines lifted Vojta bounds with the integral pipeline to give explicit
elliptic, Thue and discriminant point-count bounds.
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

theorem computable_ack_shift {B : ℕ → ℕ} {m : ℕ} (hB : B = fun g => ack m (g + 5)) : Computable B := by
  subst hB
  exact computable₂_ack.comp (Computable.const m) (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

theorem iterate_eleven_eq_apply_twice_nine {α : Type} (f : α → α) {x y z : α} (hz : z = f^[11] x) (hy : y = f^[9] x) : z = f (f y) := by
  subst hz hy
  rfl

theorem computable_jump_jump {G B : ℕ → ℕ} (hB : B = jump2 (jump2 G)) (h : Computable G) : Computable B := by
  subst hB
  exact computable_amplify_growth _ (computable_amplify_growth _ h)

theorem iterated_lift_ack_of_small_base {G V V' F B : ℕ → ℕ} {k m : ℕ} (small : ∀ b, G b ≤ (ack 4)^[5] b) (hF : F = jump2 V) (hV : V = V')
    (hV' : V' = jump2^[7] G) (good : Good V) (hB : B = fun g => ack m (g + 5)) (hm : m = 4 + (k + 8) + 1) :
    IteratedLift k F B := by
  subst hF hV hV' hm hB
  refine ⟨good.jump2, fun b => ?_⟩
  rw [← Function.iterate_succ_apply' jump2 7, ← Function.iterate_add_apply]
  exact ((iterate_amplify_le_ack_iterate small (k + 8) b).trans (iterate_ack_le_ack_succ _ 5 b)).trans_eq (congrArg (ack _) (Nat.add_comm 5 b))

theorem lifted_vojta_bound_eq : liftedVojtaBound = jump2 EffectiveDiophantineBounds2.importedVojtaConst := Eq.refl liftedVojtaBound

theorem imported_vojta_const_eq : EffectiveDiophantineBounds2.importedVojtaConst = importedVojtaBound E.importedConstantZero importedBlockSize := Eq.refl EffectiveDiophantineBounds2.importedVojtaConst

theorem imported_vojta_bound_eq : importedVojtaBound = fun B s => jump2^[7] (importedBaseBound B s) := Eq.refl importedVojtaBound

theorem base_bound_eq_jump_nine : heightThreshold5 = jump2^[9] fun b => ack (4 * b + 21) (b + 5) := Eq.refl heightThreshold5

theorem lifted_vojta_iterated_lift_ack {B : ℕ → ℕ} {k m : ℕ} (hB : B = fun g => ack m (g + 5)) (hm : m = 4 + (k + 8) + 1) :
    IteratedLift k liftedVojtaBound B :=
  iterated_lift_ack_of_small_base imported_base_le_ack_four_iterate lifted_vojta_bound_eq imported_vojta_const_eq (congrFun (congrFun imported_vojta_bound_eq _) _) imported_vojta_const_is_growth hB hm

theorem is_growth_jump_nine_of_le_ack {V V' B : ℕ → ℕ} (hB : B = jump2^[9] fun b => ack (4 * b + 21) (b + 5)) (good : Good V)
    (hV : V = V') (le : ∀ g, V' g ≤ ack 12 (g + 5)) : Good B := by
  subst hV
  have h : Good fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((good.2 b).trans (le b)).trans (ack_le_ack (by omega) le_rfl)⟩
  generalize (fun b => ack (4 * b + 21) (b + 5)) = D at hB h
  subst hB
  exact h.jump_iterate_step_bounded 9

theorem iterated_lift_one_jump {G : ℕ → ℕ} (h : Good G) : IteratedLift 1 G (jump2 G) := ⟨h, fun _ => by rw [Function.iterate_one]⟩

theorem ack_fourteen_bound_eq : ackFourteenBound = fun g => ack 14 (g + 5) := Eq.refl ackFourteenBound

theorem eleven_jump_bound_eq : elevenJumpBound = jump2^[11] fun b => ack (4 * b + 21) (b + 5) := Eq.refl elevenJumpBound

theorem computable_ack_fourteen_bound : Computable ackFourteenBound := computable_ack_shift ack_fourteen_bound_eq

theorem eleven_jump_eq_jump_jump_base : elevenJumpBound = jump2 (jump2 heightThreshold5) := iterate_eleven_eq_apply_twice_nine jump2 eleven_jump_bound_eq base_bound_eq_jump_nine

theorem computable_eleven_jump_bound : Computable elevenJumpBound :=
  computable_jump_jump eleven_jump_eq_jump_jump_base (height_bound_function_computable computable_amplify_growth)

theorem lifted_vojta_lift_ack_fourteen : IteratedLift 1 liftedVojtaBound ackFourteenBound := lifted_vojta_iterated_lift_ack ack_fourteen_bound_eq (by norm_num)

theorem base_bound_is_growth : Good heightThreshold5 :=
  is_growth_jump_nine_of_le_ack base_bound_eq_jump_nine imported_vojta_const_is_growth imported_vojta_const_eq imported_vojta_le_ack_twelve

theorem frame_bound_of_jump {G : ℕ → ℕ} (h : Good G) (all : CombinedArithmeticBounds G) : BoundedDegreeDenseHeightBound (jump2 G) :=
  (height_bound_implications_of_lift (iterated_lift_one_jump h)).2 all.1

theorem frame_bound_jump_base : BoundedDegreeDenseHeightBound (jump2 heightThreshold5) := frame_bound_of_jump base_bound_is_growth HeightBounds12.combined_bounds_at_height_threshold

theorem quantitative_bounds_of_pipeline : Integral.QuantitativeIntegralAndThueBounds :=
  Integral.quantitative_integral_thue_bounds discriminant_and_northcott_bounds (integral_basis_to_regular_dual_basis exists_two_chart_integral_basis trace_dual_denominator_bounds) (differential_basis_of_trace_duality trace_dual_denominator_bounds)
    trace_dual_denominator_bounds

structure IntegralThueBounds (B : ℕ → ℕ) : Prop where
  int : Integral.rationalIntegralPointBoundWith (B 0)
  twice_score_sub_norm_sq_le : Integral.scalingHeightBoundWith B
  thue_int_family_ack_fourteen : Integral.UniformPrimitiveThueSolutionBound B
  field : Integral.discrBoundedIntegralPointCount B

theorem integral_thue_bounds_of_lift {G B : ℕ → ℕ} (h : IteratedLift 1 G B) (fibre : UnrestrictedDenseHeightBound G) : IntegralThueBounds B := by
  obtain ⟨a, b, c⟩ := (quantitative_bounds_of_pipeline _ _ h).1 fibre
  refine ⟨a, b, c, Integral.discr_point_bound_of_iterate_le discriminant_and_northcott_bounds _ _ h.1 (fun n => ?_) fibre⟩
  have := h.2 n
  rw [Function.iterate_one] at this
  exact (h.1.iterate_le_of_le_ninety_nine (by norm_num) n).trans this

theorem deriv_le_of_monomial_bound : IntegralThueBounds ackFourteenBound := integral_thue_bounds_of_lift lifted_vojta_lift_ack_fourteen lifted_vojta_height_bound

theorem rational_integral_point_bound_ack : Integral.rationalIntegralPointBoundWith (ackFourteenBound 0) := deriv_le_of_monomial_bound.int

theorem uniform_integral_point_bound_ack : UniformPowerValues.IntegralPointBound2 (ackFourteenBound 0) :=
  UniformPowerValues.integral_point_bound_of_integral rational_integral_point_bound_ack

theorem scaling_height_bound_ack : Integral.scalingHeightBoundWith ackFourteenBound := deriv_le_of_monomial_bound.twice_score_sub_norm_sq_le

theorem thue_int_family_ack_fourteen : Integral.UniformPrimitiveThueSolutionBound ackFourteenBound := deriv_le_of_monomial_bound.thue_int_family_ack_fourteen

theorem discr_point_count_ack : Integral.discrBoundedIntegralPointCount ackFourteenBound := deriv_le_of_monomial_bound.field

theorem integral_point_bound_of_jump_jump {G B : ℕ → ℕ} (hB : B = jump2 (jump2 G)) (h : Good G) (fibre : BoundedDegreeDenseHeightBound (jump2 G)) :
    Integral.integralPointBoundWith B := by
  subst hB
  exact (quantitative_bounds_of_pipeline _ _ (iterated_lift_one_jump h.jump2)).2.1 fibre

theorem integral_point_bound_eleven_jump : Integral.integralPointBoundWith elevenJumpBound :=
  integral_point_bound_of_jump_jump eleven_jump_eq_jump_jump_base base_bound_is_growth frame_bound_jump_base

theorem integral_basis_corollaries : HyperellipticGenusFormula ∧ PoleSpaceDimensionFormula :=
  integral_basis_corollaries_reduction exists_two_chart_integral_basis trace_dual_denominator_bounds (differential_basis_of_trace_duality trace_dual_denominator_bounds)

end ArithmeticCore.ExplicitAckermannBounds
