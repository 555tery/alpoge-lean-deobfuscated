/- Reading edition
Uses ack 18 (g + 5) in a model bound for curves with sufficiently many points. A separate
sixteenfold jump gives a uniform point count and related arithmetic and geometric
estimates.
-/

import P.Arithmetic.E.ExplicitAckermannIntegralBounds
import P.Consequences.Q.QuantitativeBoundsAssemblyPart2
import P.Consequences.R.RationalDistanceBoundsFromCurveCounts

namespace ArithmeticCore.CurveBounds2
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticResults ArithmeticResults.Curves2 ArithmeticResults.RelativeHeightBounds Polynomial

def manyPointsModelConstant (g : ℕ) : ℕ := ack 18 (g + 5)

def sixteenJumpPointBound : ℕ → ℕ := jump2^[16] fun b => ack (4 * b + 21) (b + 5)

theorem ack_eighteen_bound_eq : manyPointsModelConstant = fun g => ack 18 (g + 5) := Eq.refl manyPointsModelConstant

theorem uniform_bound_eq : sixteenJumpPointBound = jump2^[16] fun b => ack (4 * b + 21) (b + 5) := Eq.refl sixteenJumpPointBound

theorem computable_ack_eighteen_bound : Computable manyPointsModelConstant := ExplicitAckermannBounds.computable_ack_shift ack_eighteen_bound_eq

theorem iterate_sixteen_eq_seven_of_nine {α : Type} (f : α → α) {x y z : α} (hz : z = f^[16] x) (hy : y = f^[9] x) : z = f^[7] y := by
  subst hz hy
  rfl

theorem computable_of_eq_jump_seven {G B : ℕ → ℕ} (hB : B = jump2^[7] G) (h : Computable G) : Computable B := by
  subst hB
  generalize 7 = i
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact computable_amplify_growth _ ih

theorem uniform_bound_eq_jump_seven : sixteenJumpPointBound = jump2^[7] heightThreshold5 :=
  iterate_sixteen_eq_seven_of_nine jump2 uniform_bound_eq ExplicitAckermannBounds.base_bound_eq_jump_nine

theorem computable_uniform_bound : Computable sixteenJumpPointBound :=
  computable_of_eq_jump_seven uniform_bound_eq_jump_seven (height_bound_function_computable computable_amplify_growth)

theorem iterated_lift_five_ack_eighteen : IteratedLift 5 liftedVojtaBound manyPointsModelConstant :=
  ExplicitAckermannBounds.lifted_vojta_iterated_lift_ack ack_eighteen_bound_eq (by norm_num)

theorem curve_model_height_bound_of_lift {G B : ℕ → ℕ} (h : IteratedLift 5 G B) (fibre : UnrestrictedDenseHeightBound G) : BoundedModelOfManyPoints B :=
  (Curves2.quantitative_bounds_of_pipeline _ _ h).1 fibre

theorem curve_model_height_bound_ack_eighteen : BoundedModelOfManyPoints manyPointsModelConstant := curve_model_height_bound_of_lift iterated_lift_five_ack_eighteen lifted_vojta_height_bound

structure UniformCurveAndPointBounds (B : ℕ → ℕ) : Prop where
  degree : UniformPointCountBound B
  importedPlaneHeightTheorem : UniformAffineZeroCountBound B
  thue_int_family_ack_fourteen : Integral.numberFieldThueBoundWith B
  line : ConjugateSquareBounds.RationalDistanceStructureAt (B 0)
  importedLogarithmicGeneralBound : ConjugateSquareBounds.GeneralPositionBoundAt (B 0)
  hExceptionBound : HyperellipticHeights.lineOrCircleExceptionBound (B 0)

theorem uniform_bounds_of_jump_seven {G B : ℕ → ℕ} (hB : B = jump2^[7] G) (h : Good G) (all : CombinedArithmeticBounds G) : UniformCurveAndPointBounds B := by
  subst hB
  have frames := all.1
  have up : ∀ i k n, k + i ≤ n → IteratedLift k (jump2^[i] G) (jump2^[n] G) := fun i k n hn => ⟨h.jump_iterate_step_bounded i, fun b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← Function.iterate_add_apply]
    exact h.jump_iterate_mono (k + i) j b⟩
  have first : ∀ n, 1 ≤ n → BoundedDegreeDenseHeightBound (jump2^[n] G) := fun n hn =>
    (height_bound_implications_of_lift (by simpa only [Function.iterate_zero_apply] using up 0 1 n hn)).2 frames
  have c₆ := (Curves2.quantitative_bounds_of_pipeline _ _ (up 1 5 6 le_rfl)).2 (first 1 le_rfl)
  have hC7 := (Curves2.quantitative_bounds_of_pipeline _ _ (up 1 5 7 (by norm_num))).2 (first 1 le_rfl)
  have f₆ := first 6 (by norm_num)
  have hFinalBound := HyperellipticHeights.quantitative_conjugate_square_bounds _ _ (up 6 1 7 le_rfl) f₆ c₆.1 c₆.2
  exact ⟨hC7.1, hC7.2, (ExplicitAckermannBounds.quantitative_bounds_of_pipeline _ _ (up 6 1 7 le_rfl)).2.2 c₆.2, hFinalBound.1, hFinalBound.2,
    HyperellipticHeights.sharp_concentration (up 6 (0 + 1) 7 le_rfl).lift f₆ c₆.1 c₆.2⟩

theorem sharp_inequalities_and_all_degrees : UniformCurveAndPointBounds sixteenJumpPointBound :=
  uniform_bounds_of_jump_seven uniform_bound_eq_jump_seven ExplicitAckermannBounds.base_bound_is_growth HeightBounds12.combined_bounds_at_height_threshold

theorem point_bound_sixteen_jumps : UniformPointCountBound sixteenJumpPointBound := sharp_inequalities_and_all_degrees.degree

theorem uniform_affine_zero_count_bound : UniformAffineZeroCountBound sixteenJumpPointBound := sharp_inequalities_and_all_degrees.importedPlaneHeightTheorem

theorem number_field_thue_bound : Integral.numberFieldThueBoundWith sixteenJumpPointBound := sharp_inequalities_and_all_degrees.thue_int_family_ack_fourteen

theorem line_bound : ConjugateSquareBounds.RationalDistanceStructureAt (sixteenJumpPointBound 0) := sharp_inequalities_and_all_degrees.line

theorem general_position_bound : ConjugateSquareBounds.GeneralPositionBoundAt (sixteenJumpPointBound 0) := sharp_inequalities_and_all_degrees.importedLogarithmicGeneralBound

theorem line_or_circle_exception_bound : HyperellipticHeights.lineOrCircleExceptionBound (sixteenJumpPointBound 0) := sharp_inequalities_and_all_degrees.hExceptionBound

theorem squarefree_model_of_integral_basis : HyperellipticGenusFormula := ExplicitAckermannBounds.integral_basis_corollaries.1

theorem chart_corollary_of_integral_basis : PoleSpaceDimensionFormula := ExplicitAckermannBounds.integral_basis_corollaries.2

theorem exists_fermat_quartic_curve_model (F : Type) [Field F] [CharZero F] {c : F} (hc : c ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (t y : K), IsCurveFunctionField F K ∧ 2 ≤ genus2 F K ∧
      importedIsModel (C (C 1) * X ^ 4 - C (X ^ 4 - C c)) t y := by
  have h : Integral.IsSquarefreeBinaryForm 4 (X ^ 4 - C c : F[X]) :=
    ⟨(separable_X_pow_sub_C c (by norm_num) hc).squarefree, Or.inl natDegree_X_pow_sub_C⟩
  obtain ⟨K, _, _, t, y, -, hK, hm, -⟩ := Integral.superelliptic_model_exists F 4 (X ^ 4 - C c) 1 (by norm_num) one_ne_zero h.1
    (by rw [natDegree_X_pow_sub_C]; norm_num)
  exact ⟨K, _, _, t, y, hK, Integral.superelliptic_genus_of_form_bounds (integral_basis_to_regular_dual_basis exists_two_chart_integral_basis trace_dual_denominator_bounds) (differential_basis_of_trace_duality trace_dual_denominator_bounds)
    trace_dual_denominator_bounds F K 4 _ 1 t y le_rfl one_ne_zero h hK hm, hm⟩

end ArithmeticCore.CurveBounds2
