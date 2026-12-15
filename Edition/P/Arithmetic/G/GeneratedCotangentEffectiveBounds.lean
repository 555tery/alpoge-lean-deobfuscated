/- Reading edition
Derives specialization and box estimates from iterated growth bounds, then establishes
computable height bounds away from a divisor or exceptional locus.
-/

import P.Consequences.G.GeneratedCotangentGrowthLifts
import P.Arithmetic.L.LangSpecializationHeightBound

namespace ArithmeticCore.Effective.GeneratedCotangent2

open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2
    ArithmeticResults.GeneratedCotangent2

private theorem jump_iterate_add_apply (m n : ℕ) (H : ℕ → ℕ) (b : ℕ) :
    ArithmeticCore.V.Vojta.jump2^[m] (ArithmeticCore.V.Vojta.jump2^[n] H) b = ArithmeticCore.V.Vojta.jump2^[m + n] H b :=
  congrFun (Function.iterate_add_apply ArithmeticCore.V.Vojta.jump2 m n H).symm b

private theorem isGrowthFunction_composed : Good (importedBaseBound E.importedConstantZero importedBlockSize) :=
  (baseBound_properties E.importedConstantZero importedBlockSize uniform_integer_vanishing number_field_vanishing_reduction).1

private theorem box_estimates_of_three_more_jumps {n : ℕ} (G' : ℕ → ℕ) (h : ∀ b, ArithmeticCore.V.Vojta.jump2^[3 +
    n] (importedBaseBound E.importedConstantZero importedBlockSize) b ≤ G' b) :
    Size2.BoxEstimates G' :=
  size_holds_of_iterated_lift (ArithmeticCore.V.Vojta.jump2^[n] (importedBaseBound E.importedConstantZero
      importedBlockSize)) G' ⟨isGrowthFunction_composed.jump_iterate_step_bounded n, fun b =>
      (jump_iterate_add_apply 3 n _ b).trans_le (h b)⟩

theorem box_estimates_above_vojta_const : HoldsAbove importedVojtaConst Size2.BoxEstimates :=
  fun G' h => box_estimates_of_three_more_jumps (n := 4) G' h

private theorem lift_from_six_jumps (G' : ℕ → ℕ) (h : ∀ b, importedVojtaConst b ≤ G' b) :
    Lift (ArithmeticCore.V.Vojta.jump2^[6] (importedBaseBound E.importedConstantZero importedBlockSize)) G' :=
  IteratedLift.lift (i := 0) ⟨isGrowthFunction_composed.jump_iterate_step_bounded 6, fun b =>
      (jump_iterate_add_apply (0 + 1) 6 _ b).trans_le (h b)⟩

theorem bounded_domain_above_vojta_const : HoldsAbove importedVojtaConst Field.finiteFamilyBounds :=
  fun G' h => Field.specialization_of_bounded_quotients _ G' (lift_from_six_jumps G' h)
      (box_estimates_of_three_more_jumps (n := 3) _ fun b => le_of_eq rfl)

theorem integral_bound_above_vojta_const : HoldsAbove importedVojtaConst Field.LabelHeightStatement :=
  fun G' h => Field.label_height_of_monic_relation _ G' (lift_from_six_jumps G' h) (box_estimates_of_three_more_jumps (n :=
      3) _ fun b => le_of_eq rfl)

theorem four_jump_lift : IteratedLift 4 importedVojtaConst (ArithmeticCore.V.Vojta.jump2^[4] importedVojtaConst) :=
  ⟨imported_vojta_const_is_growth, fun _ => le_rfl⟩

theorem numerator_support_bound_four_jumps :
    UniformNumeratorSupportHeightBound (ArithmeticCore.V.Vojta.jump2^[4] importedVojtaConst) (growthValue
        (ArithmeticCore.V.Vojta.jump2^[4] importedVojtaConst)) :=
  effective_cotangent_of_four_lifts four_jump_lift box_estimates_above_vojta_const Field.regular_system_generic_lift
    Field.regularity_of_specialisation (Field.tangent_basis_of_dual_derivations
        LogJacobianBounds.finite_dual_derivations_exist LogJacobianBounds.derivation_eq_zero_of_basis)
    bounded_domain_above_vojta_const integral_bound_above_vojta_const ArithmeticCore.EffectiveDiophantineBounds2.vojta_base_height_bound

theorem four_jump_log_cotangent_estimate : UniformHeightConductorBound (growthValue
    (ArithmeticCore.V.Vojta.jump2^[4] importedVojtaConst)) :=
  height_conductor_of_four_lifts (G' := ArithmeticCore.V.Vojta.jump2^[4] importedVojtaConst) four_jump_lift
      box_estimates_above_vojta_const
    Field.regularity_of_specialisation ArithmeticCore.EffectiveDiophantineBounds2.vojta_base_height_bound

theorem four_jump_bounds_computable :
    Computable (ArithmeticCore.V.Vojta.jump2^[4] importedVojtaConst) ∧
        Computable₂ (growthValue (ArithmeticCore.V.Vojta.jump2^[4] importedVojtaConst)) :=
  ⟨computable_iterate_jump5 computable_amplify_growth ArithmeticCore.EffectiveDiophantineBounds2.vojta_bound_computable_and_effective.1 4,
    computable_degreeAdjustedGrowth (computable_iterate_jump5 computable_amplify_growth
        ArithmeticCore.EffectiveDiophantineBounds2.vojta_bound_computable_and_effective.1 4)⟩

theorem height_bound_off_divisor : HeightBoundOffDivisor :=
  height_off_divisor_of_support_bound _ _ numerator_support_bound_four_jumps

theorem height_bound_outside_locus : HeightBoundOutsideLocus :=
  height_outside_locus_of_conductor _ four_jump_log_cotangent_estimate

end ArithmeticCore.Effective.GeneratedCotangent2
