/- Reading edition
Proves the seven-jump combined hypothesis by chaining a one-jump box stage, a two-jump
quantitative matrix descent stage and a one-jump combined stage along lifts of iterated
jump functions.
-/

import P.Arithmetic.G.GrowthThresholdsForBoxAndFieldBounds
import P.Arithmetic.C.ComputableHeightBoundsFromPeriodsPart2
import P.Arithmetic.E.EffectiveVojtaBoundsAssembly

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2

private theorem one_jump_box_stage : DescentAlternativesOfModelRelation :=
  frame_specialization_assembly LogJacobianBounds.finite_dual_derivations_exist LogJacobianBounds.dual_derivations_exist LogJacobianBounds.derivation_eq_zero_of_basis
    (LogJacobianBounds.ratio_integral_of_separating_valuation valuation_subring_derivation_bound) LogJacobianBounds.exists_nonzero_log_jacobian_minor Derivations2.nonsingular_column_exchange
    Derivations2.independent_relations_specialize Derivations2.frame_relations_specialize Derivations2.model_identities_of_relations
    SmallHeight.place_log_sum_comparison quot_height_bound_holds tangent_minor_bounds_of_lift Field.regular_system_generic_lift Field.regularity_of_specialisation
    Field.sum_product_lift_of_regular_system Field.tangent_basis_of_dual_derivations Field.specialization_of_bounded_quotients Field.independence_of_quotient_bounds
    Field.derivation_bound_of_basis_exchange Field.generator_bound_holds Field.log_jacobian_comparison_of_chain_rule Field.exchange_tree_of_column_exchange
    Field.model_construction_of_field_estimates Field.chart_transfer_of_model_and_gate Field.basis_extension_of_dual_derivations Field.label_height_of_monic_relation
    Field.contraction_of_deriv_and_label_height Field.relation_bound_holds Field.place_specialization_step

private theorem two_jump_descent_stage : TangentExceptionOfStateDescent :=
  QuantitativeMatrixDescent.tangent_exception_of_state_descent growth_closure_properties_hold QuantitativeMatrixDescent.depthIndex QuantitativeMatrixDescent.tangent_exception_of_recursive_step

private theorem one_jump_combined_stage : HeightBoundsOfTangentException :=
  sum_product_inputs_assembly LogJacobianBounds.finite_dual_derivations_exist LogJacobianBounds.derivation_eq_zero_of_basis SmallHeight.place_log_sum_le_sum_heights CenteredGaussianCombinations.coordinate_zero_of_missing_block
    importedCharts.height_bound_from_local_estimates importedCharts.trunc_count_properties quot_height_bound_holds tangent_minor_bounds_of_lift Field.specialization_of_bounded_quotients
    Field.independence_of_quotient_bounds ExplicitBoundsAndTwoVarietyInputs.tangent_bound_of_local_pair_estimates ExplicitBoundsAndTwoVarietyInputs.quotient_bound_of_tangent_estimates ExplicitBoundsAndTwoVarietyInputs.frame_height_bound_of_lift
    ExplicitBoundsAndTwoVarietyInputs.system_exceptional_of_boundary ExplicitBoundsAndTwoVarietyInputs.system_height_bound_of_frame_bounds ExplicitBoundsAndTwoVarietyInputs.uniform_bounds_of_compatible_leads ExplicitBoundsAndTwoVarietyInputs.elimination_of_system_height ExplicitBoundsAndTwoVarietyInputs.zero_sum_height_bound_of_ratios
    ExplicitBoundsAndTwoVarietyInputs.primitive_sum_bound_of_tuple_height ExplicitBoundsAndTwoVarietyInputs.homogeneous_relations_of_box_bounds ExplicitBoundsAndTwoVarietyInputs.map_height_of_homogeneous_relations ExplicitBoundsAndTwoVarietyInputs.homogeneous_bound_of_elimination
    ExplicitBoundsAndTwoVarietyInputs.specialised_frame_bound_of_estimates ExplicitBoundsAndTwoVarietyInputs.period_cover_of_box_estimates ExplicitBoundsAndTwoVarietyInputs.specialised_height_of_frame_bounds ExplicitBoundsAndTwoVarietyInputs.period_height_of_dual_basis_bound

theorem seven_jump_combined_holds : SevenJumpCombinedHypothesis := by
  intro G h₀ hc G' hG'
  have up : ∀ i j, IteratedLift i G (jump2^[i + j] G) := (growth_closure_properties_hold _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, Good (jump2^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (growth_closure_properties_hold _ ih).2.2.1
  have mid : ∀ i j, IteratedLift j (jump2^[i] G) (jump2^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : RegularStateDescentAlternatives (jump2^[4] G) :=
    one_jump_box_stage _ _ (mid 3 1) (fun _ h => ArithmeticCore.EffectiveDiophantineBounds2.size_holds_of_iterated_lift _ _ ⟨h₀, h⟩) fun _ h => HeightBoundAssembly.effective_gate_of_period_bounds _ _ ⟨h₀, h⟩ hc
  have hn : RegularStateReduction (jump2^[4] G) :=
    state_reduction_of_lift _ _ ((growth_closure_properties_hold _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  have top : IteratedLift 1 (jump2^[6] G) G' :=
    ⟨good 6, fun b => by rw [← Function.iterate_add_apply]; exact hG' b⟩
  exact one_jump_combined_stage _ _ top (fun _ h => ArithmeticCore.EffectiveDiophantineBounds2.size_holds_of_iterated_lift _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => two_jump_descent_stage _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
