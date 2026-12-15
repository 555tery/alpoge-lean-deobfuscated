/- Reading edition
Derives a growth-function statement from a prime selection hypothesis by iterating the
jump operation on a growth function three times.
-/

module
public import P.Vojta.A.ArithmeticBoundsGrowthAssembly
public import P.Vojta.E.EffectiveSizeBundleAssembly
public import P.Vojta.H.HeightOfBoundedQuotients
public import P.Vojta.T.TangentDeterminantPolynomialBounds
public import P.Vojta.P.PeriodChartDeterminantReduction
public import P.Arithmetic.F.FieldHeightTangentAssemblyPart2

@[expose] public section

namespace ArithmeticCore.V.Main7
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field

theorem inputs_of_fourfold_lift (gate : ModelRelationOfPrimeSelection) : InputsOfFourfoldLift := by
  intro G G' hG hc
  have g₀ := hG.1
  have g₁ := g₀.jump2
  have h₀ : Good (jump2 (jump2 (jump2 G))) := g₁.jump2.jump2
  have la : HoldsAbove (jump2 (jump2 (jump2 G)))^[99 ^ 0] Size2.BoxEstimates := fun _ h => size_holds_of_iterated_lift _ _ ⟨g₀, h⟩
  have sizeLogCost : HoldsAbove (jump2 (jump2 (jump2 G)))^[99 ^ 0] ImportedModelRelationBound := fun _ h => gate _ _ ⟨g₀, h⟩ hc
  have am := g₀.holds_above_succ_of_lift 0 fun _ h => Size2.algebraic_arithmetic_bound_of_lift _ _ h
  have hZero5 := g₁.holds_above_jump_of_iterated_lift fun _ h => Size2.extended_size_bounds_of_iterated_lift _ _ h ((am.next g₀).at g₁ 0)
  have am := ((am.next g₀).next g₁).next g₁.jump2
  have hZero5 := hZero5.next g₁.jump2
  have cr := h₀.holds_above_succ_of_lift 0 fun _ h => Size2.bounded_linear_solution_of_lift _ _ h (am.at h₀ 0) (hZero5.at h₀ 0)
  have he := h₀.holds_above_succ_of_lift 0 fun _ h => quot_height_bound_holds _ _ h
  have ta := h₀.holds_above_succ_of_lift 0 fun _ h => tangent_minor_bounds_of_lift _ _ h
  have polyOfCoeffs := h₀.holds_above_succ_of_lift 0 fun _ h => specialization_of_bounded_quotients _ _ h (la.at h₀ 0)
  have limitForm := h₀.holds_above_succ_of_lift 1 fun _ h => independence_of_quotient_bounds _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.holds_above_succ_of_lift 0 fun _ h => derivation_bound_of_basis_exchange _ _ h (la.at h₀ 0)
  have ge := h₀.holds_above_succ_of_lift 0 fun _ h => generator_bound_holds _ _ h (la.at h₀ 0)
  have ex := h₀.holds_above_succ_of_lift 0 fun _ h => log_jacobian_comparison_of_chain_rule _ _ h (la.at h₀ 0)
  have normExponent := h₀.holds_above_succ_of_lift 1 fun _ h =>
    model_construction_of_field_estimates Derivations2.independent_relations_specialize Derivations2.frame_relations_specialize Derivations2.model_identities_of_relations
      (exchange_tree_of_column_exchange Derivations2.nonsingular_column_exchange) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.holds_above_succ_of_lift 2 fun _ h => chart_transfer_of_model_and_gate _ _ h (la.at h₀ 2) (normExponent.at h₀ 2) (sizeLogCost.at h₀ 2)
  have isAscending := h₀.holds_above_succ_of_lift 0 fun _ h => label_height_of_monic_relation _ _ h (la.at h₀ 0)
  have co := h₀.holds_above_succ_of_lift 1 fun _ h =>
    contraction_of_deriv_and_label_height (basis_extension_of_dual_derivations LogJacobianBounds.dual_derivations_exist LogJacobianBounds.derivation_eq_zero_of_basis)
      (LogJacobianBounds.ratio_integral_of_separating_valuation (LogJacobianBounds.separating_log_valuation_of_local LogJacobianBounds.dual_derivations_exist LogJacobianBounds.local_log_derivative_bound
        LogJacobianBounds.reduceSubspacePreservingImage LogJacobianBounds.exists_pole_valuation))
      LogJacobianBounds.exists_nonzero_log_jacobian_minor LogJacobianBounds.derivation_eq_zero_of_basis _ _ h (la.at h₀ 1) (de.at h₀ 1) (isAscending.at h₀ 1)
  have quarterMin := h₀.holds_above_succ_of_lift 0 fun _ h => period_cover_of_box_estimates _ _ h (la.at h₀ 0)
  exact ⟨(la.next h₀) _ hG.2, (cr.next h₀) _ hG.2, (he.next h₀) _ hG.2, (ta.next h₀) _ hG.2, (ga.next h₀) _ hG.2,
    (co.next h₀) _ hG.2, (isAscending.next h₀) _ hG.2, (polyOfCoeffs.next h₀) _ hG.2, (limitForm.next h₀) _ hG.2, (quarterMin.next h₀) _ hG.2⟩

end ArithmeticCore.V.Main7
