/- Reading edition
Shows that bounds holding above a growth function transfer to the jump of its threefold
jump iterate, then combines explicit inequalities to obtain computable growth bounds and
the main downstream statement.
-/

module
public import P.Vojta.E.EffectiveHeightReductionAssembly
public import P.Vojta.I.IntegralGeneratorArithmeticBounds
public import P.Vojta.T.ThetaTwistedCoordinateHeights
public import P.Vojta.B.BoundedPresentationOfTopDifferentials
public import P.Vojta.P.PairChartLocalizationTransfer
public import P.Vojta.T.ThetaChartAlgebraEquality
public import P.Vojta.A.AffineChartRegularityCriterion
public import P.Vojta.W.WedgeSumsViaDeterminants
public import P.Vojta.D.DerivationDeterminantPairing
public import P.Vojta.N.NonvanishingFormAtPoint
public import P.Vojta.H.HomogeneousFormOffIdealSupport
public import P.Vojta.A.ArithmeticDataExistence
public import P.Vojta.N.NonzeroIntegralPrimitiveElement
public import P.Vojta.T.ThetaCoordinatesGenerateFunctionField
public import P.Vojta.F.FunctionFieldDifferentialRank
public import P.Vojta.D.DerivationBasisFromDifferentialRank
public import P.Vojta.T.ThetaFormLift
public import P.Vojta.F.FiniteHomogeneousVanishingGenerators
public import P.Vojta.C.ClosedSpecializationsInOpenSets
public import P.Vojta.C.ClosedPointParameterDifferentials
public import P.Vojta.C.ComputabilityOfGrowthAmplification
public import P.Vojta.H.HeightTransferAlongLiftPart2
public import P.Vojta.S.SchemeBoundsFromBoundedPresentations
public import P.Vojta.L.LogarithmicTopFormDeterminantReduction
public import P.Vojta.R.RegularParametersAndLogFormReduction
public import P.Vojta.R.RegularTopFormsInParameterCoordinates
public import P.Vojta.D.DifferentialBasesFromSmoothCharts

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

theorem jump_iterate_transfers_bounds {G : ℕ → ℕ} (h₀ : Good G) (additionLawsExistIff : HoldsAbove G Size2.BoxEstimates) :
    (EffectiveDerivationBounds.ShiftedErrorHeightBound (jump2^[3] G) → SharpLogFormHeightBound (jump2 (jump2^[3] G))) ∧
      (EffectiveDerivationBounds.LinearErrorHeightBound (jump2^[3] G) → LogFormHeightBound2 (jump2 (jump2^[3] G))) := by
  have top := additionLawsExistIff _ (h₀.jump_iterate_mono 0 3)
  have three : jump2^[0 + 3] G = jump2 (jump2^[2] G) := Function.iterate_succ_apply' jump2 2 G
  have both := generator_and_comparison_bounds_jump integral_generator_bounds_of_lift twisted_height_bound_lift (h₀.jump_iterate_step_bounded 2)
  rw [← three] at both
  exact box_estimates_transfer_lift det_pairing_exists (nonvanishing_form_at_point nonvanishing_form_off_support)
    (top_form_log_reduction (pair_chart_reduction theta_chart_adjoin_eq affine_chart_local_rings) closed_point_specialization
      (log_form_reduction (regular_form_reduction stalk_differential_basis
        regular_params_span_differentials wedge_sum_collapse)))
    _ _ (lift_jump_of_growth (h₀.jump_iterate_step_bounded 3)) top both.1 both.2

theorem computable_bounds_of_explicit_inequalities (w : WeakExplicitBoundStatement) (e : StrongExplicitBoundStatement) (h : EffectiveDerivationBounds.ExplicitInequalities2) : ComputableLogFormHeightBounds := by
  have a := jump_iterate_transfers_bounds w.1 fun _ h => (w.2.2 _ h).height_bounds_of_growth_lift.1
  have b := jump_iterate_transfers_bounds e.1 fun _ h => (e.2.2 _ h).weak.height_bounds_of_growth_lift.1
  unfold EffectiveDerivationBounds.ExplicitInequalities2 EffectiveDerivationBounds.weakEffectiveBound EffectiveDerivationBounds.strongEffectiveBound at h
  unfold ComputableLogFormHeightBounds sharpLogFormConstant logFormConstant EffectiveDerivationBounds.weakEffectiveBound EffectiveDerivationBounds.strongEffectiveBound
  exact ⟨⟨computable_amplify_growth _ h.2.1, b.1 h.2.2.1⟩, computable_amplify_growth _ h.1.1, a.2 h.1.2.2.1⟩

theorem main_statement_of_computable_bounds (h : ComputableLogFormHeightBounds) : SchemeTopFormHeightBound :=
  scheme_bound_of_bounded_presentation (bounded_presentation_of_geometric_data (arithmetic_data_exists exists_integral_primitive_element
    theta_coords_generate differential_rank_eq_dim derivation_basis_exists nonvanishing_form_off_support theta_form_lift
    vanishing_ideal_fin_gen) differential_rank_eq_dim affine_chart_local_rings closed_point_specialization
    regular_params_span_differentials) _ h.1.2

end ArithmeticCore.V.SchemeSetting2
