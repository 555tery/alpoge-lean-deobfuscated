/- Reading edition
Collects sixteen implications used in the preliminary height hypotheses for chart
solutions and packages their proofs into a single conjunction.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
public import P.Vojta.I.InverseMatrixDerivationBounds
public import P.Vojta.S.ShortDerivativeRowsBySpanGrowth
public import P.Vojta.I.IteratedDerivationAlgebraicSize
public import P.Vojta.M.MonomialDependenceAndFirstIntegrals
public import P.Vojta.P.PolynomialModelsForIteratedDerivations
public import P.Vojta.C.ClearedPolynomialEvaluationBounds
public import P.Vojta.L.LocalVolumeFromTransformedRows
public import P.Vojta.D.DualDerivationLocalEstimates
public import P.Vojta.L.LeadingTermsOfComposedDerivations
public import P.Vojta.L.LocalMonomialDerivativeEstimates
public import P.Vojta.F.FirstIntegralsAndMonomialSpecialization
public import P.Vojta.B.BoundedIndependentDerivationConstruction
public import P.Vojta.D.DerivationExpansionDeterminantBounds
public import P.Vojta.S.SpecializationThroughIntermediateFields
public import P.Vojta.L.LogarithmicJacobianVolumeEstimates
public import P.Vojta.S.SummingLocalHeightInequalities

@[expose] public section

namespace ArithmeticCore.V.Main7.Main9.IsChartSolution

theorem lift_of_expansion_and_residues : CommutingFrameStep := bounded_basis_change_of_expansion

theorem auxiliary_implication : WronskianCriterionStep := short_wronskian_of_wronskian

theorem unit_step_chart_condition : IteratedSizeStep := iterated_derivation_size_of_box

theorem lift_of_expansion_and_step_condition : FirstIntegralsDichotomyStep := monomial_independence_or_integrals

theorem lift_chart_condition : MonomialModelStep := iterated_degree_bound_of_box_estimates

theorem lift_residue_condition : SiegelVanishingStep := evaluation_bound_of_degree_estimates

theorem lift_of_rational_place_bounds : VolumeUpperBoundStep := volume_estimate_of_row_bounds

theorem place_bound_of_volume_limit : LocalDerivativeVolumeStep := local_estimates_of_dual_derivations

theorem val_iterated_derivation_expansion : LeadingTermLeibnizIdentity := weighted_leading_term_formula

theorem lift_of_iterated_derivation_expansion : VanishingOrderStep := monomial_estimate_of_leading_terms

theorem combine_unit_step_conditions : FirstIntegralsFromRowTransformsStep := first_integral_bound_of_monomials

theorem lift_of_basis_and_expansion : DerivationDetCriterionStep := bounded_derivations_of_dual_expansion

theorem lift_of_derivation_expansion : JacobianComparisonStep := determinant_bound_of_basis_expansion

theorem compatibility_of_dual_and_embedding : JacobianDefectSumStep := specialization_bound_of_field_transfer

theorem combine_lifted_derivation_conditions : LocalVolumeComparisonStep := volume_bound_of_log_jacobian_split

theorem global_height_bound_reduction_holds : GlobalHeightBoundReduction := global_height_bound_of_local_estimates

theorem all : CommutingFrameStep ∧
    WronskianCriterionStep ∧
    IteratedSizeStep ∧
    FirstIntegralsDichotomyStep ∧
    MonomialModelStep ∧
    SiegelVanishingStep ∧
    VolumeUpperBoundStep ∧
    LocalDerivativeVolumeStep ∧
    LeadingTermLeibnizIdentity ∧
    VanishingOrderStep ∧
    FirstIntegralsFromRowTransformsStep ∧
    DerivationDetCriterionStep ∧
    JacobianComparisonStep ∧
    JacobianDefectSumStep ∧
    LocalVolumeComparisonStep ∧
    GlobalHeightBoundReduction :=
  ⟨bounded_basis_change_of_expansion,
    short_wronskian_of_wronskian,
    iterated_derivation_size_of_box,
    monomial_independence_or_integrals,
    iterated_degree_bound_of_box_estimates,
    evaluation_bound_of_degree_estimates,
    volume_estimate_of_row_bounds,
    local_estimates_of_dual_derivations,
    weighted_leading_term_formula,
    monomial_estimate_of_leading_terms,
    first_integral_bound_of_monomials,
    bounded_derivations_of_dual_expansion,
    determinant_bound_of_basis_expansion,
    specialization_bound_of_field_transfer,
    volume_bound_of_log_jacobian_split,
    global_height_bound_of_local_estimates⟩

end ArithmeticCore.V.Main7.Main9.IsChartSolution
