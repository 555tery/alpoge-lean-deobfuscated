/- Reading edition
Combines results on differential forms, affine charts and local parameters to establish
two height reductions and a height estimate for families of top forms.
-/

import P.Arithmetic.M.MainBoundsFromIngredientsPart2
import P.Arithmetic.I.IntegralGeneratorDiscriminantBounds
import P.Arithmetic.T.TensorCoordinateHeightAndCountingBounds
import P.Arithmetic.P.PolynomialEvaluationThroughSubalgebras
import P.Arithmetic.B.BoundedSpecializationAndPolynomialEvaluation
import P.Arithmetic.T.TransferOfPairBoundsToVarieties
import P.Vojta.B.BoundedPresentationOfTopDifferentials
import P.Vojta.S.SchemeBoundsFromBoundedPresentations
import P.Vojta.A.AffineChartRegularityCriterion
import P.Vojta.P.PairChartLocalizationTransfer
import P.Vojta.R.RegularTopFormsInParameterCoordinates
import P.Vojta.C.ClosedSpecializationsInOpenSets
import P.Vojta.D.DerivationBasisFromDifferentialRank
import P.Vojta.D.DerivationDeterminantPairing
import P.Vojta.H.HomogeneousFormOffIdealSupport
import P.Vojta.F.FunctionFieldDifferentialRank
import P.Vojta.R.RegularParametersAndLogFormReduction
import P.Vojta.L.LogarithmicTopFormDeterminantReduction
import P.Vojta.A.ArithmeticDataExistence
import P.Vojta.N.NonzeroIntegralPrimitiveElement
import P.Vojta.C.ClosedPointParameterDifferentials
import P.Vojta.T.ThetaChartAlgebraEquality
import P.Vojta.F.FiniteHomogeneousVanishingGenerators
import P.Vojta.T.ThetaCoordinatesGenerateFunctionField
import P.Vojta.T.ThetaFormLift
import P.Vojta.D.DifferentialBasesFromSmoothCharts
import P.Vojta.N.NonvanishingFormAtPoint
import P.Vojta.W.WedgeSumsViaDeterminants

namespace ArithmeticCore.VarietyHeights
open ArithmeticCore.V.SchemeSetting2 ArithmeticCore.EffectiveTranscendence

theorem variety_height_reductions : (MainPeriodSpecializationBound → ExplicitSharpLogFormHeightBound) ∧
    (MainPeriodBound → ExplicitLogFormHeightBound) :=
  transfer_pair_bounds_to_varieties det_pairing_exists (nonvanishing_form_at_point nonvanishing_form_off_support)
    (top_form_log_reduction (pair_chart_reduction theta_chart_adjoin_eq affine_chart_local_rings) closed_point_specialization
      (log_form_reduction (regular_form_reduction stalk_differential_basis
        regular_params_span_differentials wedge_sum_collapse)))
    (fun _ _ _ => is_divisorial_form_of_pair_form) subalgebra_relation_transfer
    (specialization_of_alg_size_and_growth arithmetic_proof_inputs.sizes (sized_element_closure
        arithmetic_proof_inputs.sized)) explicit_integral_generator_bounds
    (tensor_bounds_of_generator_bounds _ explicit_integral_generator_bounds)

theorem effective_variety_height_bound : ExplicitSharpLogFormHeightBound := variety_height_reductions.1 main_period_specialization_bound

theorem top_form_family_height_bound : SchemeTopFormHeightBound :=
  scheme_bound_of_bounded_presentation (bounded_presentation_of_geometric_data (arithmetic_data_exists exists_integral_primitive_element
    theta_coords_generate differential_rank_eq_dim derivation_basis_exists nonvanishing_form_off_support theta_form_lift
    vanishing_ideal_fin_gen) differential_rank_eq_dim affine_chart_local_rings closed_point_specialization
    regular_params_span_differentials) _ effective_variety_height_bound

end ArithmeticCore.VarietyHeights
