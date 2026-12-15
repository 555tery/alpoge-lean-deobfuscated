/- Reading edition
Combines imported projective level estimates at level seven and every level from eight
onward with growth and tower bounds to derive the sharp inequalities in every degree.
-/

import P.Arithmetic.A.ArithmeticModelAndSharpInequalityPart2
import P.Vojta.W.WittChartLeadingCoefficientAssembly
import P.Vojta.F.ForwardInputsAndProjectiveLevelBoundsPart2
import P.Vojta.P.ProjectiveLevelSevenBoundAssemblyPart2
import P.Arithmetic.P.PrimeDefectTransferAssembly
import P.Arithmetic.I.ImportedChainSharpInequalitiesPart2
import P.Arithmetic.L.LocalArithmeticPolynomialAssembly
import P.Arithmetic.P.PointModelIngredientsAssemblyPart2
import P.Vojta.R.RegularSystemLiftFromPrimeIdealsPart2
import P.Vojta.I.IndependentVariableRelationTransfer
import P.Vojta.M.MonicRootRelationTransfer
import P.Vojta.C.ClearingFromQuantitativeInputs
import P.Vojta.S.SelectedPlacePositiveLogBound
import P.Vojta.E.EvaluatedWittFiltrationLaws
import P.Vojta.W.WittInputsAndLatticeCore
import P.Elimination.W.WittGridExtensionAndCertificateFamily

namespace ArithmeticCore.One
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.TransferCertificate ArithmeticCore.ExtendedVars.PrimeDefects

theorem laurent_frame_height_relation_holds_above (a : ℕ) : HoldsAbove (importedProjectiveLevelBound a 7) (LaurentFrameAuxiliaryBound a) :=
  laurent_frame_height_relation_holds_above2 growth_properties_hold3 iterated_base_growth_add_bound forward_step_inputs prime_selection_reduction prime_selection_to_witt_vanishing
    vanishing_to_explicit_independence denominator_product_bound2 independence_to_degree_one_height simple_root_weight_step simple_root_to_weighted_root_sum
    weighted_root_sum_to_chart_transfer degree_one_to_general_height elimination_reduction PrimeBounds.uniform_selection number_field_vanishing_reduction
    (WittConstruction.clearing_of_quantitative_inputs witt_polynomial_inputs_hold) PolynomialElimination.elim auxiliary_height_transfer AuxiliaryTower.selected_place_height_bound a

theorem tangent_system_height_relation_of_level_ge {i : ℕ} (hi : 8 ≤ i) (a : ℕ) : TangentHeightAuxiliaryBound a (importedProjectiveLevelBound a i) :=
  tangent_system_height_relation_of_level_ge2 (tangent_height_inputs_of_model TransferCertificate.encoding_reduction) PeriodRepresentation.weighted_span_laws polynomial_bound_properties2 growth_properties_hold3 exists_weighted_witt_auxiliary generic_witt_approximation_holds
    adapted_rescaling_representation_holds (fun a => point_model_from_relative_height_bounds (RelativeHeightBounds.point_model_ingredients_of_growth_properties growth_properties_hold3) a ArithmeticCore.V.Main7.SubstMap.regular_system_lift_holds Derivations2.independent_relations_specialize
      Derivations2.frame_relations_specialize) laurent_frame_height_relation_holds_above hi a

theorem tower_exponent_bound : TowerExponentBound := ImportedChain.tangent_ingredients.lim_mem growth_properties_hold3 translation_bound_of_small_aux_polynomial (tangent_system_height_relation_of_level_ge le_rfl)

theorem sharp_inequalities_and_all_degrees : (∀ d n : ℕ, StatementData.SharpInequalityAt2 d (1 / (n + 1)) (sharpInequalityBound d n)) ∧ StatementData.explicitTowerBound :=
  ImportedChain.sharp_inequality_and_explicit_tower_bound growth_properties_hold3 (tangent_system_height_relation_of_level_ge le_rfl) InvariantTangentHeightBound.rootInvariants2 quantitative_matrix_descent_bound UniformSelection.PolyNorms.height_specialization_le

end ArithmeticCore.One

theorem ArithmeticCore.sharpInequalityBound : StatementData.SharpInequalityAllDegrees2 := ArithmeticCore.One.sharp_inequalities_and_all_degrees.2
