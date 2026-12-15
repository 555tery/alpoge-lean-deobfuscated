/- Reading edition
Obtains the projective input and proves the number-field height inequality for every
degree and ε = 1/(n + 1), including the explicit triple-exponential bound.
-/

import P.ExplicitBounds.A.ArithmeticModelIngredientAssembly
import P.ExplicitBounds.W.WittLeadingFormEstimateAssembly
import P.ExplicitBounds.P.PreliminaryHypothesesBundle
import P.ExplicitBounds.P.ProjectiveLevelBoundMainTheorem
import P.ExplicitBounds.A.AssembleArithmeticModel
import P.ExplicitBounds.T.TangentIngredientsAndSharpInequalities
import P.ExplicitBounds.L.LocalArithmeticAssembly
import P.ExplicitBounds.R.RelativeHeightInputsFromGrowth
import P.Elimination.W.WittGridExtensionAndElimination
import P.ExplicitBounds.A.AuxiliaryHeightTransfer
import P.ExplicitBounds.A.AlgebraicIndependenceSpecialization
import P.ExplicitBounds.R.RootRelationSpecializationProof
import P.ExplicitBounds.R.RegularSystemLiftAssembly

namespace ArithBounds.ProjectiveEstimates.LevelBounds
open ArithmeticCore ArithmeticCore.V ProjectiveEstimates.OrderedLevels ArithmeticCore.V.Vojta
    ProjectiveEstimates.CommonModelForValuationBounds

theorem projective_level_seven_estimate (a : ℕ) : HoldsAbove (importedProjectiveLevelBound a 7) (laurentFrameHeightRelation a) :=
  projective_level_bound_holds_above growth_iterate_estimates iterate_growth_add_le_pow all_preliminaries_hold
      integral_transfer_forward_bound
      prime_selection_to_witt_vanishing
    arithmetic_bounds_of_forward_step denominator_product_bound2 slope_one_level_bound_holds simple_root_weight_bound_holds
        witt_filtration_forward_step
    weighted_root_sum_to_chart_transfer cover_of_degree_one_and_descent elimination_bounds_holds PrimeBounds.uniform_selection
        IntegralCoordinateTransfer.code_size_satisfies_reduction
    (WittPerturbations.homogenizeWittPoly witt_coordinate_results) PolynomialElimination.elim
        EffectiveChain.auxiliary_height_transfer_holds a

theorem projective_estimate_of_eight_le {i : ℕ} (hi : 8 ≤ i) (a : ℕ) : tangentSystemHeightRelation a (importedProjectiveLevelBound a i) :=
  projective_bounds_of_level_ge_eight (model_ingredients_of_model TransferCertificate.projectiveEstimates_holds)
      WittChartReduction.filtration_laws
      EffectiveChain.polynomial_bound_properties_hold2 growth_iterate_estimates exists_weighted_auxiliary_polynomial
      tangent_condition_of_approximation
    selected_leading_coeff_representation (fun a => point_model_above_level_four
        (WittBounds.relative_height_inputs_of_growth growth_iterate_estimates) a
      DifferentialSpecialization.RationalExtensions.regular_system_lift ArithBounds.FrameSpecialization.independent_variable_specialization
          ArithBounds.FrameSpecialization.root_relation_specialization) projective_level_seven_estimate hi a

theorem projective_input : LevelBoundsAllLevels := ImportedChain.tangent_ingredients.hAlgebraic13
    growth_iterate_estimates integer_relation_of_rational_relation
    (projective_estimate_of_eight_le le_rfl)

theorem sharp_inequalities_and_all_degrees : (∀ d n : ℕ, StatementData.SharpInequalityAt2 d (1 / (n + 1))
    (sharp_inequality_all_degrees d n)) ∧
    StatementData.explicitTowerBound :=
  ImportedChain.sharp_inequalities_of_imported_chain growth_iterate_estimates (projective_estimate_of_eight_le
      le_rfl) LevelPolynomials.local_arithmetic_main construction_bound_of_closure
      Construction6.ht_lt_of_sum_product_state_zero

end ArithBounds.ProjectiveEstimates.LevelBounds

theorem ArithBounds.sharp_inequality_all_degrees : StatementData.SharpInequalityAllDegrees2 :=
    ArithBounds.ProjectiveEstimates.LevelBounds.sharp_inequalities_and_all_degrees.2
