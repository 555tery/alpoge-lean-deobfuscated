/- Reading edition
Combines numerical and structural bounds to derive the rule criterion from uniform
dimension comparison and assembles the implication from lattice model hypotheses.
-/

import P.Arithmetic.R.RuleComparisonCriterionAssembly
import P.Arithmetic.U.UniformRulePrimeRealizationAssembly
import P.Arithmetic.C.ComparisonToRuleParameterBounds
import P.Arithmetic.T.ThresholdFiniteIndexEstimate
import P.Arithmetic.L.LiftedConstraintEvaluationMaps
import P.Arithmetic.J.JoinedExpressionDominance
import P.Arithmetic.R.RuleInequalityPerturbationBounds
import P.Arithmetic.E.ExpressionValuationLowerBounds
import P.Arithmetic.M.MaximalElementValuationBounds
import P.Arithmetic.B.BoundedAtomsOfLiftedConstraints
import P.Arithmetic.A.AtomCountsForLiftedRuleExpressions
import P.Arithmetic.L.ListSumBoundsAndRuleAssembly
import P.Arithmetic.R.RulePieceFiniteIndexEstimate
import P.Arithmetic.L.LiftedRuleRelativeValueApproximation
import P.Arithmetic.W.WeightedRuleInequalityAssembly
import P.Arithmetic.N.NormalizedRuleHeightEstimates
import P.Arithmetic.W.WeightedSumScalingError
import P.Arithmetic.W.WellFormedRuleComponentBounds

namespace ArithmeticCore.E.LiftedConstraints

theorem comparison_to_rule_criterion : ArithmeticCore.E.comparisonToRuleCriterion :=
  comparison_to_rule_criterion2 isWindowWeight.rule_component_bounds_of_wellFormed rule_piece_height_ratio_bounds
      scale_pos_of_prime_le isWindowWeight.weighted_ratio_error_bound list_sum_bounds_of_length_le
      comparison_rule_error_le_inv_k comparison_stage_parameter_bounds comparison_scale_and_prime_bounds

theorem rule_estimates_of_lattice_models : liftedModelToRuleRealization :=
  rule_realization_of_lifted_estimates atomCount_up_le rule_K_atomCount_and_piece_bounds2 fixed_scale_atom_bounds
      up_false_atom_bounds_and_support up_true_t_atom_bounds_and_support isWindowWeight.up_eval_le_max
      isWindowWeight.max_eval_le_digit_val isWindowWeight.rule_atoms_le_conclusion
    isWindowWeight.psi_lower_bound_of_size isWindowWeight.psi_bound_of_lower_bound derive_threshold_finite_index_bound
        derive_rule_piece_finite_index_bound derive_weighted_rule_inequality eval_constraint_eq_mapped_lift
        lifted_constraint_estimate_of_zero isWindowWeight.rule_system_bound_assembly rel_diff_le_of_val_bounds
    isWindowWeight.derive_rule_relative_approximation rule_inequality_perturbation combined_rule_error_le_inv_m
        isWindowWeight.rule_component_bounds_of_wellFormed rule_piece_height_ratio_bounds scale_pos_of_prime_le
        list_sum_bounds_of_length_le

end ArithmeticCore.E.LiftedConstraints
