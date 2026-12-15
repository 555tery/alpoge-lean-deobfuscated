/- Reading edition
Combines height recursion properties with constraint estimates, weight selection,
polynomial evaluation, and auxiliary membership results to establish the reduction to
scaled vanishing.
-/

import P.NumberFields.P.PrimeSelectionBoundAssembly
import P.NumberFields.W.WittPolynomialGridExtension
import P.NumberFields.C.ConstraintDimensionGainInequalities
import P.NumberFields.C.ConstraintCoannihilatorDimensionBound
import P.NumberFields.T.TranslatedWeightCoordinateMonotonicity
import P.NumberFields.W.WittSubstitutionWeightBounds
import P.NumberFields.F.FrobeniusPowerConstraintMembership
import P.NumberFields.S.SubstitutedWittMonomialMembership
import P.NumberFields.W.WittExpansionRemainderMembership
import P.NumberFields.N.NullMembershipReduction
import P.NumberFields.S.StageLengthBound
import P.NumberFields.S.StageBoundsImplyVanishing
import P.NumberFields.T.TupleRuleSinglePieceBound
import P.NumberFields.P.PolynomialEvaluationLogHouseBound
import P.NumberFields.N.NumberFieldTupleValuation
import P.NumberFields.S.ScaledWittPolynomialVanishing
import P.Arithmetic.T.TowerConstantNumericalBounds
import P.Arithmetic.C.ConstantSizeWeightEstimates
import P.Arithmetic.W.WeightSelectionInequalities
import P.Arithmetic.S.StageExpressionAtomCountAndValidity
import P.Arithmetic.T.TupleWeightsAtMostOne

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2

theorem scaled_vanishing_of_height_recursion (hT : heightRecursionProperties) : ruleToScaledVanishingReduction :=
  prime_selection_bound_of_estimates hT normalized_gain_properties_hold gain_lower_bound_holds translated_above_mono_holds
      polynomial_evaluation (constraint_size_statement_holds constant_statement_holds) weight_selection_statement_holds
    (stage_estimate_from_auxiliary_estimates translated_above_mono_holds constant_statement_holds
        weighted_rule_statement_holds copy_index_weight_bounds_hold copied_relation_monomial_estimate
        copied_frobenius_power_estimate witt_difference_monomial_estimate) stage_normalized_dimension_gain_bound
        witt_null_space_vanishing_from_stage_bounds constant_statement_holds
    E.PositivelyHomogeneous.tuple_weights_at_most_one unit_rules_have_at_most_one_placement log_house_eval_bound_holds
        rule_coordinate_admissibility scaled_lift_compatibility_holds

end ArithmeticCore.NumberFields.PrimeSelectionBound
