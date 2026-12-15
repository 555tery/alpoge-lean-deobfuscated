/- Reading edition
Combines rule reductions and integer vanishing with number field estimates to obtain
explicit tower bounds and effective uniform, rational and weak uniform abc statements.
-/

import P.Arithmetic.U.UniformBoundFromArithmeticReductions
import P.Arithmetic.E.EffectiveAbcReductionAssembly
import P.Arithmetic.E.ExplicitUniformDimensionComparison
import P.Arithmetic.A.AuxiliaryPolynomialGrowthCertificates
import P.Arithmetic.L.LiftedRuleCriterionAssembly
import P.Arithmetic.R.RuleToCoordinateVanishing
import P.Arithmetic.T.TupleWeightsAtMostOne
import P.Arithmetic.C.CombinedHeightBoundAssembly
import P.Arithmetic.R.RationalZeroPowerDivisibility
import P.Arithmetic.P.PositiveHomogeneityAssembly
import P.Arithmetic.I.InfiniteDepthScalingConclusion
import P.Arithmetic.E.ExplicitTowerBoundsForAbcConstants

namespace ArithmeticCore
open E

open ConstantTuple2 in
theorem E.rule_to_coordinate_vanishing : ruleToCoordinateVanishing :=
  PositivelyHomogeneous.rule_to_coordinate_vanishing2 pre_finiteness_statement_holds translation_length_lower_bound
      translated_monotone_statement_holds finiteness_statement_holds (constraint_size_statement_holds
      constant_statement_holds) weight_selection_statement_holds integer_polynomial_eval_height_bound
      (final_assembly_holds translated_monotone_statement_holds constant_statement_holds weighted_rule_statement_holds
      copied_substitution_weight_bounds substitution_statement_holds frobenius_power_statement_holds
      constant_tuple_expression_membership) hQPowBound2 vanishing_statement_holds constant_statement_holds
    PositivelyHomogeneous.tuple_weights_at_most_one PositivelyHomogeneous.combined_height_bound2 PositivelyHomogeneous.relations_pow_dvd_eval

theorem uniform_integer_vanishing : uniformIntegerVanishing importedConstantZero :=
  integer_vanishing_of_reductions UniformDimensionBounds.uniform_dimension_comparison
      InfiniteDepthScaling.scaling_for_imported_bound LiftedConstraints.comparison_to_rule_criterion
      E.rule_to_coordinate_vanishing PositivelyHomogeneous.of_le_const_level

theorem explicit_height_conductor_bound (d n : ℕ) : StatementData.FieldInequalityAt d (1 / (n + 1)) (explicitTotalBound d n) :=
  height_bound_of_integer_vanishing uniform_integer_vanishing number_field_vanishing_reduction F.factorization_statement2
      A.null_membership_statement LocalCertificateExistence.explicit_growth_certificate_family d n

theorem explicit_rational_abc_bound (n : ℕ) : StatementData.AbcInequalityAt (1 / (n + 1)) (baseKernel n) :=
    AdmissibleBounds.threshold_reduction n _ (explicit_height_conductor_bound 1 n)

theorem uniform_abc_nine_tower_bound : StatementData.FieldAbcWithNineLevels :=
    uniform_ninefold_of_height_bounds explicit_height_conductor_bound
theorem rational_abc_ten_tower_bound : StatementData.AbcWithTenLevels := abc_tenfold_of_natural_bounds explicit_rational_abc_bound

theorem E.effective_abc_conjunction : StatementData.EffectiveUniformAbc ∧ StatementData.EffectiveAbc ∧
    StatementData.WeakEffectiveUniformAbc :=
  AdmissibleBounds.effective_abc_forms_of_vanishing_data UniformDimensionBounds.uniform_dimension_comparison
      InfiniteDepthScaling.scaling_for_imported_bound LiftedConstraints.comparison_to_rule_criterion
      E.rule_to_coordinate_vanishing PositivelyHomogeneous.of_le_const_level
    number_field_vanishing_reduction F.factorization_statement2 A.null_membership_statement
        LocalCertificateExistence.explicit_growth_certificate_family UniformDimensionBounds.computable_of_id_and_square

theorem effective_uniform_abc : StatementData.EffectiveUniformAbc := E.effective_abc_conjunction.1
theorem effective_abc : StatementData.EffectiveAbc := E.effective_abc_conjunction.2.1
theorem weak_effective_uniform_abc : StatementData.WeakEffectiveUniformAbc := E.effective_abc_conjunction.2.2

end ArithmeticCore
