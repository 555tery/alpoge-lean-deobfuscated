/- Reading edition
Combines the auxiliary arithmetic and Witt polynomial estimates to establish the integer
vanishing reduction with the prescribed size function.
-/

import P.Arithmetic.I.IntegerVanishingReductionAssembly
import P.Arithmetic.D.DimensionGainSubmoduleInequalities
import P.Arithmetic.W.WittConstraintDimensionGain
import P.Arithmetic.T.TranslatedFiltrationCongruence
import P.Arithmetic.V.VanishingPolynomialFinitenessArgument
import P.Arithmetic.T.TowerConstantNumericalBounds
import P.Arithmetic.S.StageExpressionAtomCountAndValidity
import P.Arithmetic.W.WeightSelectionInequalities
import P.Arithmetic.C.ConstantTupleHeightEstimates
import P.Arithmetic.I.IntegerPolynomialEvaluationHeight
import P.Arithmetic.M.MonomialSupportSpanAssembly
import P.Arithmetic.C.ConstantSizeWeightEstimates
import P.Arithmetic.W.WittSubstitutionWeightBounds
import P.Arithmetic.T.TranslatedWittPowerMembership
import P.Arithmetic.C.ConstantTupleWittFiltrationBounds
import P.Arithmetic.R.RelativeDimensionGainStageEstimates
import P.Arithmetic.N.NullStageVanishingAssembly
import P.Arithmetic.D.DefectSubstitutionWeightFiltrations

namespace ArithmeticCore.ConstantTuple2

theorem integer_reduction_of_y_estimate (h : RelationMonomialMembership) : IntegerVanishingReduction importedConstantSizeC :=
  integer_reduction_of_aux_estimates pre_finiteness_statement_holds translation_length_lower_bound
      translated_monotone_statement_holds finiteness_statement_holds (constraint_size_statement_holds
      constant_statement_holds) weight_selection_statement_holds constant_tuple_valuation
      integer_polynomial_eval_height_bound final_assembly_holds weighted_rule_statement_holds
      copied_substitution_weight_bounds h frobenius_power_statement_holds constant_tuple_expression_membership
      hQPowBound2 vanishing_statement_holds constant_statement_holds

theorem integer_vanishing_reduction : IntegerVanishingReduction importedConstantSizeC :=
    integer_reduction_of_y_estimate substitution_statement_holds

end ArithmeticCore.ConstantTuple2
