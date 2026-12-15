/- Reading edition
Assembles computable bounds from growth and transfer hypotheses and derives uniform model,
logarithmic form and sharp discriminant height estimates.
-/

import P.Arithmetic.M.MainEffectiveHeightAssembly
import P.Arithmetic.G.GaussianRankOfRegularForms
import P.Arithmetic.B.BoundedPresentationsOfLogForms
import P.Arithmetic.G.GaussianRankChartConstruction
import P.Arithmetic.P.PairHeightBoundsFromGaussianCharts
import P.Arithmetic.L.LangVojtaBoundsFromPairHeightsPart2
import P.Arithmetic.R.RegularFormsFromLangVojta
import P.Arithmetic.N.NormalizedTupleHeightCount
import P.Arithmetic.N.NonexceptionalPointCountFromHeights
import P.Arithmetic.P.PairHeightBoundSpecializations
import P.Arithmetic.S.ScaledBoundsForTwoParameterCases
import P.Arithmetic.T.TangentConditionsFromIdealGenerators
import P.Arithmetic.C.ComputabilityOfAckermannHeightBounds

noncomputable section
namespace ArithmeticCore.EffectiveHeights

open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 StatementData

theorem computable_height_and_count_of_weak_bound (alg_of_size_finite_card_le2 : HeightTransfer2.AlgebraicSizeCountReduction) (transfer : HeightTransfer2.AbsoluteValueTransferReduction)
    (sections : Lang2.CoordinateHeightReduction2) (computable_amplify_growth : GrowthAmplificationComputable)
    (main_results_of_ingredients : WeakExplicitBoundStatement) : ComputableHeightAndCountBounds :=
  (exists_pow_eval_lower_bound alg_of_size_finite_card_le2 transfer sections computable_amplify_growth regular_gaussian_rank_bound bounded_charts_of_height_transfer lifted_pair_height_bounds lifted_lang_vojta_bounds2
    bombieri_lang_of_lang_vojta lifted_normalized_point_count nonexceptional_count_of_height_bounds).1 main_results_of_ingredients

theorem prime_selection_of_inputs (alg_of_size_finite_card_le2 : HeightTransfer2.AlgebraicSizeCountReduction) (transfer : HeightTransfer2.AbsoluteValueTransferReduction)
    (sections : Lang2.CoordinateHeightReduction2) (computable_amplify_growth : GrowthAmplificationComputable)
    (main_results_of_ingredients : StrongExplicitBoundStatement) : AbcCriteria :=
  (exists_pow_eval_lower_bound alg_of_size_finite_card_le2 transfer sections computable_amplify_growth regular_gaussian_rank_bound bounded_charts_of_height_transfer lifted_pair_height_bounds lifted_lang_vojta_bounds2
    bombieri_lang_of_lang_vojta lifted_normalized_point_count nonexceptional_count_of_height_bounds).2 main_results_of_ingredients

theorem uniform_and_log_form_bounds (h : ComputableHeightAndCountBounds) : UniformModelPairHeightConjecture ∧ LogFormHeightCountingBound :=
  ⟨(height_bound_specialization log_form_bounded_presentation weakAckermannJump).1 h.2.1, (height_bound_specialization log_form_bounded_presentation weakAckermannJump).2.2 h.2.2.1⟩

theorem assemble_sharp_discriminant_bound (good : Good sharpHeightConstant) (h : AbcCriteria) : SharpDiscriminantPairHeightBound :=
  (height_bound_specialization log_form_bounded_presentation sharpHeightConstant).2.1 good h.2.1

theorem height_result_of_weighted_elimination (named : WeightedCopyFamily.ExplicitInequalities2) (bound : WeightedCopyFamily.EmptySetBoundReduction)
    (h : HeightFunctions.EliminationBound ackermannGrowth fun g d => ackermannGrowth (g + d)) : computableHeightBound :=
  ⟨computable_scaled_height_bound2, computable_scaled_degree_bound, explicit_height_bound_holds scaled_bounds_one_and_zero named bound h⟩

end ArithmeticCore.EffectiveHeights
