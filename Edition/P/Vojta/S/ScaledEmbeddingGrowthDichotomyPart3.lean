/- Reading edition
Uses uniform Nullstellensatz certificates and iterated growth estimates to derive
alternatives involving bounded polynomial relations for selected coordinates of a point.
-/

import P.Vojta.Q.QuantitativeAtlasInputsConstructionPart3
import P.Arithmetic.M.MatchedGeneratedAssembly
import P.Vojta.M.MonicRelationOverIndependentParameters
import P.Vojta.R.RationalParameterEvaluationWeightsPart2
import P.Vojta.G.GermChartLiftBoundsPart2
import P.Vojta.S.ScaledEmbeddingResidueSpecializationPart2
import P.Vojta.S.ScaledEmbeddingIntegerDirections
import P.Vojta.B.BoundedGeneratorDataAssembly
import P.Vojta.C.CommonDenominatorHouseBound
import P.Vojta.I.IntegralTraceSpanningSelection
import P.Vojta.T.TraceBoundsForScaledTangentDirections
import P.Vojta.I.IntegralTangentGeneratorBounds
import P.Vojta.T.TangentComplementFromSpanningDirections
import P.Vojta.R.RegularSystemVariableEliminationProofPart2
import P.Vojta.A.AtlasLocalRealizabilityAssemblyPart2

namespace ArithmeticCore.V.AtlasAssembly
open ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.ExtendedVars.PrimeDefects

theorem scaled_embedding_iterate_bound (a : ℕ) : ExceptionalOrBoundedGeneratorData a (baseGrowth a)^[9 ^ 5] :=
  have rank := HeightGrowth.certificate_from_nullstellensatz_holds
    (HeightGrowth.nullstellensatz_from_dependence_holds HeightGrowth.noether_normalization_holds HeightGrowth.algebraic_dependence_degree)
  have hZeroFourSpec := common_model_bounds_after_step a _ _ (forward_step_projective_level_of_lt (i := 0) (j := 4) growth_properties_hold3)
  assemble_bounded_generator_data growth_properties_hold3 (HeightGrowth.global_height_reduction rank) (MatchedGenerated.HeightGrowth.siegel_vanishing_step rank) a _ _
    (forward_step_projective_level_of_lt (i := 4) (j := 5) growth_properties_hold3)
    (matched_generated_forward_reduction (LogJacobianBounds.separating_log_valuation_of_local LogJacobianBounds.dual_derivations_exist LogJacobianBounds.local_log_derivative_bound LogJacobianBounds.reduceSubspacePreservingImage
      LogJacobianBounds.exists_pole_valuation) LogJacobianBounds.dual_derivations_exist LogJacobianBounds.derivation_eq_zero_of_basis a _ _ (forward_step_projective_level_of_lt (i := 1) growth_properties_hold3)
      (degree_bound_of_linear_and_minpoly HeightGrowth.noether_normalization_holds Size2.exists_bounded_monic_relation a _ _ (forward_step_projective_level_of_lt (i := 0) growth_properties_hold3)))
    hZeroFourSpec.1 hZeroFourSpec.2

theorem coordinate_relation_or_point_bound : TangentComplementTrichotomy :=
  have parameters := rational_param_eval_weight jump_iterate_property.reg
  atlas_assembly_main growth_properties_hold3 jump_iterate_property.reg (variable_elimination_step jump_iterate_property.reg jump_iterate_property.extension jump_iterate_property.above)
    (germ_chart_lift growth_properties_hold3 (monic_generator_at_level_three (RelativeHeightBounds.point_model_ingredients_of_growth_properties growth_properties_hold3)) jump_iterate_property.reg jump_iterate_property.dependent parameters)
    (scaled_embedding_specialization MatchedGenerated.derivation_eval_eq_residue_ratio jump_iterate_property.reg jump_iterate_property.linear parameters) integer_directions_of_scaled_witnesses scaled_embedding_iterate_bound
    (assemble_integral_tangent_generators common_denominator_house_bound integral_trace_spanning_selection scaled_trace_direction_bound) tangent_complement_of_spanning

end ArithmeticCore.V.AtlasAssembly
