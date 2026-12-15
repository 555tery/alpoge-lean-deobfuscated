/- Reading edition
Packages the stage statements into two bundles of hypotheses and derives the tangent minor
bound and the final tower bounds from them, together with an effective Nullstellensatz
instance.
-/

import P.Arithmetic.E.ExplicitNumberFieldHeightInequalities
import P.Arithmetic.M.MinorBoundQuotientStatements
import P.NumberFields.P.PeriodHeightFromDualBasis
import P.Vojta.R.RegularSystemLiftFromPrimeIdealsPart2
import P.Arithmetic.D.DescentScaleScheduleProof
import P.Arithmetic.T.TangentCramerBoundProof
import P.Vojta.I.IteratedGrowthTripleTowerBound
import P.Arithmetic.N.NoetherNormalizationByGenericShifts
import P.Arithmetic.E.EffectiveNullstellensatzViaNormalization
import P.Arithmetic.U.UniformNullstellensatzCertificates
import P.Arithmetic.A.AlgebraicDependenceDegreeBound
import P.Arithmetic.S.SiegelVanishingStepAssembly
import P.Arithmetic.G.GlobalHeightReductionSystems
import P.Vojta.M.MatchedGeneratedPrimeDefectReduction
import P.Vojta.B.BoundedRelationsFromEvaluationRank
import P.Vojta.C.CommonModelValuationBounds
import P.Vojta.D.DualDerivationsForTranscendenceBases
import P.Vojta.D.DerivationsDeterminedByTranscendenceBases
import P.Vojta.L.LocalLogarithmicDerivativeBounds
import P.Vojta.A.AssembledLogJacobianBounds
import P.Vojta.N.NormalizationPreservingNonintegrality
import P.Vojta.S.SeparatingValuationsForLogDerivatives
import P.Vojta.P.PrimeLocalizationDetectsNonintegrality
import P.Vojta.T.TruncatedCountFinitePlaceFormula
import P.Vojta.S.SummingLocalChartHeightBounds
import P.Vojta.M.MonicRelationOverIndependentParameters
import P.Vojta.P.ProjectiveLevelHypothesisAssembly
import P.Vojta.B.BaseGrowthIterationEstimates
import P.Vojta.A.ArithmeticHeightReductionStatementsPart2
import P.Vojta.B.BoundedQuotientsForPeriodRepresentations
import P.Vojta.H.HeightLowerBoundFromPolynomialIdentities
import P.Vojta.D.DerivativeStableRelationBounds
import P.Vojta.S.SystemHeightReductionByLocalFrames
import P.Vojta.E.ExceptionalSpecializationOfRelations
import P.Vojta.N.NonarchimedeanRankOneDeterminants
import P.Vojta.P.PlaceLogSumHeightMajorant

namespace ArithmeticCore.PointBounds2
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.ExtendedVars ArithmeticCore.ExtendedVars.PrimeDefects ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2

structure FrameInputs : Prop where
  traces : LinearPeriodBounds
  reduction9 : PointBoundReduction
  fields : ScaledPointBound
  next : TangentReductionFromWeightCutout
  zeroParamBound : ZeroParameterBoundFromRelations
  initial : InitialTangentSystemExists
  step : SuccessiveProductStepStatement
  heightGap : HeightGapRelationFromReduction
  auxiliary_structure_of_components : TangentBoundFromDetBound
  lim_mem : NonzeroTangentExtension
  frames : ExceptionalSplitStatement

structure ConsequenceInputs : Prop where
  quot : QuotientReductionStatement
  gradient : gradientHeightFromTangentBounds
  core8 : ConductorConsequence
  field : PairMinorBoundStatement
  dual : SpecialisedPolynomialReduction
  pairing_radical_bound : ExplicitUnitEquationStatement

open UniformExplicitBoundsForm in
theorem tangent_system_height_relation_holds (a : ℕ) : UniformExplicitBoundsForm.TangentHeightAuxiliaryBound a (importedProjectiveLevelBound a 9) :=
  tangent_height_auxiliary_reduction heightScale_properties_hold growth_properties_hold3 (arithmetic_model_choice (ramified_uniformizer_reduction fractional_ideal_approximation) (archimedean_bound_holds small_ideal_element_of_approximation))
    (One.generic_auxiliary_existence_of_inputs PeriodRepresentation.weighted_span_laws One.bordered_minor_linear_combination exists_weighted_witt_auxiliary generic_witt_approximation_holds adapted_rescaling_representation_holds) a _ _
    (forward_step_projective_level_of_lt (i := 7) growth_properties_hold3)
    (assemble_arithmetic_model polynomial_bound_properties2 growth_properties_hold3 a _ _ (forward_step_projective_level_of_lt (i := 4) growth_properties_hold3)
      (point_model_from_relative_height_bounds (RelativeHeightBounds.point_model_ingredients_of_growth_properties growth_properties_hold3) a Main7.SubstMap.regular_system_lift_holds Derivations2.independent_relations_specialize
        Derivations2.frame_relations_specialize _ fun _ => le_rfl))
    (projective_level_seven_bound
    ⟨factor_exponent_growth_estimate, assemble_polynomial_growth_bound, growth_step_norm_estimate, auxiliary_bound_of_polynomial_growth, denominator_product_bound, ScaledLevelEstimates.scaled_level_estimate, addition_law_bound_of_growth_lift,
      imported_model_estimates⟩ a _ fun _ => le_rfl)

theorem nullstellensatz_effective_holds : HeightGrowth.EffectiveNullstellensatz :=
  HeightGrowth.nullstellensatz_from_dependence_holds HeightGrowth.noether_normalization_holds HeightGrowth.algebraic_dependence_degree

theorem main_theorem_of_frames (t : FrameInputs) : ExplicitTangentAndRadicalBounds :=
  have s := RelativeHeightBounds.point_model_ingredients_of_growth_properties growth_properties_hold3
  have rank := HeightGrowth.certificate_from_nullstellensatz_holds nullstellensatz_effective_holds
  t.frames heightScale_properties_hold growth_properties_hold3 SmallHeight.place_log_sum_le_sum_heights s.height PrimeDefects.QuantitativeMatrixDescent.tangent_uniqueness_and_bounds_after_step (t.auxiliary_structure_of_components AbcCriteria.Compatibility.nonarchimedean_det_rank_one_update_bound)
    t.lim_mem iterated_growth_le_triple_tower fun a =>
    have hZeroFourSpec := common_model_bounds_after_step a _ _ (forward_step_projective_level_of_lt (i := 0) (j := 4) growth_properties_hold3)
    have hNineTenLeft := (forward_step_projective_level_of_lt (a := a) (i := 9) (j := 10) growth_properties_hold3).1
    t.heightGap heightScale_properties_hold t.initial PrimeDefects.QuantitativeMatrixDescent.descent_scale_schedule_exists a (importedProjectiveLevelBound a 9) hNineTenLeft
      (t.step heightScale_properties_hold a _ hNineTenLeft
        (t.fields heightScale_properties_hold (HeightGrowth.global_height_reduction rank) (MatchedGenerated.HeightGrowth.siegel_vanishing_step rank)
          (t.traces (Construction15.integral_scaling_of_ideal_bound small_ideal_element_of_approximation)) a _ _ (forward_step_projective_level_of_lt (i := 4) growth_properties_hold3)
          (t.reduction9 Main7.SubstMap.regular_system_lift_holds a _ _ (forward_step_projective_level_of_lt (i := 3) growth_properties_hold3) (of_forward_step_at_succ_level s a s.height 2)
            (regular_system_elimination_at_level_add_two s a 1) (monic_generator_at_level_three s a) (of_forward_step_at_succ_level s a s.inverse 2)
            (s.factor a _ _ (forward_step_projective_level_of_lt (i := 1) growth_properties_hold3) (of_forward_step_at_succ_level s a s.root 0) (of_forward_step_at_succ_level s a s.height 0)))
          (matched_generated_forward_reduction (LogJacobianBounds.separating_log_valuation_of_local LogJacobianBounds.dual_derivations_exist LogJacobianBounds.local_log_derivative_bound LogJacobianBounds.reduceSubspacePreservingImage
            LogJacobianBounds.exists_pole_valuation) LogJacobianBounds.dual_derivations_exist LogJacobianBounds.derivation_eq_zero_of_basis a _ _ (forward_step_projective_level_of_lt (i := 1) growth_properties_hold3)
            (degree_bound_of_linear_and_minpoly HeightGrowth.noether_normalization_holds Size2.exists_bounded_monic_relation a _ _ (forward_step_projective_level_of_lt (i := 0) growth_properties_hold3)))
          hZeroFourSpec.1 hZeroFourSpec.2)
        (tangent_system_height_relation_holds a) (t.next Vojta.QuantitativeMatrixDescent.cut2 a _ _ (forward_step_projective_level_of_lt (i := 0) growth_properties_hold3)))
      (t.zeroParamBound a _ _ (forward_step_projective_level_of_lt (i := 2) growth_properties_hold3) (of_forward_step_at_succ_level s a s.root 1) (regular_system_elimination_at_level_add_two s a 0))

theorem tower_instances_of_inputs (t : ConsequenceInputs) (frames : ExplicitTangentAndRadicalBounds) : TowerBoundInstances :=
  have s := RelativeHeightBounds.point_model_ingredients_of_growth_properties growth_properties_hold3
  ⟨ExplicitInequalities2.period_height_of_dual_basis_bound LogJacobianBounds.finite_dual_derivations_exist LogJacobianBounds.derivation_eq_zero_of_basis _
      (t.dual heightScale_properties_hold growth_properties_hold3 importedCharts.height_bound_from_local_estimates importedCharts.trunc_count_properties relation_closure_holds_after_step s.kernel
        s.parameters exceptional_specialization_holds period_reduction_of_quotient_bounds t.field t.quot frames),
    t.core8 heightScale_properties_hold growth_properties_hold3 system_reduction_after_forward_step t.quot t.gradient
      (height_bound_of_nullstellensatz nullstellensatz_effective_holds) frames, t.pairing_radical_bound heightScale_properties_hold t.quot frames⟩

end ArithmeticCore.PointBounds2
