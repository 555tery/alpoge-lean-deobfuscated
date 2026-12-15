/- Reading edition
Defines the collection of required proof components and uses it to derive a side bound and
the relative fixed-degree abc inequality.
-/

import P.Arithmetic.W.WittSubstitutionFiltrationLemmas
import P.Arithmetic.A.AdelicRestrictionHeight
import P.Arithmetic.I.ImportedFactorAndExponentGrowth
import P.Arithmetic.R.RelativeHeightInequalityAssemblyPart2
import P.Arithmetic.L.LaurentSpecializationAndTangentRelations
import P.Arithmetic.L.LocalExponentChoicesAndModelBounds
import P.Arithmetic.Z.ZeroDimensionalSystemHeightBounds
import P.Arithmetic.J.JacobianLiftingAndHeightEstimates
import P.Arithmetic.D.DifferentBoundsAndIntegralPolynomialSymbols
import P.Arithmetic.C.ConjugateFactorizationAndLocalLogBounds
import P.Arithmetic.D.DualNumberMinorsAndPlaceRestriction
import P.Arithmetic.P.PolynomialAbsorptionInGrowthSteps
import P.Arithmetic.U.UniversalPolynomialDerivativeBounds
import P.Arithmetic.T.TangentDimensionEstimate

namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.ExtendedVars ArithmeticCore.ExtendedVars.PrimeDefects ArithmeticCore.NumberFields
  ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.UniformExplicitBoundsForm

structure AuxiliaryParameterEstimates : Prop where
  generic2 : LocalizedUniversalFamily
  algebra : ForwardChainVanishingReduction
  wide : NumberFieldWittVanishingReduction
  scaledLevelSum : ForwardChainObstructionReduction
  input : FilteredQuotientBound
  chain : StageChainLocalLogBoundReduction
  modelData4 : ReductionChain5
  witt_filtration_criterion : WittFiltrationCriterion
  linear : LinearChangeOfVariables
  inverse : FormalInverseWithGrowth
  exists_bounded_coeffs_det_ne_zero : ShiftedGridVanishingCriterion
  Lemmas2 : HighDegreeCoeffAssembly
  normal : TangentSubstitutionAssembly
  chart2 : RescaledChartAssembly
  triangular : TriangularPivotFiltration
  false_of_approximation_and_cells : LayeredLineStatement
  variationPotential : StageChainFiltrationAssembly
  plain : ParametrizationFromPolynomialBounds
  kinds : LocalExponentSelection
  localSystem : BasisReductionFromIntegralScaling
  decomposition : TriangularFactorization
  exists_routing : StageChainConstructionAssembly
  small : SmallParameterEstimate
  step : HeightIterationStep
  construction : TowerHeightBound

theorem side_bound_of_proofs (s : AuxiliaryParameterEstimates) : SmallTangentRelationExists := by
  have leaf : ∀ {P}, holdsAfterForwardStep P → P (importedProjectiveLevelBound 0 1) := fun h => h 0 _ _ (forward_step_projective_level_of_lt (i := 0) growth_properties_hold3)
  have clear := WittConstruction.clearing_of_quantitative_inputs witt_polynomial_inputs_hold
  have span := PeriodRepresentation.weighted_span_laws
  have den := IntegralScaling.integral_scaling_of_ideal_bound small_ideal_element_of_approximation
  have lin := s.linear s.witt_filtration_criterion
  exact s.small heightScale_properties_hold growth_properties_hold3 span (s.modelData4 weighted_chart_count_bound_holds newton_lift_polynomial_statement_holds)
    (s.variationPotential span lin (s.Lemmas2 span lin s.exists_bounded_coeffs_det_ne_zero) (s.normal span s.witt_filtration_criterion lin s.inverse)
      (s.chart2 span s.witt_filtration_criterion lin) s.triangular _ (s.false_of_approximation_and_cells span growth_properties_hold3 fun a =>
        elimination_reduction clear PolynomialElimination.elim a _ _ (forward_step_projective_level_of_lt (i := 0) growth_properties_hold3)))
    (s.plain polynomial_bound_properties2)
    (s.exists_routing growth_properties_hold3 polynomial_bound_properties2 den (leaf ArithmeticBoundInputs.quotient_height_bound_of_forward_step) One.leading_minor_pivot_bounds
      (s.kinds (ramified_uniformizer_reduction fractional_ideal_approximation) (archimedean_bound_holds small_ideal_element_of_approximation))
          (s.localSystem den) s.decomposition)
    (s.chain heightScale_properties_hold growth_properties_hold3 den polynomial_bound_properties2 (leaf assemble_polynomial_growth_bound.2.2)
        (leaf ArithmeticBoundInputs.period_cover_bound_after_forward_step)
      (leaf ArithmeticBoundInputs.quotient_height_bound_of_forward_step) (s.input span clear)
      (s.scaledLevelSum heightScale_properties_hold growth_properties_hold3 (large_norm_translate_holds fractional_ideal_approximation)
          (leaf ArithmeticBoundInputs.specialization_height_bound_step)
        (s.wide heightScale_properties_hold growth_properties_hold3 (leaf (factor_exponent_growth_estimate explicit_prime_selection_bound_holds)))
        (s.algebra witt_polynomial_inputs_hold span (s.generic2 span))))

theorem relative_fixed_degree_abc_of_proofs (s : AuxiliaryParameterEstimates) : sourceAbcRelativeFixedDegree :=
  have fibre := RelativeHeightBounds.point_model_ingredients_of_growth_properties growth_properties_hold3
  s.construction heightScale_properties_hold growth_properties_hold3 (cut_step_of_universal_polynomial QuantitativeMatrixDescent.cut2)
    (fun d => zero_dimensional_height_bound d _ _ (forward_step_projective_level_of_lt (i := 2) growth_properties_hold3) (of_forward_step_at_succ_level fibre d fibre.root 1)
      (regular_system_elimination_at_level_add_two fibre d 0))
    charpoly_height_estimate (s.step heightScale_properties_hold growth_properties_hold3 tangent_vectors_of_regular_system
      (fun d => tangent_relation power_series_lifting d _ _ (forward_step_projective_level_of_lt (i := 2) growth_properties_hold3)
          (of_forward_step_at_succ_level fibre d fibre.height 1)
        (regular_system_elimination_at_level_add_two fibre d 0))
      tangent_dimension_estimate charpoly_height_estimate
      (assemble_local_arithmetic ⟨congruence2, conjugate_root_factorization, local_log_factor_bound, exists_log_factor_minor, place_restriction_formulas,
          ramification_discriminant_bound, complementary_height_bound,
        ScaledLevelEstimates.assemble_row_estimate, ScaledLevelEstimates.assemble_minor_and_row_bounds, bounded_integral_symbols⟩) (side_bound_of_proofs s))

end ArithmeticCore.FixedDegree2
