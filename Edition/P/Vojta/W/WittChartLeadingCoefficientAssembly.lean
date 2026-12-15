/- Reading edition
Combines implicit Witt approximation, translation invariance, support weight bounds, and
triangular substitution formulas to obtain a chart representation of leading coefficients.
-/

module
public import P.Vojta.B.BaseGrowthIterationEstimates
public import P.Vojta.D.DoubleExponentialChartRowTail
public import P.Vojta.W.WeightedCountingFromChartTails
public import P.Vojta.P.PolynomialWittNewtonSolutions
public import P.Vojta.A.AuxiliaryExistenceFromNewtonReduction
public import P.Vojta.W.WeightedWittPerturbationInitialForms
public import P.Vojta.W.WittWeightIdealTaylorEstimates
public import P.Vojta.W.WeightedWittImplicitLifting
public import P.Vojta.G.GenericLiftingFromRegularWittLifting
public import P.Vojta.W.WittInitialFormTranslationInvariancePart2
public import P.Vojta.W.WittPerturbationNormalDegree
public import P.Vojta.T.TriangularWittLeadingCoefficients
public import P.Vojta.W.WittPerturbationCoefficientBounds
public import P.Vojta.N.NormalizedWittChartTensorBound
public import P.Arithmetic.A.AuxiliaryPolynomialAssembly
public import P.Arithmetic.C.ChartWeightSeriesNormalization
public import P.Arithmetic.C.ChartRowWeightUpperTail
public import P.Arithmetic.C.ChartRowWeightLowerTail
public import P.Arithmetic.W.WeightedWittPowerSubstitution
public import P.Arithmetic.T.TruncatedWittUnitNormalization
public import P.Arithmetic.W.WeightedHomogenizationIdentity
public import P.Arithmetic.Z.ZeroExponentWittReduction
public import P.Arithmetic.C.CoprimeWittExponentReduction
public import P.Arithmetic.H.HomogenizedUnitShiftReduction

@[expose] public section

namespace ArithmeticCore.V.FourPointHypotheses

theorem growth_properties_hold3 : GrowthIterationProperties := growth_properties

theorem chart_row_lower_tail_bound_holds : ChartRowLowerTailBound := chart_row_lower_tail_bound

theorem weighted_chart_count_bound_holds : WeightedChartCountBound :=
  counting_from_chart_weight_tails
    (fun p _ => ArithmeticCore.UniformSelection.AuxVar.chart_tail_bounds_of_components p
        (ArithmeticCore.UniformSelection.AuxVar.chart_weight_normalization p)
      (ArithmeticCore.UniformSelection.AuxVar.chart_weight_upper_tail_bound p)
          (ArithmeticCore.UniformSelection.AuxVar.chart_weight_lower_tail_bound2 p))
    chart_row_lower_tail_bound_holds

theorem newton_lift_polynomial_statement_holds : NewtonLiftPolynomialsExist := bounded_witt_jacobian_inversion

theorem exists_weighted_witt_auxiliary : WeightedWittAuxiliaryExists :=
  newton_reduction_of_chart_inputs
    (fun p _ K _ _ => ⟨ArithmeticCore.UniformSelection.AuxVar.chartPolynomial p K,
      ArithmeticCore.UniformSelection.Approximation3.approximation_field_condition p K
          ArithmeticCore.UniformSelection.Approximation3.weighted_homogenization,
      ArithmeticCore.UniformSelection.Approximation3.approximation_over_prime_characteristic p K
          (ArithmeticCore.UniformSelection.Approximation3.truncated_witt_normalization p)
          ArithmeticCore.UniformSelection.Approximation3.weighted_homogenization,
      ArithmeticCore.UniformSelection.Approximation3.prime_characteristic_approximation_property p K
          (ArithmeticCore.UniformSelection.Approximation3.truncated_witt_normalization p)
          ArithmeticCore.UniformSelection.Approximation3.weighted_homogenization⟩)
    weighted_chart_count_bound_holds newton_lift_polynomial_statement_holds

theorem leading_component_pullback_holds : LeadingComponentPullback := perturbation_initial_form_formula

theorem weighted_perturbation_chain_rule : PerturbationStabilityStatement := weighted_perturbation_chain_rule2

theorem witt_approximation_holds : WittApproximation := regular_lifting_from_chain_rule weighted_perturbation_chain_rule

theorem generic_witt_approximation_holds : GenericWittApproximation := generic_lifting_from_regular witt_approximation_holds

theorem translation_invariance : BaseChangeCompatibility3 :=
    translation_invariance_from_perturbations weighted_perturbation_chain_rule leading_component_pullback_holds

theorem normal_degree_bound_holds : NormalDegreeLowerBound :=
    normal_degree_bound_of_witt_approximation weighted_perturbation_chain_rule leading_component_pullback_holds
    witt_approximation_holds

theorem triangular : Basic2 := triangular_derivative_family_holds

theorem scaled_component_representation_holds : ScaledComponentRepresentation :=
    coefficient_formula_from_perturbations weighted_perturbation_chain_rule leading_component_pullback_holds

theorem adapted_rescaling_representation_holds : AdaptedRescalingRepresentation :=
  adapted_rescaling_of_leading_form_bounds translation_invariance normal_degree_bound_holds triangular
      scaled_component_representation_holds

end ArithmeticCore.V.FourPointHypotheses
