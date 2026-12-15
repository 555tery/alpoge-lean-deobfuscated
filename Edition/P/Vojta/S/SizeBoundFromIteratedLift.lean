/- Reading edition
Combines a list of size lemmas to show that the size property holds for any function
obtained by a threefold iterated lift of a growth function.
-/

module
public import P.Vojta.E.EffectiveHeightBoundsFromPrimeSelection
public import P.Vojta.A.AlgebraicSizeViaScaledEigenvalues
public import P.Vojta.I.IteratedArithmeticBoundsForEvaluation
public import P.Vojta.B.BoundedDependenceByPowerReduction
public import P.Vojta.T.TranscendenceBoundsByCoefficientExtraction
public import P.Vojta.R.RelativeRelationsByPartialDifferentiation
public import P.Vojta.M.MonicRootBoundsByFourierExtraction
public import P.Vojta.B.BaseFieldQuotientsViaIntegralScaling
public import P.Vojta.B.BoundedLinearSystemSolutions
public import P.Vojta.S.SpanCoordinatesViaSeparableEmbeddings
public import P.Vojta.Q.QuotientBoundsViaAlgebraicSpans
public import P.Vojta.S.SpanBoundFromAuxiliaryEstimates
public import P.Vojta.S.SimpleRootRelationsByRepeatedDerivatives
public import P.Vojta.D.DerivationSizeViaPolynomialRelations
public import P.Vojta.S.SpecialisationRelationsViaCoefficients
public import P.Vojta.P.PolynomialDependenceViaFractionFields
public import P.Vojta.R.RegularSystemRelationExtraction
public import P.Vojta.L.LiftedCoordinateSizeBounds
public import P.Vojta.E.EffectiveNoetherNormalization
public import P.Vojta.M.MonicRelationOverIndependentParameters
public import P.Vojta.I.IntegralBoundsViaAdjoinAndSubstitution
public import P.Vojta.P.PrimitiveGeneratorsBySeparatingEmbeddings
public import P.Vojta.G.GrowthIterationAndSizeBoundAssembly

@[expose] public section

namespace ArithmeticCore.V.Vojta

theorem size_holds_of_iterated_lift : SizeBoundsOfThreeJumps := fun G G' h =>
  Size2.assemble_size_bounds_of_three_lifts Size2.algebraic_arithmetic_bound_of_lift
      Size2.extended_size_bounds_of_iterated_lift Size2.uniform_power_four_mass_gap Size2.transcendence_bound_reduction
      Size2.relative_dependence_bound_of_lift Size2.monic_root_bound_of_lift
    Size2.base_quotient_bound_of_root_bound Size2.bounded_linear_solution_of_lift Size2.span_coordinate_bound_of_lift
        Size2.quot_bound_of_span_and_base_bounds Size2.grid_extension_of_vanishing Size2.finite_degree_steps_holds
        Size2.derivation_bound_of_relation_estimates Size2.specialisation_bound_of_relation
    Size2.polynomial_bound_of_lift Size2.base_homogeneous_lift_extraction Size2.coordinate_size_bounds_of_lift
        Size2.effective_noether_normalization Size2.exists_bounded_monic_relation Size2.integral_bound_of_span_and_norm
    Size2.primitive_generator_bound_of_lift G G' h

end ArithmeticCore.V.Vojta
