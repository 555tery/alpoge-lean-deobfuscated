/- Reading edition
Combines the individual effective algebraic size lemmas to establish the full twelve-part
size-estimate bundle for any growth function satisfying the three-step lift condition.
-/

module
public import P.Vojta.E.EffectiveHeightBoundsFromPrimeSelection
public import P.Vojta.A.AlgebraicArithmeticBoundAssembly
public import P.Vojta.I.IteratedAlgebraicSizeEstimates
public import P.Vojta.C.CommonDenominatorPowerRelations
public import P.Vojta.D.DependenceBoundsFromIndependentSubfamilies
public import P.Vojta.R.RelativeDependenceByDegreeDescent
public import P.Vojta.M.MonicRootBoundsByFourierInversion
public import P.Vojta.B.BaseQuotientBoundsFromMonicRoots
public import P.Vojta.B.BoundedLinearSolutionsByMaximalMinors
public import P.Vojta.S.SpanBoundsViaEmbeddingIndependence
public import P.Vojta.Q.QuotientBoundsFromMonomialSpans
public import P.Vojta.S.SpanBoundsByCoefficientComparison
public import P.Vojta.S.SpecializedPolynomialDerivativeSteps
public import P.Vojta.D.DerivationBoundsFromPolynomialRelations
public import P.Vojta.S.SpecializationBoundsFromRelations
public import P.Vojta.P.PolynomialBoundsViaRationalFunctionFields
public import P.Vojta.H.HomogeneousLiftExtractionAssembly
public import P.Vojta.C.CoordinateBoundsFromPolynomialEstimates
public import P.Vojta.E.EffectiveNormalizationByLinearProjection
public import P.Vojta.I.IntegralElementMonicRelationReduction
public import P.Vojta.I.IntegralRelationsFromBoundedSpans
public import P.Vojta.P.PrimitiveGeneratorViaExtensionDegree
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
