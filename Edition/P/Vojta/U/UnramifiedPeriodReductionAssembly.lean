/- Reading edition
Combines root derivative power sums, cleared representations, weighted root traces, and
auxiliary chart representation and lifting to establish the unramified reduction.
-/

module
public import P.Vojta.P.PeriodRepresentationDenominatorClearing
public import P.Vojta.C.ClearingTeichmullerInverseWeights
public import P.Vojta.S.ScaledReciprocalRootHasseExpansions
public import P.Vojta.B.BoundedAuxiliaryChartRepresentations
public import P.Vojta.T.TrivialChartGenericPointDescent
public import P.Vojta.A.AuxiliaryChartArithmeticLifting
public import P.Vojta.R.RootPowerFiltrationAndSummation
public import P.Vojta.S.SimpleWittRootWeightBounds
public import P.Vojta.E.EvaluatedWittFiltrationLaws
public import P.Vojta.W.WeightedWittRootTraceReduction
public import P.Vojta.R.RootDerivativePowerSumPolynomials
public import P.Vojta.D.DistinctResidueWittPolynomialSplitting

@[expose] public section

namespace ArithmeticCore.V.PeriodRepresentation

theorem period_representation_bounds : MainTheorem :=
  unramified_reduction_of_components exists_root_derivative_power_sum exists_cleared_representation
    (auxiliary_chart_representation weighted_span_laws (weighted_root_trace_reduction weighted_span_laws simple_root_weight clearInverseWeight_holds root_sum_mem_evaluatedFiltration) periodRepresentation_holds witt_splitting_of_separable_reduction coord_dual_of_trivial_polynomial)
    auxiliary_chart_lifting

end ArithmeticCore.V.PeriodRepresentation
