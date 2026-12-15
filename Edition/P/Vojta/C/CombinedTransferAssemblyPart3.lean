/- Reading edition
Obtains a transfer statement by directly applying a combining lemma to several previously
established component results.
-/

module
public import P.Arithmetic.A.AdjugateLogarithmicDerivation
public import P.Arithmetic.L.LogJacobianAlgebraicClosureTransfer
public import P.Arithmetic.L.LogJacobianDeterminantSize
public import P.Arithmetic.L.LogJacobianMaximizingTuplePart3
public import P.Arithmetic.L.LogJacobianAbsoluteValueTransfer
public import P.Arithmetic.K.KernelSeriesReductionAssemblyPart3

@[expose] public section

namespace ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.LogJacobianRatios

theorem combined_statement_holds : KernelSeriesExpansionReduction :=
  kernel_series_reduction_of_ratios ratio_bound_of_derivative_growth ratio_bound_lift_to_alg_closure log_jacobian_size_of_box_estimates ratio_bounds_of_unit_maximizer ratio_transfer_of_valuation_bounds

end ArithmeticCore.V.Main7.HeightTransfer2
