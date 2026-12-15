/- Reading edition
Packages the proofs of all height transfer intermediate statements into one conjunction
for downstream use.
-/

module
public import P.Vojta.U.UnitCountMaximizingTuple
public import P.Vojta.C.CountingElementsOfBoundedAlgebraicSizePart2
public import P.Vojta.A.AlgebraicRootSizeViaRegularSystemsPart2
public import P.Vojta.M.MinimalPolynomialSizeFromBoxEstimates
public import P.Vojta.B.BoundedFactorizationOverOneGeneratorPart2
public import P.Vojta.A.AlgebraicDerivativeGrowthByDegreePart2
public import P.Vojta.R.RootSizeValuationReductionPart2
public import P.Vojta.G.GradedFamilyCoordinateExtension
public import P.Vojta.V.ValuationToAbsoluteValueTransfer
public import P.Vojta.F.FrameStatementAssembly
public import P.Vojta.C.CombinedTransferAssemblyPart2

@[expose] public section

namespace ArithmeticCore.V.Main7.HeightTransfer2

theorem height_transfer_all : AlgebraicSizeCountReduction ∧ HeightTransferFromBoxEstimates ∧ MinimalPolynomialSizeReduction ∧ AlgebraicDerivativeGrowthReduction ∧ GeneratorFactorizationReduction ∧
    TranscendentalExtensionReduction ∧ GlobalDerivationExtensionReduction ∧ AbsoluteValueTransferReduction ∧ UnitPreferredMaximizer ∧ LocalLogJacobianReduction ∧ KernelSeriesExpansionReduction :=
  ⟨alg_of_size_count_of_lift, heightTransfer_holds, minpoly_size_of_box_estimates, algebraic_derivative_growth_reduction, bounded_factorization_of_root_bound, root_size_statement_holds, transfer_statement_holds,
    valuation_to_absolute_value_reduction, exists_maximizing_tuple, frame_statement_holds, combined_statement_holds⟩

end ArithmeticCore.V.Main7.HeightTransfer2
