/- Reading edition
Packages minimal polynomial bounds, tower lifts, place sum comparisons, tangent estimates
and period height reductions into a single collection of auxiliary estimates.
-/

module
public import P.Vojta.H.HeightsOfMinimalPolynomialCoefficients
public import P.Vojta.G.GrowthFunctionAndSpecializationLemmasPart2
public import P.Vojta.A.AlgebraicSizeTransferAndLinearSystemsPart2
public import P.Vojta.D.DifferentialExtensionRowTransfer
public import P.Vojta.K.KernelExpansionPlaceLogBound
public import P.Vojta.C.CutoffReductionFromHeightEstimates
public import P.Vojta.L.LargeTangentScoreExceptionalityPart2
public import P.Vojta.L.LiftedTangentHeightEstimates
public import P.Vojta.T.TangentExtensionByQuotientEquations
public import P.Vojta.U.UnitEquationHeightViaTangentMinors
public import P.Vojta.A.AdmissiblePairPlaceSumFromTangentsPart2
public import P.Vojta.P.PairHeightBoundAssembly
public import P.Vojta.C.CompatibleDerivationBasisReduction

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.AuxiliaryParameterBounds
open ArithmeticCore.V.Main7.Compatibility

structure AuxiliaryParameterEstimates : Prop where
  minpoly : MinpolyCoefficientHeightBound
  expTower : SimpleRootTowerLiftReduction
  residue2 : TowerPlaceSumComparisonReduction
  pole : RationalRowTransformReduction
  sum : KernelSeriesPlaceSumReduction
  atlas4 : CutoffBoundOfGrowth
  exceptional3 : TangentExceptionalnessOfCutoff
  frames : TangentSumOfExceptionalness
  quot : RationalTangentSumOfTangentSum
  pairing_radical_bound : TupleHeightOfRationalTangentSum
  field : PairPlaceSumOfTangentSum
  hStepInput8 : PeriodHeightOfPairPlaceSum
  periodBounds_simplify : PeriodHeightOfAdmissibleCase

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  minpoly := minpoly_coefficient_height_bound
  expTower := compatibility_statement_holds
  residue2 := size_comparison_of_derivation_extension
  pole := row_transfer_of_two_stage_lift
  sum := place_log_bound_of_kernel_expansions
  atlas4 := cutoff_reduction_holds
  exceptional3 := exceptional_of_large_tangent_score_holds
  frames := tangent_height_bound_of_estimates
  quot := quotient_tangent_bound_of_lift
  pairing_radical_bound := nonexceptional_height_bound_holds
  field := pair_place_sum_of_tangent_sum
  hStepInput8 := pair_height_bound_holds
  periodBounds_simplify := bound_of_compatible_derivation_basis

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.AuxiliaryParameterBounds
