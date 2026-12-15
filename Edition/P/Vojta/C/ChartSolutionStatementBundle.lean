/- Reading edition
Collects the proofs of all intermediate statements, from pivot normalization through
volume excess rank reduction, and packages them into a single conjunction certifying the
whole chain.
-/

module
public import P.Vojta.E.ExplicitIntermediateStatements
public import P.Vojta.P.PivotNormalizationProof
public import P.Vojta.D.DeterminantBoundsFromPivot
public import P.Vojta.P.ProductFormulaLogSumBound
public import P.Vojta.B.BoundedDerivationBasicFacts
public import P.Vojta.D.DerivationLocalVolumeFacts
public import P.Vojta.D.DerivationLiftToExtension
public import P.Vojta.L.LiftingDerivationsAcrossFieldExtensions
public import P.Vojta.S.SizeControlForDerivationCombinations
public import P.Vojta.B.BracketVolumeDropEstimate
public import P.Vojta.R.RationalHeightOfCombination
public import P.Vojta.C.CoordinateCandidateRepresentation
public import P.Vojta.V.VolumeExcessSubsetFromIdentity
public import P.Vojta.R.RationalPlaceRowTransformDichotomy
public import P.Vojta.V.VolumeExcessRankReductionAssembly

@[expose] public section

namespace ArithmeticCore.V.Main7.stages2.IsChartSolution

theorem pivot_normalization : PivotNormalizationStatement := pivot_normalization_holds

theorem determinant_bounds : DeterminantBoundsStatement := determinant_bounds_holds

theorem product_formula_sum : LimitInequalityStep := product_formula_sum_holds

theorem bounded_derivation_facts : BoundedDerivationStatement := bounded_derivation_facts_holds

theorem local_volume_facts : LocalVolumeStatement := local_volume_statement_holds

theorem derivation_frame_extension_reduction_holds : DerivationFrameExtensionReduction := derivation_extension_holds

theorem volume_transfer : ExtensionMonotoneStep := derivation_extension_bounds

theorem bracket_basis_existence : BracketBasisStatement := derivation_combination_bounds

theorem contact_approximation_reduction_holds : ContactApproximationReduction := bracket_volume_drop_holds

theorem height_combination : HeightCombinationStatement := height_combination_holds

theorem represents_few_optimal : ExistsRepresentingFamily := represents_few_optimal_holds

theorem volume_excess_subset : SubsetBoundFromExtension := volume_excess_subset_holds

theorem small_combination_or_row_transform_holds : SmallCombinationOrRowTransformReduction := small_combination_or_row_transform

theorem volume_excess_rank_reduction : RankReductionStep := volume_excess_rank_reduction_holds

theorem all : PivotNormalizationStatement ∧
    DeterminantBoundsStatement ∧
    LimitInequalityStep ∧
    BoundedDerivationStatement ∧
    LocalVolumeStatement ∧
    DerivationFrameExtensionReduction ∧
    ExtensionMonotoneStep ∧
    BracketBasisStatement ∧
    ContactApproximationReduction ∧
    HeightCombinationStatement ∧
    ExistsRepresentingFamily ∧
    SubsetBoundFromExtension ∧
    SmallCombinationOrRowTransformReduction ∧
    RankReductionStep :=
  ⟨pivot_normalization_holds,
    determinant_bounds_holds,
    product_formula_sum_holds,
    bounded_derivation_facts_holds,
    local_volume_statement_holds,
    derivation_extension_holds,
    derivation_extension_bounds,
    derivation_combination_bounds,
    bracket_volume_drop_holds,
    height_combination_holds,
    represents_few_optimal_holds,
    volume_excess_subset_holds,
    small_combination_or_row_transform,
    volume_excess_rank_reduction_holds⟩

end ArithmeticCore.V.Main7.stages2.IsChartSolution
