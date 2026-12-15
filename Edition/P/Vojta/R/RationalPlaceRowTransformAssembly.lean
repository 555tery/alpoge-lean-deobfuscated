/- Reading edition
Derives the rational embedding extension property and combines first-integral,
volume-excess, rational-place, and block-pivot packages to assemble the coordinate
row-transform bound.
-/

module
public import P.Vojta.M.MaximalMinorBlockPivot
public import P.Vojta.A.AdmissibleBlockDeterminantBounds
public import P.Vojta.I.IntegerBasisFromDualLowerBound
public import P.Vojta.L.LocallyIntegralBasisForPrimeMatrices
public import P.Vojta.A.AdelicShortVectorDichotomyProof
public import P.Vojta.S.SymplecticDecompositionOfDerivations
public import P.Vojta.R.RationalPlacesProductFormulaFacts
public import P.Vojta.A.AdmissibleLogDerivativeVolumes
public import P.Vojta.R.RationalPlaceLogSumBounds
public import P.Vojta.E.EmbeddingExtensionBySubfieldClosure
public import P.Vojta.D.DerivationLiftsAlongEmbeddings
public import P.Vojta.D.DerivationBasisVolumeTransfer
public import P.Vojta.L.LogDerivativeBracketVolumeBounds
public import P.Vojta.R.RationalRowMatrixDichotomy
public import P.Vojta.L.LogDerivativeForwardStep
public import P.Vojta.I.InvolutiveDerivationExcessInduction
public import P.Vojta.U.UltraproductFoundationsPackage

@[expose] public section

namespace ArithmeticCore.V.AbcCriteria.stages2

open ArithmeticCore.V.AbcCriteria.Assumptions2 in
theorem exists_compatible_extension2 : RationalExtensionExistence := rational_extension_reduction_holds exists_extension_preserving_asymp.2.1

open ArithmeticCore.V.AbcCriteria.Assumptions2 in
theorem rational_places_of_degree_one_gate (preliminary_hypotheses : FirstIntegralCriterion) (space : FirstIntegralHeightBound) : CoordinateRowTransformBound :=
  row_transform_of_local place_residue_properties degree_estimates (derivation_consequences_of_uniqueness LogJacobianBounds.derivation_eq_zero_of_basis).1 LogJacobianBounds.finite_dual_derivations_exist exists_extension_preserving_asymp.2.1 preliminary_hypotheses space
    place_properties exists_bounded_block_pivot volume_lemmas_from_pivot dual_lower_bound_basis_holds local_integral_basis_holds short_vector_dichotomy_holds bracket_pairing_identity symplectic_decomposition_holds
    volume_limit_of_derivation_expansion product_formula_sum rational_extension_reduction_holds derivation_frame_extension_reduction_holds volume_transfer contact_approximation_reduction_holds volume_excess_subset small_combination_or_row_transform_holds
    volume_excess_rank_reduction row_transform_bound_of_involutive

end ArithmeticCore.V.AbcCriteria.stages2
