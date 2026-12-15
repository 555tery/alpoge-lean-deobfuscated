/- Reading edition
Combines ultraproduct existence, evaluation preservation, field descent, bounded-height
subring, and transcendence lemmas into a bundled triple of arithmetic foundation
statements.
-/

module
public import P.Vojta.A.AssembledLogJacobianBounds
public import P.Vojta.N.NumberFieldHeightArithmetic
public import P.Vojta.U.UltraproductEvaluationHomomorphism
public import P.Vojta.B.BoundedHeightUltraproductConstruction
public import P.Vojta.S.SmallHeightSubfieldClosure
public import P.Vojta.U.UltraproductSpecializationPoints
public import P.Vojta.P.PolynomialSupportAndGenericEvaluation
public import P.Vojta.F.FinitelyGeneratedExtensionBasis
public import P.Vojta.F.FinitelyGeneratedTranscendenceDescent
public import P.Vojta.D.DerivationExpansionFromUniqueness
public import P.Vojta.D.DualCoordinateDerivationFamilies
public import P.Vojta.R.RationalFinitePlacesAndPadicNorms
public import P.Vojta.R.RationalFinitePlaceSumReindexing
public import P.Vojta.L.LogJacobianMapAndFoundationsAssembly

@[expose] public section

namespace ArithmeticCore.V.AbcCriteria.Assumptions2

theorem exists_extension_preserving_asymp : BoundedUltraproductExists ∧ ScaledEmbeddingsExist ∧ JacobianDefectAsymptoticsStep :=
  assemble_arithmetic_foundations LogJacobianBounds.finite_dual_derivations_exist LogJacobianBounds.derivation_eq_zero_of_basis degree_estimates place_residue_properties exists_fg_subfield_with_basis exists_fg_transcendence_descent rational_finite_place_prime_equivalence
    exists_bounded_height_ultraproduct exists_sublinear_height_subfield exists_ultraproduct_points ultraproduct_poly_transfer_of_eval derivation_consequences_of_uniqueness scaled_embedding_foundations place_sum_of_prime_equivalence
    ultraproduct_foundation_of_frames

end ArithmeticCore.V.AbcCriteria.Assumptions2
