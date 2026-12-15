/- Reading edition
Combines integral generator estimates, bounded coordinate and norm polynomials, Witt root
lifting and vanishing transfer to establish the explicit number field reduction.
-/

module
public import P.Arithmetic.N.NumberFieldVanishingAssembly
public import P.Arithmetic.I.IntegerCoordinateReductionEstimates
public import P.Arithmetic.W.WittMatrixSubstitutionFrobenius
public import P.Arithmetic.E.ExactWeightsUnderWittMatrixSubstitution
public import P.Arithmetic.E.EvaluationOfWittMatrixSubstitution
public import P.Arithmetic.U.UniformWittWeightShift
public import P.Arithmetic.W.WittRelationSpaceSubstitution
public import P.Arithmetic.P.PowerBasisCoordinateHeightBounds
public import P.Arithmetic.W.WittAdicCompletenessAndRootLifting
public import P.Arithmetic.B.BoundedMonicModelOfIntegralGenerator
public import P.Arithmetic.B.BoundedIntegralNormPolynomial
public import P.Arithmetic.W.WittNormPolynomialFactorization
public import P.Arithmetic.N.NullSubmoduleMapTransfer
public import P.Arithmetic.S.SmallIntegralPrimitiveGenerator
public import P.Arithmetic.W.WittCoordinateRelationEvaluation
public import P.Arithmetic.P.PrimitiveElementConstantBounds
public import P.Arithmetic.W.WittVanishingTransferToNumberFields
public import P.Arithmetic.B.BoundedBezoutDenominator
public import P.Arithmetic.I.IntegerCoordinatePolynomialBounds
public import P.Arithmetic.W.WittEmbeddingsFromSimpleRoots

@[expose] public section

noncomputable section
namespace ArithmeticCore

theorem number_field_vanishing_reduction :
    numberFieldVanishingReduction importedBlockSize :=
  vanishing_reduction_of_auxiliary_inputs (primitive_element_data_of_auxiliary) (exists_generator_of_finrank_eq)
      (exists_bounded_monic_model) (bounded_denominator) (power_basis_coordinate_height_bound)
      (exists_bounded_norm_polynomial2) (arithmetic_reduction2) (witt_embeddings_of_simple_root_lifts)
      (exists_witt_lift_of_simple_root2) (integer_coordinate_conditions) (number_field_vanishing_of_integer)
      (witt_subst_monomial_mem_exact_weight) (eval_comp_witt_matrix_subst2) (witt_matrix_subst_frobenius_lift_X)
      (map_null_le_of_compatible2) (weight_at_most_shift_of_inf) (relation_space_map_le_of_witt_subst
      witt_subst_monomial_mem_exact_weight eval_comp_witt_matrix_subst2) (witt_coordinate_relation_eval)
      (norm_polynomial_eq_prod_linear_forms)

end ArithmeticCore
