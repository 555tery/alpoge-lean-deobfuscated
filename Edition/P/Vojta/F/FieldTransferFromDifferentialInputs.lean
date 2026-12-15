/- Reading edition
Combines differential model identities, polynomial relations with nonzero partial
derivatives, denominator clearing and bounded model constructions to establish the field
transfer step.
-/

module
public import P.Vojta.F.FiniteExtensionOverFrameParameters
public import P.Vojta.I.IntegralGeneratorForFiniteExtensions
public import P.Vojta.I.IndependentVariableRelationTransfer
public import P.Vojta.M.MonicRootRelationTransfer
public import P.Vojta.M.ModelIdentitySpecialization
public import P.Vojta.A.AlgebraicRelationWithNonzeroPartial
public import P.Vojta.C.ClearingPolynomialAndPartialDenominators
public import P.Vojta.N.NonsingularColumnExchange
public import P.Vojta.S.SingleCoordinateFrameExchange
public import P.Vojta.L.LogarithmicFrameExchangeTree
public import P.Vojta.B.BoundedModelFromDifferentialData
public import P.Vojta.F.FrameSpecializationAndDeterminantSigns

@[expose] public section

namespace ArithmeticCore.V.Derivations2

theorem field_transfer_of_differential_inputs : FieldTransferStep :=
  conclusion_of_differential_inputs finiteDimensional_adjoin_frame exists_integral_generator_and_reprs independent_relations_specialize frame_relations_specialize model_identities_of_relations
    exists_relation_with_nonzero_partial clear_polynomial_and_partial_denoms nonsingular_column_exchange frame_exchange_of_separable_relation exchange_tree_of_permutation_choice bounded_model_of_differential_model frame_specialization_of_bounded_model

end ArithmeticCore.V.Derivations2
