/- Reading edition
Combines previously established auxiliary results to derive the field reduction from
tangent bases, sized frame lifts, specialisation domains and place sum estimates.
-/

module
public import P.Arithmetic.T.TangentUniquenessFromJacobian
public import P.Arithmetic.J.JacobianNonvanishingUnderSpecialization
public import P.Arithmetic.A.AlgebraicDependenceExceptionalStep
public import P.Arithmetic.S.SpecialisationExistenceStep
public import P.Arithmetic.I.ImplicitTangentFrameStep
public import P.Arithmetic.T.TangentSpecializationByUniqueness
public import P.Arithmetic.T.TangentMinorsOverGeneratedFields
public import P.Arithmetic.D.DerivationFrameHeightStep
public import P.Arithmetic.F.ForwardStepAssembly

@[expose] public section

namespace ArithmeticCore.V.Vojta.Field
open ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep

theorem place_specialization_step : FieldReductionOfFrameEstimates :=
  forward_step_of_components tangent_uniqueness jacobian_ne_zero_of_specialization exceptional_of_algebraic_dependence
      exists_specialisation_of_finset tangent_frame_size_bounds tangent_specialization_of_uniqueness
      tangent_minors_over_generated_field
    bounded_relation_of_small_constants

end ArithmeticCore.V.Vojta.Field
