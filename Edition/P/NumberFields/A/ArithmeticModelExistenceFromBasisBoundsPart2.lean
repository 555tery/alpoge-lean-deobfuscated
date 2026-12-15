/- Reading edition
Combines ideal approximation and lattice reduction to construct bounded plane bases, then
uses scalar extension, density and reduction results to establish arithmetic model
existence.
-/

import P.NumberFields.R.ReducedBasisFromGramSchmidtBoundsPart2
import P.NumberFields.A.ArithmeticModelFromEquivariantExtensionPart3
import P.NumberFields.C.CommonFractionalIdealApproximationPart2
import P.NumberFields.P.PlaneBasisByDegreeAndReductionPart2
import P.NumberFields.I.IntegralBasisChangeLawExtractionPart2
import P.NumberFields.D.DegreeTheoryByPairedScalarRestrictionPart2
import P.NumberFields.A.ArithmeticModelFromWittResidueLawsPart2
import P.NumberFields.W.WittReductionKernelAndUniquenessPart2

namespace ArithmeticCore.NumberFields

theorem exists_bounded_plane_basis : BoundedPlaneBasisExistence :=
  plane_basis_from_reduction common_ideal_approximation
    (reduced_basis_of_gram_schmidt exists_projection_reduced_basis gram_schmidt_le_of_dual_minimum
        gramSchmidt_ratio_bound unitriangular_reduction_bound)

theorem arithmetic_model_exists : ArithmeticModelExistence :=
  arithmetic_model_exists_of_inputs exists_bounded_plane_basis exists_closed_power action_transports_to_power
      scalar_extension_exists exists_equivariant_scalar_extension log_norm_characterization witt_reduction_properties
    generated_extension_and_density local_multiplication_formula extend_scalar_defect_by_density
        reduction_dimension_of_scalar_defect scalar_extension_reduction_compatible reduction_bound_of_prime_bound
        arithmetic_model_of_scalar_extension integral_basis_change_laws degree_theory_of_basis_change

end ArithmeticCore.NumberFields
