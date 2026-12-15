/- Reading edition
Combines ideal approximation and basis reduction estimates to construct a bounded plane
basis, then uses scalar extension and Witt reduction to obtain an arithmetic model.
-/

import P.NumberFields.B.BasisReductionAndArithmeticDegreeLaws
import P.NumberFields.A.ArithmeticModelFromEquivariantExtension
import P.NumberFields.P.PlaneBasisReductionByFieldDegree
import P.NumberFields.C.ConeReductionsAndClosedPowers
import P.NumberFields.D.DimensionTheoryScalarExtension
import P.NumberFields.E.EquivariantScalarExtensionAndReduction
import P.NumberFields.S.ScalarExtensionDensityAndLogNorm
import P.NumberFields.S.ScalarDefectDensityAndReduction
import P.NumberFields.S.ScalarExtensionReductionCompatibility
import P.NumberFields.R.RestrictionOfScalarsTransport
import P.NumberFields.M.MatrixExpansionAndIntegralCoordinates
import P.NumberFields.F.FractionalIdealLatticeApproximation
import P.NumberFields.W.WittReductionAndSimpleRootLifting

namespace ArithmeticCore.NumberFields

theorem exists_bounded_plane_basis : BoundedPlaneBasisExistence :=
  plane_basis_from_reduction common_ideal_approximation
    (reduced_basis_of_gram_schmidt exists_projection_reduced_basis gram_schmidt_le_of_dual_minimum
        gramSchmidt_ratio_bound unitriangular_reduction_bound)

theorem arithmetic_model_exists : ArithmeticModelExistence :=
  arithmetic_model_exists_of_inputs exists_bounded_plane_basis exists_closed_power action_transports_to_power
      scalar_extension_exists exists_equivariant_scalar_extension
      log_norm_characterization witt_reduction_properties
    generated_extension_and_density local_multiplication_formula extend_scalar_defect_by_density
        reduction_dimension_of_scalar_defect scalar_extension_reduction_compatible reduction_bound_of_prime_bound
        arithmetic_model_of_scalar_extension
        integral_basis_change_laws degree_theory_of_basis_change

end ArithmeticCore.NumberFields
