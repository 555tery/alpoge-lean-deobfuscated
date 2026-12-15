/- Reading edition
Combines Witt residue kernel and uniqueness assumptions with house bounds, scalar
extension and reduction results to construct an arithmetic model with degree data.
-/

import P.NumberFields.C.CompatibleFrobeniusConeReductions
import P.NumberFields.F.FinitePowersOfClosedMeasuredLattices
import P.NumberFields.P.PowerActionTransport
import P.NumberFields.R.RestrictionOfScalarsConstruction
import P.NumberFields.S.ScalarExtensionToEquivariantModel
import P.NumberFields.G.GeneratedSubobjectsUnderExtension
import P.NumberFields.L.LogNormCharacterizationByHouseBounds
import P.NumberFields.G.GeneratedScalarLocalDefectFormula
import P.NumberFields.S.ScalarDefectExtensionByDensity
import P.NumberFields.R.ReductionDimensionViaFrobeniusMatrices
import P.NumberFields.R.ReductionCompatibilityOfScalarExtension
import P.NumberFields.R.ReductionDefectViaCharacterImages
import P.NumberFields.A.ArithmeticModelFromScalarExtension
import P.NumberFields.D.DegreeTheoryUnderRestriction
import P.NumberFields.I.IntegralBasisHouseBounds

namespace ArithmeticCore.NumberFields

theorem model_with_degree_of_witt_residue (prime : WittResidueKernelAndUniqueness) : ArithmeticModelWithDegreeExistence :=
  arithmetic_model_with_degree_exists number_field_house_bound exists_closed_power action_transports_to_power
      scalar_extension_exists exists_equivariant_scalar_extension log_norm_characterization prime
    generated_extension_and_density local_multiplication_formula extend_scalar_defect_by_density
        reduction_dimension_of_scalar_defect scalar_extension_reduction_compatible reduction_bound_of_prime_bound
        arithmetic_model_of_scalar_extension2 degree_theory_exists

end ArithmeticCore.NumberFields
