/- Reading edition
Combines the established arithmetic ingredients to prove the relative height inequality
with parameterized constants and extracts its explicit version.
-/

import P.Arithmetic.R.RelativeHeightInequalityAssemblyPart2
import P.Arithmetic.I.ImportedFactorAndExponentGrowth
import P.Arithmetic.P.PolynomialAbsorptionInGrowthSteps
import P.Arithmetic.G.GrowthStepsAndScaledDenominatorBounds
import P.Arithmetic.N.NestedPowerBoundsForAuxiliaryParameters
import P.Arithmetic.L.LocalExponentChoicesAndModelBounds
import P.Arithmetic.N.NineIterateGrowthEstimate
import P.Arithmetic.I.ImportedModelGrowthAndHeightBounds
import P.Arithmetic.A.ArithmeticModelChoice
import P.Arithmetic.C.ConjugateFactorizationAndLocalLogBounds
import P.Arithmetic.D.DualNumberMinorsAndPlaceRestriction
import P.Arithmetic.D.DifferentBoundsAndIntegralPolynomialSymbols
import P.Arithmetic.J.JacobianLiftingAndHeightEstimates
import P.Arithmetic.U.UniversalPolynomialDerivativeBounds
import P.Arithmetic.Z.ZeroDimensionalSystemHeightBounds
import P.Arithmetic.L.LaurentSpecializationAndTangentRelations
import P.Arithmetic.T.TangentDimensionEstimate
import P.Arithmetic.I.IteratedProjectiveLevelBounds

namespace ArithmeticCore.UniformExplicitBoundsForm

theorem general_statement : (∀ r n, sourceRelativeAt r n (descentHeightConstant r n) (descentLevelConstant r n)) ∧ ExplicitRelativeHeightInequality :=
  assemble_relative_height_inequalities
    ⟨factor_exponent_growth_estimate, assemble_polynomial_growth_bound, growth_step_norm_estimate, auxiliary_bound_of_polynomial_growth, denominator_product_bound, ScaledLevelEstimates.scaled_level_estimate,
        addition_law_bound_of_growth_lift,
      imported_model_estimates⟩
    ⟨arithmetic_model_choice, assemble_arithmetic_model, arithmetic_model_gate, bound_of_arithmetic_model_gate⟩
    ⟨congruence2, conjugate_root_factorization, local_log_factor_bound, exists_log_factor_minor, place_restriction_formulas, ramification_discriminant_bound,
        complementary_height_bound,
      ScaledLevelEstimates.assemble_row_estimate, ScaledLevelEstimates.assemble_minor_and_row_bounds, bounded_integral_symbols⟩
    ⟨tangent_vectors_of_regular_system, power_series_lifting, cut_step_of_universal_polynomial, zero_dimensional_height_bound, tangent_relation, tangent_dimension_estimate,
        charpoly_height_estimate, height_witness_bound_mono,
      height_estimate_of_lifting_data, height_bound_of_system_descent, explicit_projective_level_bound⟩

theorem sharpAllDegreesInput : ExplicitRelativeHeightInequality := general_statement.2

end ArithmeticCore.UniformExplicitBoundsForm
