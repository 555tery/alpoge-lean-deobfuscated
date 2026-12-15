/- Reading edition
Assembles the previously proved component lemmas to obtain the auxiliary polynomial
construction, its congruence expansion and the final weighted auxiliary polynomial
existence statement.
-/

module
public import P.Roth.S.SquarefreeReductionBadPrimes
public import P.Roth.W.WeightProductDividesFormDegree
public import P.Roth.C.CoprimeDirectionalDerivativePair
public import P.Roth.W.WronskianDegreeInequality
public import P.Roth.C.CertificateWeightUnderWittSubstitution
public import P.Roth.W.WittEvaluationOfConstants
public import P.Roth.A.AuxiliaryPolynomialDimensionConstruction
public import P.Roth.W.WeightedLinearSubstitutionExpansion
public import P.Roth.W.WeightedAuxiliaryPolynomialAssembly
public import P.Roth.D.DirectionalAuxiliaryAdmissibility
public import P.Roth.P.PencilPolynomialAdmissibility
public import P.Roth.E.ExactWeightDecomposition
public import P.Roth.E.ExpansionCoefficientDivisibility
public import P.Roth.D.DivisibleExpansionScaling
public import P.Roth.T.TwistedDerivativeDivisibleExpansion
public import P.Roth.D.DivisibleExpansionDirectionIndependence
public import P.Roth.E.ExactExpansionOrderNonvanishing
public import P.Roth.A.AdmissibleZeroOrderExpansion
public import P.Roth.A.AuxiliaryPolynomialAssembly
public import P.Roth.B.BoundedWittCertificateExpansion
public import P.Roth.T.TwistedDerivativeBasicProperties
public import P.Roth.T.TwistedDerivativeFrobeniusFormulas
public import P.Roth.P.PrimeIterateOfTwistedDerivative
public import P.Roth.W.WeightedLatticePointCount
public import P.Roth.W.WeightedEulerIdentityLowering
public import P.Roth.A.AuxiliaryParameterChoice
public import P.Roth.L.LinearConditionsForPowerDivisibility
public import P.Roth.M.MixedPowerIdealExpansion
public import P.Roth.P.PointBinomialCoprimality
public import P.Roth.W.WeightedHomogeneousIdealThreshold
public import P.Roth.W.WittLowestCoefficientReduction
public import P.Roth.S.SecondWittCoordinateFormula
public import P.Roth.T.TwistedWronskianWeightBound
public import P.Roth.T.TwistedWronskianNonvanishing
public import P.Roth.T.TwistedWronskianDivisibility
public import P.Roth.W.WeightedMultiplicitySumBound

@[expose] public section

namespace ArithmeticCore.Roth2.MonicPolynomialData

theorem auxiliary_polynomial_exists2 : NonvanishingAuxiliaryExistence :=
  auxiliary_polynomial_of_components weight_product_dvd_degree (auxiliary_parameters_exist lattice_point_count_lower_bound)
      (exists_divisible_auxiliary_polynomial exists_linear_divisibility_test exists_weighted_linear_expansion
      expansion_coeffs_divisible)
    (wronskian_degree_inequality (twisted_wronskian_det_ne_zero twisted_derivative_prime_iterate twisted_derivative_properties)
        (wronskian_divisible_by_power (divisible_expansion_twisted_derivative twisted_derivative_properties)
        twisted_derivative_properties) (twisted_wronskian_weight_bound twisted_derivative_properties)
        weighted_multiplicity_sum_le)
    divisible_expansion_zero_of_admissible (divisible_expansion_twisted_derivative twisted_derivative_properties)
        divisible_expansion_C_mul_pow
    (eval_ne_zero_of_exact_expansion_order witt_eval_const (lowered_euler_identity witt_constant_coeff_eq_lowest_reduction
        (second_witt_coordinate_formula witt_constant_coeff_eq_lowest_reduction)) witt_constant_coeff_eq_lowest_reduction
        twisted_derivative_properties twisted_derivative_formulas (divisible_expansion_twisted_derivative
        twisted_derivative_properties))
    twisted_derivative_properties (directional_auxiliary_is_admissible twisted_derivative_formulas)
        (pencil_polynomial_admissible twisted_derivative_formulas) point_binomial_rel_prime witt_eval_const
        witt_constant_coeff_eq_lowest_reduction

theorem auxiliary_congruence_expansion : BoundedWittCertificateExpansion :=
  bounded_witt_certificate_expansion weight_product_dvd_degree exists_weighted_linear_expansion
      expansion_coeffs_divisible splitPowerCoordinates variable_power_bezout_identity
      (exists_coprime_directional_pair weight_product_dvd_degree)
      (lowered_euler_identity witt_constant_coeff_eq_lowest_reduction (second_witt_coordinate_formula
      witt_constant_coeff_eq_lowest_reduction))
    witt_constant_coeff_eq_lowest_reduction (second_witt_coordinate_formula witt_constant_coeff_eq_lowest_reduction)
        exact_weight_decomposition certificate_weight_bound (directional_auxiliary_is_admissible
        twisted_derivative_formulas)

theorem weighted_auxiliary_poly_exists : WeightedAuxiliaryPolyExists :=
  weighted_auxiliary_poly_of_components (exists_bad_prime_discriminant_bound weight_product_dvd_degree)
      (exists_coprime_directional_pair weight_product_dvd_degree) auxiliary_polynomial_exists2
      divisible_expansion_direction_independent certificate_weight_bound auxiliary_congruence_expansion

end ArithmeticCore.Roth2.MonicPolynomialData
