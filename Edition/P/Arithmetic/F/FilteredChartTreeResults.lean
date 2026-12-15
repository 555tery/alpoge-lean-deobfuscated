/- Reading edition
Combines Witt identities, filtered polynomial operations, residue formulas, and chart
factor estimates to bound weighted residue sums, and establishes auxiliary arithmetic
estimates.
-/

module
public import P.Arithmetic.S.ScaledWittCarryBinomialIdentity
public import P.Arithmetic.B.BoundedLogarithmicRescaling
public import P.Arithmetic.W.WeightedFiltrationProductBounds
public import P.Arithmetic.I.IntegerPowersApproximatingExponentials
public import P.Arithmetic.W.WittLogDerivativeFactorization
public import P.Arithmetic.F.FilteredInverseByLinearFactors
public import P.Arithmetic.D.DividedDifferenceFiltrationAndMaps
public import P.Arithmetic.I.IntegerRatioPlaceLogFormula
public import P.Arithmetic.W.WittCarryPolynomialLaws
public import P.Arithmetic.W.WeightedPolynomialFiltrationAxioms
public import P.Arithmetic.F.FilteredMultiIndexRecurrences
public import P.Arithmetic.W.WittSecondCoefficientFormulas
public import P.Arithmetic.W.WittChartTranslationFormula
public import P.Arithmetic.F.FilteredInversePowerLifting
public import P.Arithmetic.C.ChartTreesFromSeparatedSplits
public import P.Arithmetic.W.WeightedPolynomialLevelOperations
public import P.Arithmetic.S.SeparatedSplitsForFiniteConfigurations
public import P.Arithmetic.C.ChartFactorEvaluationAndFiltration
public import P.Arithmetic.R.ResiduesWithRegularDenominators
public import P.Arithmetic.R.ResiduesAsDividedDifferences
public import P.Arithmetic.H.HeightControlledPlaceScaling
public import P.Arithmetic.A.AffineTransportOfResidueSums
public import P.Arithmetic.R.ResiduesOfInverseLinearProducts
public import P.Arithmetic.C.ChartTreeWeightedResidueEstimate

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

open Polynomial

theorem witt_add_correction_identity : wittCarryScaleIdentity := prime_mul_witt_carry

theorem witt_carry_properties : wittCarryProperties := carry_properties_of_scale_identity witt_add_correction_identity

theorem witt_second_coeff_formulas : wittSecondCoeffFormulas := second_coeff_formulas_of_carry_scale witt_add_correction_identity

theorem witt_chart_polynomial_difference : wittChartDifferenceFormula := chart_difference_of_witt_laws witt_carry_properties witt_second_coeff_formulas

theorem witt_log_deriv_factorization : wittLogDerivFactorization := log_deriv_identity_of_coeff_formulas witt_second_coeff_formulas

theorem weighted_filtration_closure : weightedFiltrationClosure := weighted_filtration_closure_laws

theorem polynomial_level_axioms : polynomialLevelAxioms := polynomial_level_filtration_axioms

theorem polynomial_level_operations : polynomialLevelOperations := polynomial_operations_of_closure weighted_filtration_closure

theorem filtered_inverse_mod_linear_product : filteredInverseModLinearProduct := filtered_inverse_of_pointwise_units polynomial_level_axioms polynomial_level_operations

theorem filtered_inverse_power_lift : filteredInversePowerLift :=
  inverse_power_lift_of_filtration_laws weighted_filtration_closure polynomial_level_axioms polynomial_level_operations

theorem filtered_recurrence_bound : filteredRecurrenceBound := filtration_bound_of_recurrence

theorem divided_difference_properties : dividedDifferenceProperties := divided_diff_laws_of_polynomial_ops polynomial_level_operations

theorem separated_split_bounds : separatedSplitBounds := separated_splits_card_and_one

theorem chart_tree_of_separated_splits : chartTreeFromSeparatedSplits := chart_tree_of_split_and_sum_bounds

theorem chart_factor_properties : chartFactorProperties := chart_factor_laws

theorem integer_ratio_place_log_identity : integerRatioPlaceLogIdentity := integer_ratio_place_log_formula

theorem bounded_integer_rescaling : boundedIntegerRescaling := exists_bounded_rescaling_exponent

theorem integer_power_approximation_bounds : integerPowerApproximationBounds := integer_power_approximation_pair

theorem nonarchimedean_chart_tree : nonarchimedeanChartTree := by
  intro ι _ _ L _ v a ha hna i
  refine chart_tree_of_separated_splits ι L v a 1 1 ha le_rfl ((separated_split_bounds ι L v a ha).2 hna) (fun x y h => ?_) i
  rw [one_mul] at h ⊢
  exact (hna x y).trans (max_le le_rfl h)

theorem chart_tree_card_add_one : chartTreeCardAddOne := by
  intro ι _ _ L _ v a ha i
  refine chart_tree_of_separated_splits ι L v a (Fintype.card ι) (Fintype.card ι + 1) ha (by linarith)
    (separated_split_bounds ι L v a ha).1 (fun x y h => ?_) i
  calc v (x + y) ≤ v x + v y := v.add_le x y
    _ ≤ (Fintype.card ι + 1) * v x := by linarith

theorem exists_place_scaling_multiple : placeScalingMultipleExists := exists_height_bounded_place_multiple

theorem residue_inverse_linear_product : residueInverseLinearProduct := residue_inv_linear_factor_product

theorem residue_eq_divided_difference : residueDividedDifferenceFormula := divided_diff_of_inverse_residue residue_inverse_linear_product

theorem residue_with_regular_denominator : residueWithRegularDenominator := regular_denom_residue_of_divided_diff residue_eq_divided_difference

theorem affine_residue_sum : affineResidueSum := residue_functional_affine_sum

theorem chart_tree_residue_sum_bound : chartTreeResidueSumBound :=
  residue_bound_of_chart_laws witt_carry_properties witt_second_coeff_formulas witt_chart_polynomial_difference weighted_filtration_closure polynomial_level_axioms
    polynomial_level_operations filtered_inverse_mod_linear_product filtered_inverse_power_lift divided_difference_properties residue_with_regular_denominator
    affine_residue_sum chart_factor_properties

def AlgebraFiltration.polynomialFiltration {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : AlgebraFiltration k A) : AlgebraFiltration k A[X] where
  level := polynomialLevel F
  mono := (polynomial_level_axioms k A F).1
  one_mem := (polynomial_level_axioms k A F).2.1
  mul_mem {m n a b} ha hb := (polynomial_level_axioms k A F).2.2 m n a b ha hb

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
