/- Reading edition
Packages polynomial evaluation heights, controlled integer choices, common denominators,
rounding estimates and a weighted p-adic valuation identity as inputs for prime selection.
-/

import P.ExplicitBounds.P.PrimeClassBezoutHeightBounds
import P.ExplicitBounds.A.ArithmeticProgressionHeightBounds
import P.ExplicitBounds.P.PolynomialEvaluationHeightBound
import P.ExplicitBounds.R.RationalCommonDenominatorBounds
import P.ExplicitBounds.R.RationalValuationLogSum
import P.ExplicitBounds.A.ArithmeticAuxiliaryPolynomialData
import P.Arithmetic.A.ArithmeticConstraintAndVanishingData
import P.CoordinateModels.S.SevenSlotWittConstraintDimensions
import P.CoordinateModels.V.ValuedLatticeExpressionError
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials

section

namespace ArithBounds.AbcCriteria


theorem log_height_eval_bound : Construction6.IntegerLogHeightEvalBound :=
    fun _ _ F z _ _ _ hF hA hB hc hz => log_height_eval_le F z hF hA hB hc hz

theorem exists_controlled_congruence_integer : Construction6.ExistsHeightInCongruenceClass := fun _ E _ hd hX =>
    exists_one_add_mul_pow_height_bounds E hd hX

theorem common_finite_place_denominator : Construction6.BoundedCommonDenominator2 :=
    fun _ _ t _ hB hB₀ => exists_integral_scaling_logHeight_bound t hB hB₀

theorem rounding_balance_identity : Construction6.coprimeFactorHeightBounds :=
    fun _ _ cls _ _ _ hb hClassAux hd => exists_coprime_factors_with_bounds cls hb hClassAux hd

theorem padic_sum_common_factor_identity : Construction6.valuationSumScaling :=
    fun _ _ cls _ _ hx hy => finsum_padic_val_mul_common_factor cls hx hy

end ArithBounds.AbcCriteria
