/- Reading edition
Combines two estimates with an explicit exponential bound to derive a radical inequality
for weighted homogenized values of separable integer polynomials.
-/

module
public import P.Arithmetic.R.RadicalBoundReductionStatements

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

theorem homogenized_radical_bound_of_estimates (hE : ExponentialRadicalBoundFromFormHeight) (hL :
    LowDegreeRadicalBound) (hP : ExponentialHeightThreePowerBound) :
    HomogeneousRadicalFromFormHeight := by
  intro T hT f hsep H n hH a b hab hNonzero
  have hMemRadical : (0 : ℝ) ≤ (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 f a b).natAbs : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt f.natDegree 1 with hd | hd
  · have hK : (1 : ℝ) ≤ (polyRadicalConstant T f.natDegree H n : ℝ) := by
      unfold polyRadicalConstant
      exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1))
        ≤ (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 f a b).natAbs : ℝ) := hL f hd n a b hNonzero
      _ ≤ (polyRadicalConstant T f.natDegree H n : ℝ) *
            (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 f a b).natAbs : ℝ) := le_mul_of_one_le_left hMemRadical hK
  · calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1))
        ≤ Real.exp (((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * T (f.natDegree + 1) n * (1 + Real.log H)) *
            (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 f a b).natAbs : ℝ) :=
                hE T hT f hsep hd H n hH a b hab hNonzero
      _ ≤ (polyRadicalConstant T f.natDegree H n : ℝ) *
            (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 f a b).natAbs : ℝ) :=
        mul_le_mul_of_nonneg_right (hP f.natDegree H (T (f.natDegree + 1) n) n) hMemRadical

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
