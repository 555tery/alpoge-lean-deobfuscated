/- Reading edition
Combines three estimates to obtain a degree-indexed bound involving the radical of the
denominator times a weighted homogenized polynomial value.
-/

module
public import P.Arithmetic.R.RadicalBoundReductionStatements

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

theorem degree_radical_bound_of_estimates (hE : ExponentialRadicalBoundFromFormHeight) (hL : LowDegreeRadicalBound)
    (hM : ExponentialHeightPowerBound) :
    UniformRadicalFromFormHeight := by
  intro T hT q n f hsep hq H hEntropyLe hH a b hab hNonzero
  subst hq
  have hMemRadical : (0 : ℝ) ≤ (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 f a b).natAbs : ℝ) := Nat.cast_nonneg _
  unfold uniformRadicalExponent
  rcases le_or_gt f.natDegree 1 with hd | hd
  · have hBase4 : (1 : ℝ) ≤ (H : ℝ) ^ (3 * f.natDegree * T (f.natDegree + 1) n) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ H))
    calc _ ≤ (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 f a b).natAbs : ℝ) := hL f hd n a b hNonzero
      _ = 1 * (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 f a b).natAbs : ℝ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hBase4 hMemRadical
  · calc _ ≤ _ := hE T hT f hsep hd H n hH a b hab hNonzero
      _ ≤ _ := mul_le_mul_of_nonneg_right (hM f.natDegree H (T (f.natDegree + 1) n) n hEntropyLe) hMemRadical

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
