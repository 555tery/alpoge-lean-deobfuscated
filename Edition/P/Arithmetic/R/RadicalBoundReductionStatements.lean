/- Reading edition
States high-degree and low-degree radical bounds, estimates for exponential height factors
and implications from squarefree form height bounds to homogeneous radical inequalities.
-/

module
public import P.Arithmetic.H.HomogeneousRadicalBoundDefinitions

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

def ExponentialRadicalBoundFromFormHeight : Prop :=
  ∀ T : ℕ → ℕ → ℕ, squarefreeFormHeightFamily T → ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree →
    ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ a b : ℤ, IsCoprime a b → b * ArithmeticResults.homogenizedEval2 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        Real.exp (((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * T (f.natDegree + 1) n * (1 + Real.log H)) *
          (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 f a b).natAbs : ℝ)

def LowDegreeRadicalBound : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ 1 → ∀ (n : ℕ) (a b : ℤ), b * ArithmeticResults.homogenizedEval2 f a b ≠ 0 →
    max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
      (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 f a b).natAbs : ℝ)

def ExponentialHeightThreePowerBound : Prop :=
  ∀ d H A n : ℕ, Real.exp (((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H)) ≤ ((3 ^ (d * A * (1 + H)) : ℕ) : ℝ)

def ExponentialHeightPowerBound : Prop :=
  ∀ q H A n : ℕ, 2 ≤ H → Real.exp (((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H)) ≤ (H : ℝ) ^ (3 * q * A)

def HomogeneousRadicalFromFormHeight : Prop := ∀ T : ℕ → ℕ → ℕ, squarefreeFormHeightFamily T →
    HomogeneousRadicalWithDenominator (polyRadicalConstant T)

def UniformRadicalFromFormHeight : Prop := ∀ T : ℕ → ℕ → ℕ, squarefreeFormHeightFamily T →
    UniformBinaryFormRadicalBound (uniformRadicalExponent T)

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
