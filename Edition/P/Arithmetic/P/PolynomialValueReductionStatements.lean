/- Reading edition
Defines propositions linking logarithmic and multiplicative radical bounds, power-free
densities, squarefreeness, local admissibility and the constant-polynomial cases of
counting results.
-/

module
public import P.Arithmetic.N.NumberFieldPolynomialRadicalStatements
public import P.Arithmetic.S.SquarefreePrimeSieveHypotheses
public import P.Consequences.P.PowerFreeValuesConditionalFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

def ReciprocalErrorLogRadicalBounds : Prop := ∀ n t : ℕ, 2 ≤ n → ∃ A : ℝ, 0 ≤ A ∧ LogRadicalHeightBound2 n (1 / ((t : ℝ) + 1)) A

def PowerFreeDensitySeriesIdentity : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k → powerFreeDensitySeries f k =
      ArithmeticResults.SquarefreeValues.powerFreeDensity3 f k

def SquarefreeIffTwoPowerFree : Prop := ∀ n : ℤ, Squarefree n ↔ isPowerFree 2 n

def ConstantPowerFreeCountIdentity : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 0 → ∀ k : ℕ, 2 ≤ k → ∀ X : ℕ,
    (powerFreeValueCount f k X : ℝ) = powerFreeDensitySeries f k * X

def ConstantInfiniteSquarefreePrimes : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 0 →
    (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) →
      {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite

def LocalAdmissibilityOfCoprimeWitnesses : Prop :=
  ∀ f : ℤ[X], (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) → locallyAdmissible f

def RadicalHeightOfLogBounds : Prop :=
  ReciprocalErrorLogRadicalBounds → ∀ q : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = q → ∀ H : ℝ, 2 ≤ H → (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b →
      b * ArithmeticResults.homogenizedEval2 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤
          H ^ A * (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 f a b).natAbs : ℝ)

def RadicalHeightBoundReduction : Prop := ReciprocalErrorLogRadicalBounds → ArithmeticResults.RadicalHeightBound

end ArithmeticCore.PolynomialValues2
