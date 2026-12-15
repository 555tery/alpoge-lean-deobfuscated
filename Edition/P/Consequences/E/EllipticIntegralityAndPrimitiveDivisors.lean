/- Reading edition
States uniform bounds on integral and S-integral multiples of nontorsion points on minimal
short Weierstrass curves, radical-denominator divisibility, and the existence of primitive
prime divisors, assembled from height estimates.
-/

module
public import P.Consequences.E.EllipticHeightAndTorsionReductions

@[expose] public section

namespace ArithmeticResults

open StatementData Real Polynomial

def xDenominator {A B : ℤ} : ShortCurvePoint A B → ℕ
  | .zero => 0
  | .some x _ _ => x.den

def IsSIntegralPoint {A B : ℤ} (S : Finset ℕ) : ShortCurvePoint A B → Prop
  | .zero => False
  | .some x _ _ => ∀ p ∈ x.den.primeFactors, p ∈ S

def UniformIntegralMultipleBound : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B → ∀ P : ShortCurvePoint A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℤ, hasIntegralX (n • P) → n.natAbs ≤ N

def IntegralMultipleBoundFromHeights : Prop := CanonicalHeightLowerBound2 → IntegralEllipticPointBound → UniformIntegralMultipleBound

def SIntegralMultipleBound2 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B → ∀ P : ShortCurvePoint A B,
    ¬ IsOfFinAddOrder P → ∀ (S : Finset ℕ) (n : ℤ), IsSIntegralPoint S (n • P) →
      (n : ℝ) ^ 2 ≤ C * (1 + (∑ p ∈ S, Real.log p) / shortCurveHeight A B)

def SIntegralBoundFromSuperelliptic : Prop := CanonicalHeightLowerBound2 → SuperellipticHeightBounds → SIntegralMultipleBound2

def UniformPrimitiveDivisorExists : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B → ∀ P : ShortCurvePoint A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ xDenominator (n • P) ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ xDenominator (m • P)

def IntegralBoundFromCanonicalHeight : Prop :=
  CanonicalHeightProperties3 → CanonicalNaiveHeightComparison → IntegralMultipleBoundFromHeights

def SIntegralHeightBound : Prop :=
  ∃ c : ℝ, ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ (S : Finset ℕ) (x y : ℚ),
    y ^ 2 = x ^ 3 + A * x + B → (∀ p ∈ x.den.primeFactors, p ∈ S) →
      Height.logHeight₁ x ≤ c * (1 + shortCurveHeight A B + ∑ p ∈ S, Real.log p)

def SIntegralHeightFromSuperelliptic : Prop := SuperellipticHeightBounds → SIntegralHeightBound

def SIntegralMultipleFromHeights : Prop :=
  CanonicalHeightProperties3 → CanonicalNaiveHeightComparison → SIntegralHeightBound → CanonicalHeightLowerBound2 →
      SIntegralMultipleBound2

def DenominatorIsSquare : Prop :=
  ∀ (A B : ℤ) (x y : ℚ), y ^ 2 = x ^ 3 + A * x + B →
    ∃ b : ℕ, x.den = b ^ 2 ∧ ∃ w : ℤ, y * (b : ℚ) ^ 3 = w

def RadicalDenominatorHeightBound : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 →
    y ^ 2 = x ^ 3 + A * x + B →
      (1 / 2 - ε) * Height.logHeight₁ x ≤ Real.log (abcRadical x.den) + C * shortCurveHeight A B

def DenominatorPrimeSubgroup : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ p : ℕ, p.Prime → ∀ P Q : ShortCurvePoint A B,
    p ∣ xDenominator P → p ∣ xDenominator Q → p ∣ xDenominator (-P) ∧ p ∣ xDenominator (P + Q)

def RadicalSquareDividesProduct : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ P : ShortCurvePoint A B, ¬ IsOfFinAddOrder P → ∀ n : ℕ, 2 ≤ n →
    (∀ p : ℕ, p.Prime → p ∣ xDenominator (n • P) → ∃ m : ℕ, 0 < m ∧ m < n ∧ p ∣ xDenominator (m • P)) →
      abcRadical (xDenominator (n • P)) ^ 2 ∣ ∏ l ∈ n.primeFactors, xDenominator ((n / l) • P)

def RadicalDivisibilityFromStructure : Prop := DenominatorPrimeSubgroup → DenominatorIsSquare → RadicalSquareDividesProduct

def PrimeFactorSumBounds : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ l ∈ n.primeFactors, (1 : ℝ) / (l : ℝ) ^ 2 ≤ 3 / 4 ∧
    (n.primeFactors.card : ℝ) ≤ Real.logb 2 n

def PrimitiveDivisorFromHeights : Prop :=
  CanonicalHeightProperties3 → CanonicalNaiveHeightComparison → RadicalDenominatorHeightBound →
      RadicalSquareDividesProduct → PrimeFactorSumBounds →
    CanonicalHeightLowerBound2 → UniformPrimitiveDivisorExists

end ArithmeticResults
