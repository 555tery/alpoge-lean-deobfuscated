/- Reading edition
Defines products of translated polynomials and explicit bounds for their coefficients,
prime cutoffs, short interval thresholds and power-free density estimates.
-/

module
public import P.Consequences.P.PowerFreeDensityImplicationChain
public import P.Consequences.U.UniformPolynomialRadicalPredicates

@[expose] public section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset

def univariateBezoutBound (d H : ℕ) : ℕ := ((2 * d + 1) * ((d + 1) * H)) ^ (2 * d + 1)

def univariatePrimeCutoff (d H b : ℕ) : ℕ := univariateBezoutBound d H + 18 * (d + 1) * (b + 1)

def translationStep (H : ℕ) : ℕ := 2 * H + 3

def shiftMultiplicityBound (a : ℕ) : ℕ := 4 * (a + 1)

def translationCount (a b : ℕ) : ℕ := 12 * (shiftMultiplicityBound a + 1) * (b + 1)

noncomputable def translatedPolynomialProduct (f : ℤ[X]) (J l : ℕ) : ℤ[X] :=
  ∏ i ∈ range J, f.comp (X + C ((i * l : ℕ) : ℤ))

def translatedProductHeight (d H J l : ℕ) : ℕ := ((d + 1) * H * (J * l + 1) ^ d) ^ J

def translatedProductRadicalConstant (K : ℕ → ℕ → ℕ → ℕ) (d H J : ℕ) : ℕ :=
  translatedProductHeight d H J (translationStep H) * 2 ^ (J * d) *
      K (J * d) (translatedProductHeight d H J (translationStep H)) 0 +
    translatedProductHeight d H J (translationStep H)

def univariateIntervalScale (d H a b : ℕ) : ℕ :=
  12 * (b + 1) * (shiftMultiplicityBound a * translationStep H + d * translationCount a b) + univariatePrimeCutoff d H b

def univariateSquareTailThreshold (K : ℕ → ℕ → ℕ → ℕ) (d H a b : ℕ) : ℕ :=
  univariateIntervalScale d H a b ^ (a + 1) + translationCount a b * translationStep H +
    9 * translatedProductRadicalConstant K d H (translationCount a b) * univariatePrimeCutoff d H b ^ (4 * a + 5) + 1

def powerFreeIntervalThreshold (K : ℕ → ℕ → ℕ → ℕ) (d H k a b : ℕ) : ℕ :=
  univariateSquareTailThreshold K d H a b + (3 * (b + 1) * 4 ^ (k * univariatePrimeCutoff d H b)) ^ (a + 1)

def densityPrimeCutoff (d H : ℕ) : ℕ := univariateBezoutBound d H + 2 * d + 2

noncomputable def powerFreeDensityLowerBound (d H k : ℕ) : ℝ := 1 / (2 * 4 ^ (k * densityPrimeCutoff d H))

def powerFreeExistenceThreshold (K : ℕ → ℕ → ℕ → ℕ) (d H k : ℕ) : ℕ :=
  powerFreeIntervalThreshold K d H k 0 (4 * 4 ^ (k * densityPrimeCutoff d H))

def squarefreeIntervalThreshold (K : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  powerFreeIntervalThreshold K 1 1 2 a b

end ArithmeticResults.PolynomialSieveBounds
