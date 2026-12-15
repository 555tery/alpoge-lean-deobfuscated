/- Reading edition
Defines a polynomial counting bound with an explicit saving exponent and a sieve estimate
that converts a saving of 1/N into a density error saving of 1/(2N).
-/

module
public import P.Arithmetic.P.PowerFreeValuesAndRadicalBounds

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial

def PolynomialCountBound (Cb : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H A : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    LogRadicalHeightBound2 (3 * f.natDegree) (1 / 4) A → ∀ X : ℕ,
      (squarefreeValueCount2 f X : ℝ) ≤ (Cb f.natDegree H A : ℝ) * (X : ℝ) ^ (1 - 1 / ((8 * f.natDegree * (A + 1) : ℕ) : ℝ))

def PowerFreeSieveErrorBound (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k N Cb : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → 8 ≤ N → (∀ X : ℕ, (squarefreeValueCount2 f X : ℝ) ≤ (Cb : ℝ) * (X : ℝ) ^ (1 - 1 / (N : ℝ))) → ∀ X : ℕ,
      |(powerFreeValueCount f k X : ℝ) - powerFreeDensitySeries f k * X| ≤ (S f.natDegree H k N Cb : ℝ) * (X :
          ℝ) ^ (1 - 1 / ((2 * N : ℕ) : ℝ))

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
