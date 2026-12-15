/- Reading edition
Defines the power-free counting error under a squarefree form height hypothesis and
specifies how polynomial counting and sieve constants combine to yield it.
-/

module
public import P.Arithmetic.P.PolynomialCountingAndSieveBounds
public import P.Arithmetic.S.SquarefreeFormWittConstraints
public import P.Arithmetic.S.SeparatedTranslateProductConditions

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial

def ConditionalPowerFreeCountError (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k A : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → ArithmeticCore.Gadget.squarefreeFormHeightBound 1 (3 * f.natDegree + 1) (1 / 4) A → ∀ X : ℕ,
      |(powerFreeValueCount f k X : ℝ) - powerFreeDensitySeries f k * X| ≤
        (C f.natDegree H k A : ℝ) * (X : ℝ) ^ (1 - windowExponent f.natDegree A / 2)

def combinedPowerFreeConstant (Cb : ℕ → ℕ → ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (r H k A : ℕ) : ℕ :=
  S r H k (8 * r * (A + 1)) (Cb r H A)

def PowerFreeErrorFromCountAndSieve : Prop :=
  ∀ (Cb : ℕ → ℕ → ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), PolynomialCountBound Cb → PowerFreeSieveErrorBound S →
    ConditionalPowerFreeCountError (combinedPowerFreeConstant Cb S)

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
