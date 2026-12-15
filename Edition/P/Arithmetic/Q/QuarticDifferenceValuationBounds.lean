/- Reading edition
Defines root distinctness, bounds for sums of minimum vanishing orders, coefficient
estimates using paired differences, and the restriction of vanishing orders to integers.
-/

module
public import P.Consequences.Q.QuarticRootCriteriaForPointHeights

@[expose] public section

noncomputable section

namespace ArithmeticCore.IntegralPointXBound.ArithmeticHeightEstimates

open StatementData ArithmeticResults IsDedekindDomain NumberField Real Module

def QuarticRootInjectivity : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a b x y : K) (t : Fin 4 → K), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → ArithmeticResults.IsQuarticRootSystem a x y t → Function.Injective t

def RootInjectivityOfIdentities : Prop := ArithmeticResults.RootDifferenceIdentities → QuarticRootInjectivity

def MinOrderSumBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : Fin 4 → F), Function.Injective t →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (j k : Fin 4), j ≠ k →
      ∀ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1), (t 0 - t 3) * (t 1 - t 2)],
        (∑ i, min (ArithmeticResults.projectiveVanishingOrder v (t (i + 1) - t (i + 2)))
            (ArithmeticResults.projectiveVanishingOrder v (t (i + 3) - t (i + 2))) ≤
          ArithmeticResults.projectiveVanishingOrder v q + 2 * ArithmeticResults.projectiveVanishingOrder v (t j - t k)) ∧
        ∑ i, min (ArithmeticResults.projectiveVanishingOrder v (t (i + 1) - t (i + 2)))
            (ArithmeticResults.projectiveVanishingOrder v (t (i + 3) - t (i + 2))) ≤
          2 * ArithmeticResults.projectiveVanishingOrder v q

def DifferenceOrdersByCoefficients : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : F) (t : Fin 4 → F), y ^ 2 = x ^ 3 + a * x + b →
    ArithmeticResults.IsQuarticRootSystem a x y t → Function.Injective t → ∀ v : HeightOneSpectrum (𝓞 F),
      (a ≠ 0 → ∃ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1)],
        2 * ArithmeticResults.projectiveVanishingOrder v q ≤ ArithmeticResults.projectiveVanishingOrder v (48 * a)) ∧
      (b ≠ 0 → ∃ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1)],
        3 * ArithmeticResults.projectiveVanishingOrder v q ≤ ArithmeticResults.projectiveVanishingOrder v (1728 * b)) ∧
      (x ≠ 0 → ∃ j k : Fin 4, j ≠ k ∧ 2 * ArithmeticResults.projectiveVanishingOrder v (t j - t k) ≤
          ArithmeticResults.projectiveVanishingOrder v (48 * x))

def DifferenceBoundsOfIdentities : Prop := ArithmeticResults.RootDifferenceIdentities → DifferenceOrdersByCoefficients

def IntegerOrderViaPadicValuation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)), ∃ p : ℕ, p.Prime ∧
    0 < ArithmeticResults.projectiveVanishingOrder v (p : F) ∧
      ∀ z : ℤ, z ≠ 0 → ArithmeticResults.projectiveVanishingOrder v (z : F) = padicValInt p z *
          ArithmeticResults.projectiveVanishingOrder v (p : F)

def LocalEstimateOfDifferenceBounds : Prop :=
  QuarticRootInjectivity → MinOrderSumBounds → DifferenceOrdersByCoefficients → IntegerOrderViaPadicValuation →
      ArithmeticResults.QuarticFinitePlaceOrderBound

end ArithmeticCore.IntegralPointXBound.ArithmeticHeightEstimates
