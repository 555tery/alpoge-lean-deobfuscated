/- Reading edition
Defines ratios of quartic root differences and local estimates used to reduce rational and
integral point height bounds to sharp inequalities in degrees at most 24.
-/

module
public import P.Consequences.Q.QuarticReductionsForCubicPointBounds

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

def RationalPointWeightedRadicalBound : Prop :=
  ∀ ε C : ℝ, 0 < ε → (∀ n ≤ 24, SharpInequalityAt2 n ε C) → ∀ (a b X Y : ℤ) (d : ℕ),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → IsFourthSixthPrimitive a b → 0 < d → IsCoprime X d →
    Y ^ 2 = X ^ 3 + a * d ^ 4 * X + b * d ^ 6 →
      log (max |(X : ℝ)| ((d : ℝ) ^ 2)) + (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) ≤
        4 * (1 + ε) * (log (weightedRadical a (4 * a ^ 3 + 27 * b ^ 2)) + log (abcRadical d) + 100) + 4 * C

def IntegralPointCoefficientBound : Prop :=
  ∀ ε C : ℝ, 0 < ε → (∀ n ≤ 24, SharpInequalityAt2 n ε C) → ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → log (max |(x : ℝ)| 1) ≤
      (23 / 6 + 4 * ε) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) + 420 * (1 + ε) + 4 * C

def quarticDifferenceRatio {K : Type} [Field K] (t : Fin 4 → K) (i : Fin 4) : K :=
  (t (i + 1) - t (i + 2)) / (t (i + 3) - t (i + 2))

def QuarticArchimedeanProductBound : Prop :=
  ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → IsQuarticRootSystem a x y t →
    max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) * max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤
      128 * ∏ i, max ‖t (i + 1) - t (i + 2)‖ ‖t (i + 3) - t (i + 2)‖

def QuarticFinitePlaceOrderBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b X Y : ℤ) (d : ℕ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → IsFourthSixthPrimitive a b → 0 < d → IsCoprime X d →
    Y ^ 2 = X ^ 3 + a * d ^ 4 * X + b * d ^ 6 → IsQuarticRootSystem ((a * d ^ 4 : ℤ) : F) X Y t →
    ∀ v : HeightOneSpectrum (𝓞 F),
      ∑ i, min (projectiveVanishingOrder v (t (i + 1) - t (i + 2))) (projectiveVanishingOrder v (t (i + 3) - t (i + 2))) ≤
        2 * projectiveVanishingOrder v (d : F) + 4 * projectiveVanishingOrder v ((abcRadical (Int.gcd a b) :
            ℕ) : F) + 12 * projectiveVanishingOrder v (6 : F)

def RationalPointBoundOfQuarticEstimates : Prop :=
  RootDifferenceIdentities → BoundedDegreeRootField → QuarticArchimedeanProductBound → QuarticFinitePlaceOrderBound →
    (∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ 24 → ∀ m : ℕ, m ≠ 0 →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
        log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ≤ finrank ℚ F * (log (abcRadical m) + 80)) → RationalPointWeightedRadicalBound

def IntegralBoundOfRationalPointBound : Prop := RationalPointWeightedRadicalBound → IntegralPointCoefficientBound

def IntegralPointDiscriminantBound : Prop :=
  ∀ ε C : ℝ, 0 < ε → (∀ n ≤ 24, SharpInequalityAt2 n ε C) → ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b →
      log (max |(x : ℝ)| 1) + (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) ≤
        3 * (1 + ε) * (log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + 150) + 4 * C

def DegreeTwentyFourDiscriminantBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ 24 → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ finrank ℚ F * (log (abcRadical m) + 80)

open scoped Classical in
def QuarticSimpleDiscriminantPrimeData : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), y ^ 2 = x ^ 3 + a * x + b → IsQuarticRootSystem (a : F) x y t →
    IntermediateField.adjoin ℚ (Set.range t) = ⊤ → p.Prime → 5 ≤ p → v.valuation F (p : F) < 1 →
    (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2 → ¬ (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2 → projectiveVanishingOrder v (p : F) = 2 ∧
      (Finset.univ.filter fun i : Fin 4 => v.valuation F (quarticDifferenceRatio t i) ≠ 1 ∨
        v.valuation F (quarticDifferenceRatio t i - 1) ≠ 1).card = 2 ∧
      ∀ i, min (projectiveVanishingOrder v (t (i + 1) - t (i + 2))) (projectiveVanishingOrder v (t (i + 3) - t (i + 2))) = 0

def DiscriminantBoundOfQuarticEstimates : Prop :=
  RootDifferenceIdentities → BoundedDegreeRootField → QuarticArchimedeanProductBound → DegreeTwentyFourDiscriminantBound →
      QuarticSimpleDiscriminantPrimeData →
    IntegralPointDiscriminantBound

end ArithmeticResults
