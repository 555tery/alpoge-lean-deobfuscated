/- Reading edition
Defines explicit window thresholds and counting constants together with root, translate,
logarithmic and spacing estimates used to bound large prime square divisibility counts.
-/

module
public import P.Arithmetic.P.PolynomialCountingAndSieveBounds
public import P.Arithmetic.S.SeparatedTranslateProductConditions

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial ArithmeticCore.PolynomialValues2

def windowThreshold (r H A : ℕ) : ℕ := (3 * (r + 1) * (H + 1)) ^ (16 * r * (A + 1))

def spacingCountConstant (l₀ M : ℕ) : ℕ := 40 * (l₀ + 1) + 4 * M + 4

def polynomialCountConstant (r H A : ℕ) : ℕ := spacingCountConstant (2 * H + 2) (windowThreshold r H A)

def ComplexRootHeightBound : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), f ≠ 0 → (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ (H : ℝ) + 1

def HeightSeparatedTranslateSeparable : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), (f.map (Int.castRingHom ℚ)).Separable → (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ S : Finset ℤ,
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → ((2 * H + 2 : ℕ) : ℤ) < |s - t|) → ((shiftedProduct f S).map (Int.castRingHom ℚ)).Separable

def TranslateProductLogCoeffBound : Prop :=
  ∀ (f : ℤ[X]) (H J : ℕ), (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (S : Finset ℤ) (W : ℕ), S.card ≤ J → (∀ s ∈ S, |s| ≤ W) →
    ∀ i, Real.log (max 1 |((shiftedProduct f S).coeff i : ℝ)|) ≤
      J * Real.log (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) + J * f.natDegree * Real.log (1 + W)

def WindowThresholdLogBounds : Prop :=
  ∀ r H A : ℕ, 1 ≤ r →
    2 * ((A : ℝ) * (1 + 3 * Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) + 3 * r * Real.log 2)) <
        Real.log (windowThreshold r H A) ∧
      12 * Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) + 12 * r * Real.log 3 + 1 < Real.log (windowThreshold r H A)

def SeparatedTripleExclusion : Prop :=
  ∀ (f : ℤ[X]) (H A l₀ : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    LogRadicalHeightBound2 (3 * f.natDegree) (1 / 4) A →
    (∀ S : Finset ℤ, (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) →
      ((shiftedProduct f S).map (Int.castRingHom ℚ)).Separable) →
    ∀ m s t : ℕ, windowThreshold f.natDegree H A ≤ m → l₀ < s → s + l₀ < t →
      (t : ℝ) ≤ (m : ℝ) ^ windowExponent f.natDegree A → ¬ (hasLargePrimeSquareDivisor f m ∧
          hasLargePrimeSquareDivisor f (m + s) ∧ hasLargePrimeSquareDivisor f (m + t))

open scoped Classical in
def CountBoundOfTripleExclusion : Prop :=
  ∀ (P : ℕ → Prop) (η : ℝ) (l₀ M : ℕ), 0 < η → η ≤ 1 / 2 →
    (∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η → ¬ (P m ∧ P (m + s) ∧ P (m + t))) →
      ∀ X : ℕ, ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ (spacingCountConstant l₀ M : ℝ) * (X : ℝ) ^ (1 - η)

def ExplicitPolynomialCountBound : Prop := PolynomialCountBound polynomialCountConstant

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
