/- Reading edition
Defines computable uniform bounds for curve degree differences, related genus-dependent
inequalities and sums of logarithmic prime norms under specified local conditions.
-/

import P.SurfaceInequalities.S.SpreadGainModelsAndFiniteness

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Module NumberField IsDedekindDomain SmoothCurveData

structure DegreeInequalities {F : Type} [Field F] [NumberField F] (C : SmoothCurveData F) (g : ℕ) (ε A : ℝ) : Prop where
  nodal : degree3 C 2 - degree3 C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    (1 + ε) * ∑ᶠ l, cappedLocalBound C l * Real.log (Ideal.absNorm l.asIdeal) + A
  squareThickening : degree3 C 2 - degree3 C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : nodeSupport2 C l ≠ 0), (localSpreadWeight C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A
  heightBound23 : AmpleSingularMassSumBound C ((4 * g + 2 + ε) * (Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : nodeSupport2 C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal)) + A)
  weighted_local_curve_bound : AmpleSingularMassSumBound C ((4 * g + 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : nodeSupport2 C l ≠ 0), ((2 * g + 1) / (g - 1) * localSpreadWeight C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A)

def CombinedExplicitBoundsForm : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (F : Type) [Field F] [NumberField F]
  (C : SmoothCurveData F), 2 ≤ g → finrank ℚ F ≤ d → C.genus2 = g → DegreeInequalities C g (1 / (n + 1)) (A (g, d, n))

def EffectiveDegreeDifferenceBounds : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (F : Type) [Field F] [NumberField F]
  (C : SmoothCurveData F) (e : ℝ), 2 ≤ g → finrank ℚ F ≤ d → C.genus2 = g → e = (Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : nodeSupport2 C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal)) / (n + 1) + A (g, d, n) →
      AmpleSingularMassSumBound C ((2 * g + 1) / (g - 1) * (degree3 C 2 - degree3 C 1) + e) ∧
        4 * (g - 1) * degree3 C 1 ≤ g * (degree3 C 2 - degree3 C 1) + e

def EffectiveLocalLogNormBound : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F]
  (C : SmoothCurveData F), 2 ≤ g → finrank ℚ F ≤ d → C.genus2 = g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  (∀ l, nodeSupport2 C l ≠ 0 → HasSpreadGainModel C (l.valuation F).valuationSubring m) →
    ∑ᶠ (l) (_ : nodeSupport2 C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal) ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1)

end ArithmeticCore.BogomolovMiyaokaYauTheory
