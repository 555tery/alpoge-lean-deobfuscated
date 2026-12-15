/- Reading edition
Defines when a real number bounds the heights attached to a pointed curve pair, through
root differences and divisor heights. Also states family height comparisons and explicit
conductor bounds for moduli heights.
-/

import P.Curves.P.PointedCurveHeightConjectures

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 Module NumberField Polynomial

def Pair.DiscLe2 {F : Type} [Field F] [NumberField F] (P : Pair F) (h : ℝ) : Prop :=
  (∀ (E : Type) [Field E] [NumberField E] [Algebra F E] u f (n : ℕ) (α : Fin n → E), P.IsPolynomial2 u f →
    f.map (algebraMap F E) = ∏ i, (Polynomial.X - Polynomial.C (α i)) →
      diffHeight2 α ≤ finrank ℚ E * h) ∧
  ∀ j I, 0 < P.C.genus2 → IsExpansion2 P.x j → P.IsIdeal2 j I → DivisorHeightLe2 P.C.genus2 I (finrank ℚ F * h)

def ForHeights2 (g n : ℕ) (Q : ∀ {F : Type} [Field F] [NumberField F], Pair F → ℝ → ℝ → Prop) : Prop :=
  ∀ (Φ : PointedFamily2) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ),
    IsAmple2 Φ.π Φ.chartRatio → 0 < k → IsPresentation2 Φ.chartRatio s r k → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F]
      (P : Pair F) (w : ℝ), P.C.genus2 = g → Φ.HasHeight2 s r k n P w → Q P w c

def WeilOfDiscs2 : Prop := ∀ g n, 2 < 2 * g + n → ForHeights2 g n fun P w c => ∀ h, P.DiscLe2 h → w ≤ h + c

def DiscsOfWeil2 : Prop := ∀ g n, 2 < 2 * g + n → ForHeights2 g n fun P w c => P.DiscLe2 (w + c)

def DiscMordell2 (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F), finrank ℚ F ≤ s →
  P.C.genus2 + P.degree3 ≤ s → P.DiscLe2 ((1 + 1 / (s + 1)) * P.normalizedLogConductor2 + G s)

def ModuliHeightConductorBound (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, IsModuliHeight γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.genus2 = γ →
    P.degree3 = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.normalizedLogConductor2 + G s + c

end ArithmeticCore.SmoothCurveData
