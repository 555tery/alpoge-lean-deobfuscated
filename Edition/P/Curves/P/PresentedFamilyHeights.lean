/- Reading edition
Defines families with ample presentations, heights compatible with every family, and
statements on uniqueness up to bounded error, family comparison, and conductor bounds for
such heights.
-/

import P.Curves.P.PointedCurveHeightConjectures

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open Module NumberField

structure WeilFamily2 : Type 1 extends PointedFamily2 where
  ν : ℕ
  ν' : ℕ
  s : Fin ν → X.functionField
  r : Fin ν' → X.functionField
  k : ℕ
  isAmple : IsAmple2 π toPointedFamily2.chartRatio
  pos : 0 < k
  presentation : IsPresentation2 toPointedFamily2.chartRatio s r k

def Complete2 : Prop := ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (Φ : Fin N → WeilFamily2), ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F), P.C.genus2 = g → P.degree3 = m → ∃ i w, (Φ i).HasHeight2 (Φ i).s (Φ i).r (Φ i).k m P w

def IsFamilyHeight (γ n : ℕ) (h : PairFunction2) : Prop := ∀ Φ : WeilFamily2, ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w : ℝ), P.C.genus2 = γ → Φ.HasHeight2 Φ.s Φ.r Φ.k (n - 1) P w → |h F P - w| ≤ c

def PsiExists2 : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∃ h, IsFamilyHeight γ n h ∧ ∀ h', IsFamilyHeight γ n h' ↔
  ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.C.genus2 = γ → P.degree3 = n - 1 → |h' F P - h F P| ≤ c

def FamilyHeightConductorBound : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, IsFamilyHeight γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus2 = γ → P.degree3 = n - 1 →
    h F P ≤ (1 + ε) * P.normalizedLogConductor2 + C

def Comparable2 : Prop := ∀ (Φ Φ' : WeilFamily2) (g m : ℕ), 2 < 2 * g + m → ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w w' : ℝ), P.C.genus2 = g → Φ.HasHeight2 Φ.s Φ.r Φ.k m P w →
    Φ'.HasHeight2 Φ'.s Φ'.r Φ'.k m P w' → w ≤ w' + c

def EffectiveHeightConductorBound (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, IsFamilyHeight γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.genus2 = γ →
    P.degree3 = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.normalizedLogConductor2 + G s + c

def PsiOfOne2 : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, IsModuliHeight γ n h → IsFamilyHeight γ n h

end ArithmeticCore.SmoothCurveData
