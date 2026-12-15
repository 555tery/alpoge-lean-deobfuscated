/- Reading edition
Formulates isogeny bounds requiring the height inequality only through six times the base
field degree and derives the corresponding unrestricted implications.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.E.ExplicitIsogenyOrderConstants

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds

noncomputable section

def BoundedDegreeHeightInequality (D : ℕ) (A : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ D → ∀ (t : F), t ≠ 0 → t ≠ 1 →
    affineHeight2 t ≤ A * (Module.finrank ℚ F : ℝ) ^ B * (1 + normalizedLogRadical F t + normalizedLogDiscriminant F)

def BoundedDegreeOrderOrJHeight : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], BoundedDegreeHeightInequality (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), HasStableCyclicSubgroup W N →
        N ≤ stripRegion A B (Module.finrank ℚ K) ^ k1_2 ∨
          affineHeight2 W.j ≤ (stripRegion A B (Module.finrank ℚ K) : ℝ) ^ k1_2 * Real.log (6 * N)

def BoundedDegreeIsogenyOrderBound : Prop :=
  ∀ (A : ℝ) (B : ℕ) (c κ : ℝ), 1 ≤ A → 1 ≤ c → 1 ≤ κ → IsogenyHeightBound c κ →
    ∀ (K : Type) [Field K] [NumberField K], BoundedDegreeHeightInequality (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), ¬ HasNonScalarRationalEndomorphism W → HasStableCyclicSubgroup W N →
        (N : ℝ) ≤ 6 * c ^ 2 * (2 * κ * (stripRegion A B (Module.finrank ℚ K) : ℝ) ^ (k1_2 + 2)) ^ (2 * κ)

def BoundedDegreeExplicitOrderBound : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], BoundedDegreeHeightInequality (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), ¬ HasNonScalarRationalEndomorphism W → HasStableCyclicSubgroup W N →
        (N : ℝ) ≤ 6 * isogenyHeightConstant ^ 2 * (2 * isogenyHeightExponent * (stripRegion A B (Module.finrank ℚ K) :
            ℝ) ^ (k1_2 + 2)) ^ (2 * isogenyHeightExponent)

theorem bounded_degree_height_of_uniform {A : ℝ} {B : ℕ} (h : UniformHeightInequality A B) (D : ℕ) :
    BoundedDegreeHeightInequality D A B :=
  fun F _ _ _ t h0 h1 => h F t h0 h1

theorem order_or_j_height_of_bounded_degree (h : BoundedDegreeOrderOrJHeight) : OrderOrJHeightBound := by
  intro A B hA hU K _ _ W _ N hs
  exact h A B hA K (bounded_degree_height_of_uniform hU _) W N hs

theorem isogeny_order_of_bounded_degree (h : BoundedDegreeIsogenyOrderBound) : ConditionalIsogenyOrderBound := by
  intro A B c κ hA hU hc hκ hIE K _ _ W _ N hExpFactor hs
  exact h A B c κ hA hc hκ hIE K (bounded_degree_height_of_uniform hU _) W N hExpFactor hs

theorem explicit_order_of_bounded_degree (h : BoundedDegreeExplicitOrderBound) : ExplicitIsogenyOrderBound := by
  intro A B hA hU K _ _ W _ N hExpFactor hs
  exact h A B hA K (bounded_degree_height_of_uniform hU _) W N hExpFactor hs

end

end CyclicIsogenyBounds
