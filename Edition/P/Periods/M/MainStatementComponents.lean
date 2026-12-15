/- Reading edition
Defines the existence of fixed period height bounds, the existence of analytic
uniformizations, and the combined main statement linking Gaussian and tangent hypotheses
to enlarged theta bounds.
-/

import P.Periods.E.EffectiveThetaConstantBounds

namespace PeriodLatticeRealization

open AbelianVarietyGalois HeightFunctions

def FixedPeriodHeightBoundsExist : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → ∃ D A, FixedPeriodHeightBound g M d k D A

def UniformizationExists : Prop := ∀ (K : ComplexSubfield) (X : AbelianVariety3 K) (σ : K →+* ℂ),
  ∃ (U : _) (t : Fin (dim X) → _) (u : _ →+ CoordinateFamily X σ), IsNormalizedExponential (U := U) t u

def CombinedMainStatement : Prop := UniformizationExists ∧
  (CenteredGaussianCombinations → EnlargedPeriodBoundsExist ∧ FixedPeriodHeightBoundsExist ∧ ∀ g d, ComputableEnlargedThetaBounds fun g' d' => g' = g ∧ d' ≤ d) ∧
    (IsEffective → ComputableEnlargedPeriodBounds ∧ (ComputableEnlargedThetaBounds fun _ _ => True) ∧ ComputableFixedThetaBounds)

end PeriodLatticeRealization
