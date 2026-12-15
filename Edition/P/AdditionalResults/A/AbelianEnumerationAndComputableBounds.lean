/- Reading edition
Defines an enumeration count bound from height and encoding estimates and packages
conditional torsion, counting, enumeration, and computability conclusions.
-/

import P.AdditionalResults.Z.ZilberPinkMathlibWrapperPart2
import P.Periods.B.BoundedPeriodEncodingEnumeration
import P.AdditionalResults.A.AbelianVarietyModelsAndArithmeticBounds

open ArithBounds ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
    Height Module
  Matrix IsDedekindDomain Reduction24 Presentation3 PeriodEncodingEnumeration

def AbelianVarietyEnumeration.enumerationCountBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b n : ℕ) : ℕ :=
  (b + 1) * Presentation3.combinedEncodingCountBound b n (heightSupportEncodingBound b n (uniformLevelHeightBound e C b))

namespace AbelianSetting2

open AbelianVarietyEnumeration (enumerationCountBound)

def MainStatement6 : Prop := StructuralFacts ∧ ∀ e C, (HeightFunctions.EliminationBound e C → ThetaHeightBound3 (pairedDimensionHeightBound e C) ∧
  TorsionCountBound2 (torsionDimBound e C) ∧ Count2 (enumerationCountBound e C) ∧ EnumerationSpecification (fun T => periodEncodings T e C) Exists ∧
    EnumerationSpecification (fun T δ => enumeratePeriodEncodings T δ e C) ExistsUnique) ∧ (EnumerationSpecification (fun T => periodEncodings T e C) fun _ =>
      True) ∧
    (Computable e → Computable₂ C →
      Computable (pairedDimensionHeightBound e C) ∧ Computable₂ (torsionDimBound e C) ∧
        Computable₂ (enumerationCountBound e C))

end AbelianSetting2
