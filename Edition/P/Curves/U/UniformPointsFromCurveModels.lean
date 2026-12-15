/- Reading edition
Identifies genus and rational point count with their function-field counterparts. This
bounds the count by ack 11 (g + d + 5) for genus g ≥ 2 and field degree d.
-/

import P.Arithmetic.A.AckermannBoundsForCountingAndHeights
import P.Curves.S.ShafarevichBaseInputProjections

namespace ArithmeticCore.SmoothCurveData
open ArithmeticResults.Curves2 Module NumberField Polynomial

theorem curve_model_data {F : Type} [Field F] [NumberField F] (C : SmoothCurveData F) : IsCurveFunctionField F C.field ∧
    C.genus2 = ArithmeticResults.Curves2.genus2 F C.field ∧ ENat.card C.RationalPoint2 = (points2 F C.field).encard := by
  obtain ⟨h, forms2, -, e, -⟩ := curveFieldComparison F C
  exact ⟨h, congrArg (fun N : Submodule F _ => finrank F N) forms2, ENat.card_congr e⟩

theorem uniform_points_of_count {G : ℕ → ℕ} (h : UniformPointCountBound G) : RationalPointBoundByGenusAndDegree G := fun F _ _ C two => by
  obtain ⟨saturated_of_lift_base, gen, card⟩ := curve_model_data C
  rw [gen] at two ⊢
  exact card ▸ h F _ saturated_of_lift_base two

theorem importedSharpUniformMordellCount : RationalPointBoundByGenusAndDegree fun b => ack 11 (b + 5) := uniform_points_of_count AckermannEstimates.uniform_count_ack

end ArithmeticCore.SmoothCurveData
