/- Reading edition
Assuming the curve and function-field comparison, identifies genus and point count on both
sides. Transfers a uniform count and a separate model bound triggered by strictly more
than G(g) rational points.
-/

import P.Arithmetic.E.ExplicitUniformCurveAndPointBounds
import P.Curves.C.CurveFunctionFieldDictionary

namespace ArithmeticCore.SmoothCurveData
open ArithmeticResults.Curves2 Module NumberField Polynomial

def ManyPointsGiveBoundedModel (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F), 2 ≤ C.genus2 →
  G C.genus2 < ENat.card C.RationalPoint2 → ∃ (P : F[X][X]) (t y : C.field), importedIsModel P t y ∧ ArithmeticResults.Curves2.DegreeLe2 P (G C.genus2) ∧
    height2 P ≤ G (C.genus2 + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem CurveFunctionFieldComparison.genus_and_point_count_of_field_comparison (w : CurveFunctionFieldComparison) {F : Type} [Field F] [NumberField F] (C : SmoothCurveData F) : IsCurveFunctionField F C.field ∧
    C.genus2 = ArithmeticResults.Curves2.genus2 F C.field ∧ ENat.card C.RationalPoint2 = (points2 F C.field).encard := by
  obtain ⟨h, forms2, -, e, -⟩ := w F C
  exact ⟨h, congrArg (fun N : Submodule F _ => finrank F N) forms2, ENat.card_congr e⟩

theorem imported_uniform_points_of_count (w : CurveFunctionFieldComparison) {G : ℕ → ℕ} (h : UniformPointCountBound G) : RationalPointBoundByGenusAndDegree G := fun F _ _ C two => by
  obtain ⟨saturated_of_lift_base, gen, card⟩ := w.genus_and_point_count_of_field_comparison C
  rw [gen] at two ⊢
  exact card ▸ h F _ saturated_of_lift_base two

theorem many_points_model_of_input (w : CurveFunctionFieldComparison) {G : ℕ → ℕ} (h : BoundedModelOfManyPoints G) : ManyPointsGiveBoundedModel G := fun F _ _ C two many => by
  obtain ⟨saturated_of_lift_base, gen, card⟩ := w.genus_and_point_count_of_field_comparison C
  rw [gen] at two many ⊢
  exact h F _ saturated_of_lift_base two (card ▸ many)

end ArithmeticCore.SmoothCurveData
