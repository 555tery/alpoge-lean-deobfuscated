/- Reading edition
The proof identifies the two smooth curve structures by preserving their schemes and
structure morphisms, so their genera and point conditions agree. It transfers polynomial
model witnesses together with their degree and height bounds and specializes the resulting
equivalence to strongBound.
-/

import Statements.UniformMordellCountSharp
import P.Curves.I.ImportedPointAndModelBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace Arithmetic6

theorem definitions_eq :
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.formsOn = @_root_.ArithmeticCore.SmoothCurveData.formsOn2 ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.constants = @_root_.ArithmeticCore.SmoothCurveData.constants2 ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.localRing = @_root_.ArithmeticCore.SmoothCurveData.localRing2 :=
  ⟨rfl, rfl, rfl⟩

abbrev toProofSmoothCurve {F : Type} [Field F] (C : UniformMordellCountSharp.Arithmetic.SmoothCurve F) : _root_.ArithmeticCore.SmoothCurveData F :=
  @_root_.ArithmeticCore.SmoothCurveData.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev toStatementSmoothCurve {F : Type} [Field F] (C : _root_.ArithmeticCore.SmoothCurveData F) : UniformMordellCountSharp.Arithmetic.SmoothCurve F :=
  @UniformMordellCountSharp.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : UniformMordellCountSharp.Arithmetic.SmoothCurve F, toStatementSmoothCurve (toProofSmoothCurve C) = C ∧ (toProofSmoothCurve C).genus2 = C.genus) ∧
    ∀ C : _root_.ArithmeticCore.SmoothCurveData F, toProofSmoothCurve (toStatementSmoothCurve C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem points (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformPoints G ↔ _root_.ArithmeticCore.SmoothCurveData.RationalPointBoundByGenusAndDegree G :=
  ⟨fun h F one_le_I_two alpha_add_three_le_two_pow_I_two C => @h F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementSmoothCurve C), fun h F one_le_I_two alpha_add_three_le_two_pow_I_two C => @h F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofSmoothCurve C)⟩

theorem model_bound_definitions_eq :
    @UniformMordellCountSharp.AbcStatement.absoluteLogHeight = @_root_.StatementData.ht ∧
    @UniformMordellCountSharp.Corollaries.Curves.DegreeLe = @_root_.ArithmeticResults.Curves2.DegreeLe2 ∧
    @UniformMordellCountSharp.Corollaries.Curves.height = @_root_.ArithmeticResults.Curves2.height2 ∧
    @UniformMordellCountSharp.Arithmetic.CurveBounds.strongBound = @_root_.ArithmeticCore.CurveBounds2.manyPointsModelConstant :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem isModelIff {k K : Type} [Field k] [Field K] [Algebra k K] (G : Polynomial (Polynomial k)) (t y : K) :
    UniformMordellCountSharp.Corollaries.Curves.IsModel G t y ↔ _root_.ArithmeticResults.Curves2.importedIsModel G t y :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem model (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformModel G ↔ _root_.ArithmeticCore.SmoothCurveData.ManyPointsGiveBoundedModel G :=
  ⟨fun h F one_le_I_two alpha_add_three_le_two_pow_I_two C hg hc =>
    (@h F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementSmoothCurve C) hg hc).elim fun P a => a.elim fun t b => b.elim fun y c =>
      ⟨P, t, y, (isModelIff P t y).mp c.1, c.2⟩,
   fun h F one_le_I_two alpha_add_three_le_two_pow_I_two C hg hc =>
    (@h F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofSmoothCurve C) hg hc).elim fun P a => a.elim fun t b => b.elim fun y c =>
      ⟨P, t, y, (isModelIff P t y).mpr c.1, c.2⟩⟩

theorem target_matches : UniformMordellCountSharp.Model ↔ (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedUniformModelTheorem) := by
  unfold UniformMordellCountSharp.Model
  rw [model_bound_definitions_eq.2.2.2]
  exact model _

theorem published_result : UniformMordellCountSharp.Model := target_matches.mpr _root_.ArithmeticCore.SmoothCurveData.importedUniformModelTheorem

end Arithmetic6

end
