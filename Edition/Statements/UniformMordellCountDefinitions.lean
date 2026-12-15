/- Reading edition
Compare the public definitions with their counterparts in the proof library for Uniform
Mordell Count.
-/

import Statements.UniformMordellCount
import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates
import P.Arithmetic.A.ArithmeticCurveStatements

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace PointData2

theorem definitions_eq :
    @UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.ArithmeticCore.V.Vojta.jump2 ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.formsOn = @_root_.ArithmeticCore.SmoothCurveData.formsOn2 ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.constants = @_root_.ArithmeticCore.SmoothCurveData.constants2 ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.localRing = @_root_.ArithmeticCore.SmoothCurveData.localRing2 :=
  ⟨rfl, rfl, rfl, rfl⟩

abbrev stepsOfSaturatedFiltration {F : Type} [Field F] (C : UniformMordellCount.Arithmetic.SmoothCurve F) : _root_.ArithmeticCore.SmoothCurveData F :=
  @_root_.ArithmeticCore.SmoothCurveData.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev saturatedFiltrationOfSteps {F : Type} [Field F] (C : _root_.ArithmeticCore.SmoothCurveData F) : UniformMordellCount.Arithmetic.SmoothCurve F :=
  @UniformMordellCount.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : UniformMordellCount.Arithmetic.SmoothCurve F, saturatedFiltrationOfSteps (stepsOfSaturatedFiltration C) = C ∧ (stepsOfSaturatedFiltration C).genus2 = C.genus) ∧
    ∀ C : _root_.ArithmeticCore.SmoothCurveData F, stepsOfSaturatedFiltration (saturatedFiltrationOfSteps C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem points (G : ℕ → ℕ) :
    UniformMordellCount.Arithmetic.SmoothCurve.UniformPoints G ↔ _root_.ArithmeticCore.SmoothCurveData.ImportedUniformPoints G :=
  ⟨fun h F one_le_I_two alpha_add_three_le_two_pow_I_two C => @h F one_le_I_two alpha_add_three_le_two_pow_I_two (saturatedFiltrationOfSteps C), fun h F one_le_I_two alpha_add_three_le_two_pow_I_two C => @h F one_le_I_two alpha_add_three_le_two_pow_I_two (stepsOfSaturatedFiltration C)⟩

end PointData2

end
