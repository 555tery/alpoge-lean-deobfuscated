/- Reading edition
Compare the public definitions with their counterparts in the proof library for Effective
Mordell.
-/

import Statements.EffectiveMordell
import P.Arithmetic.E.ExplicitCurveHeightStatementsPart3
import P.Arithmetic.A.ArithmeticCurveStatements

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace EffectiveMordell4

theorem definitions_eq :
    @EffectiveMordell.AbcStatement.absoluteLogHeight = @_root_.StatementData.ht ∧
    @EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers = @_root_.ArithmeticCore.PlaneModel2.AlgNumbers ∧
    @EffectiveMordell.Arithmetic.PlaneModel.Place = @_root_.ArithmeticCore.PlaneModel2.FunctionFieldPlace ∧
    @EffectiveMordell.Arithmetic.PlaneModel.Genus = @_root_.ArithmeticCore.PlaneModel2.Genus2 ∧
    @EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight = @_root_.ArithmeticCore.PlaneModel2.IrreducibleWithGenusAtLeastTwo ∧
    @EffectiveMordell.Arithmetic.CurveHeights.Plane = @_root_.ArithmeticCore.EffectiveMordell2.GenusTwoOrMoreCoordinateBound ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.formsOn = @_root_.ArithmeticCore.SmoothCurveData.formsOn2 ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.constants = @_root_.ArithmeticCore.SmoothCurveData.constants2 ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.localRing = @_root_.ArithmeticCore.SmoothCurveData.localRing2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev toProofSmoothCurve {F : Type} [Field F] (C : EffectiveMordell.Arithmetic.SmoothCurve F) : _root_.ArithmeticCore.SmoothCurveData F :=
  @_root_.ArithmeticCore.SmoothCurveData.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev toStatementSmoothCurve {F : Type} [Field F] (C : _root_.ArithmeticCore.SmoothCurveData F) : EffectiveMordell.Arithmetic.SmoothCurve F :=
  @EffectiveMordell.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : EffectiveMordell.Arithmetic.SmoothCurve F, toStatementSmoothCurve (toProofSmoothCurve C) = C ∧ (toProofSmoothCurve C).genus2 = C.genus) ∧
    ∀ C : _root_.ArithmeticCore.SmoothCurveData F, toProofSmoothCurve (toStatementSmoothCurve C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

open MvPolynomial IntermediateField ArithmeticCore.PlaneModel2 in
theorem model (G : MvPolynomial (Fin 2) AlgNumbers) :
    (∃ (C : EffectiveMordell.Arithmetic.SmoothCurve AlgNumbers) (x y : C.field),
      Transcendental AlgNumbers x ∧ AlgNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus) ↔
    ∃ (C : _root_.ArithmeticCore.SmoothCurveData AlgNumbers) (x y : C.field),
      Transcendental AlgNumbers x ∧ AlgNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus2 :=
  ⟨fun ⟨C, x, y, h⟩ => ⟨toProofSmoothCurve C, x, y, h⟩, fun ⟨C, x, y, h⟩ => ⟨toStatementSmoothCurve C, x, y, h⟩⟩

theorem row (h : EffectiveMordell.Statement) : EffectiveMordell.JointStatement :=
  fun d δ K one_le_I_two alpha_add_three_le_two_pow_I_two i G H hd hδ hG => @h.1 d δ K one_le_I_two alpha_add_three_le_two_pow_I_two i G H hd hδ ((h.2 _).2 hG)

end EffectiveMordell4

end
