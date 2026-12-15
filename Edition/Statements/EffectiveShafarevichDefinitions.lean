/- Reading edition
Compare the public definitions with their counterparts in the proof library for Effective
Shafarevich.
-/

import Statements.EffectiveShafarevich
import P.Curves.S.ShafarevichReductionToGeometricData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

noncomputable section
namespace ShafarevichBridge

abbrev toC {F : Type} [Field F] (C : EffectiveShafarevich.Arithmetic.SmoothCurve F) : _root_.ArithmeticCore.SmoothCurveData F :=
  @_root_.ArithmeticCore.SmoothCurveData.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev toShafarevichSmoothCurve {F : Type} [Field F] (C : _root_.ArithmeticCore.SmoothCurveData F) : EffectiveShafarevich.Arithmetic.SmoothCurve F :=
  @EffectiveShafarevich.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] : (∀ C : EffectiveShafarevich.Arithmetic.SmoothCurve F, toShafarevichSmoothCurve (toC C) = C) ∧
    ∀ C : _root_.ArithmeticCore.SmoothCurveData F, toC (toShafarevichSmoothCurve C) = C := ⟨fun _ => rfl, fun _ => rfl⟩

theorem definitions_eq :
    @EffectiveShafarevich.AbcStatement.absoluteLogHeight = @_root_.StatementData.ht ∧
    @EffectiveShafarevich.Arithmetic.CurveReduction.HasPlaneModel = @_root_.ArithmeticCore.FrobeniusProjectiveFiltration.HasPlaneModel2 ∧
    @EffectiveShafarevich.Arithmetic.CurveReduction.conductorSize = @_root_.ArithmeticCore.FrobeniusProjectiveFiltration.conductorSize2 ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.formsOn = @_root_.ArithmeticCore.SmoothCurveData.formsOn2 ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.constants = @_root_.ArithmeticCore.SmoothCurveData.constants2 ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.localRing = @_root_.ArithmeticCore.SmoothCurveData.localRing2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem small (A : ℕ → ℕ) : EffectiveShafarevich.Arithmetic.SmoothCurve.SmallModel A ↔ _root_.ArithmeticCore.SmoothCurveData.SmallModel2 A := by
  constructor
  · intro h F _ _ C S hg hS
    exact h F (toShafarevichSmoothCurve C) S hg hS
  · intro h F _ _ C S hg hS
    exact h F (toC C) S hg hS

theorem iff : EffectiveShafarevich.Statement ↔ _root_.ArithmeticCore.SmoothCurveData.SmallModel2 (fun b => ack 28 (b + 5)) := small _

end ShafarevichBridge
end
