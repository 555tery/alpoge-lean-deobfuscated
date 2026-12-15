/- Reading edition
The proof transfers the characterization of plane polynomials of large height by
translating the smooth curve model of genus at least two and preserving irreducibility. It
combines this characterization with the imported plane height bound and derives the joint
coordinate height estimate.
-/

import Statements.EffectiveMordellDefinitions
import P.Arithmetic.I.ImportedPlaneCurveHeightTheoremPart2
import P.Curves.S.ShafarevichFinalCorollaries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace JointStatement2

theorem plane_genus_comparison : EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus ↔ _root_.ArithmeticCore.SmoothCurveData.PlaneGenusModelEquivalence :=
  forall_congr' fun G => iff_congr Iff.rfl (and_congr Iff.rfl (EffectiveMordell4.model G))

theorem target_matches : EffectiveMordell.Statement ↔
    ((type_of% @_root_.ArithmeticCore.EffectiveMordell2.plane_curve_coordinate_height_bound) ∧ (type_of% @_root_.ArithmeticCore.SmoothCurveData.plane_genus_comparison)) :=
  and_congr (Iff.of_eq EffectiveMordell4.definitions_eq.2.2.2.2.2.1) plane_genus_comparison

theorem published_result : EffectiveMordell.Statement :=
  target_matches.mpr ⟨_root_.ArithmeticCore.EffectiveMordell2.plane_curve_coordinate_height_bound, _root_.ArithmeticCore.SmoothCurveData.plane_genus_comparison⟩

theorem row : EffectiveMordell.JointStatement := EffectiveMordell4.row published_result

end JointStatement2

end
