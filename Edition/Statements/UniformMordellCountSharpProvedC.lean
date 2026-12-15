/- Reading edition
The argument converts smooth curves between the public and imported structures by
retaining the scheme, structure morphism and geometric hypotheses. These conversions
preserve genus and rational points definitionally, allowing the imported bound with G(b) =
ack 11 (b + 5) to be transferred to the public counting statement.
-/

import Statements.UniformMordellCountSharp
import P.Curves.U.UniformPointsFromCurveModels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace Filtration10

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

theorem target_matches : UniformMordellCountSharp.Count ↔ (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedSharpUniformMordellCount) :=
  points _

theorem published_result : UniformMordellCountSharp.Count := target_matches.mpr _root_.ArithmeticCore.SmoothCurveData.importedSharpUniformMordellCount

end Filtration10

end
