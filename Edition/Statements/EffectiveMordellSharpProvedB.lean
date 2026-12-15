/- Reading edition
After matching the place, genus and height conventions, pair the Mordell and Siegel
results.
-/

import Statements.EffectiveMordellSharp
import P.Arithmetic.S.SiegelBoundFromThreeHeightInputs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Arithmetic5

theorem all_degrees_absolute_log_height_eq : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @_root_.StatementData.ht := rfl
theorem plane_model_place_eq : @EffectiveMordellSharp.Arithmetic.PlaneModel.Place = @_root_.ArithmeticCore.PlaneModel2.FunctionFieldPlace := rfl
theorem plane_model_genus_eq : @EffectiveMordellSharp.Arithmetic.PlaneModel.Genus = @_root_.ArithmeticCore.PlaneModel2.Genus2 := rfl
theorem plane_genus_condition_eq : @EffectiveMordellSharp.Arithmetic.PlaneModel.HasLargeHeight = @_root_.ArithmeticCore.PlaneModel2.IrreducibleWithGenusAtLeastTwo := rfl
theorem integral_point_type_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.Type' = @_root_.ArithmeticCore.EffectiveDiophantineBounds.sourceTypePrime := rfl
theorem all_degrees_field_term_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm = @_root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.sourceFieldTerm := rfl
theorem all_degrees_mordell_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Mordell = @_root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.sourceMordell := rfl
theorem all_degrees_siegel_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel = @_root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.sourceSiegel := rfl

theorem target_matches : EffectiveMordellSharp.AllDegrees = (_root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.sourceMordell ∧ _root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.sourceSiegel) := rfl

theorem published_result : EffectiveMordellSharp.AllDegrees := Eq.mpr target_matches (⟨_root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.mordellProof, _root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.siegelProof⟩ : _root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.sourceMordell ∧ _root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.sourceSiegel)

end Arithmetic5
