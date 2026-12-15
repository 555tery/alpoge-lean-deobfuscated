/- Reading edition
The special case pairs a bound for smooth plane curves with the superelliptic bound.
-/

import Statements.EffectiveMordellSharp
import P.Arithmetic.I.ImportedPlaneCurveHeightTheoremPart2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Applications5

theorem mordell_absolute_log_height_eq : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @_root_.StatementData.ht := rfl
theorem plane_smoothness_eq : @EffectiveMordellSharp.Arithmetic.D.Smooth = @_root_.ArithmeticCore.D.ProjectiveSmoothnessCondition := rfl
theorem superelliptic_condition_eq : @EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition = @_root_.ArithmeticCore.D.SuperellipticDegreeCondition := rfl
theorem multivariate_coeff_height_sum_eq : @EffectiveMordellSharp.Arithmetic.D.hP = @_root_.ArithmeticCore.D.multivariateCoeffHeightSum := rfl
theorem univariate_coeff_height_sum_eq : @EffectiveMordellSharp.Arithmetic.D.hU = @_root_.ArithmeticCore.D.univariateCoeffHeightSum := rfl
theorem superelliptic_bound_eq : @EffectiveMordellSharp.Arithmetic.CurveHeights.Superelliptic = @_root_.ArithmeticCore.EffectiveMordell2.sourceSuperelliptic := rfl
theorem smooth_plane_bound_eq : @EffectiveMordellSharp.Arithmetic.CurveHeights.SmoothPlane = @_root_.ArithmeticCore.EffectiveMordell2.sourceSmoothPlane := rfl

theorem target_matches : EffectiveMordellSharp.Special = (_root_.ArithmeticCore.EffectiveMordell2.sourceSmoothPlane ∧ _root_.ArithmeticCore.EffectiveMordell2.sourceSuperelliptic) := rfl

theorem published_result : EffectiveMordellSharp.Special := Eq.mpr target_matches (⟨_root_.ArithmeticCore.EffectiveMordell2.smooth_plane_ratio_height_bound, _root_.ArithmeticCore.EffectiveMordell2.superelliptic_parameter_height_bound⟩ : _root_.ArithmeticCore.EffectiveMordell2.sourceSmoothPlane ∧ _root_.ArithmeticCore.EffectiveMordell2.sourceSuperelliptic)

end Applications5
