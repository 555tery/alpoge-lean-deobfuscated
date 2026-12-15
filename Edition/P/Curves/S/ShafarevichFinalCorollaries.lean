/- Reading edition
Specializes two Shafarevich estimates, the first with bound ack 28 (b + 5). It also
identifies the plane function-field genus condition with the smooth-curve model condition.
-/

import P.Curves.P.PlaneGenusViaSmoothModels
import P.Curves.S.ShafarevichBaseInputProjections

namespace ArithmeticCore.SmoothCurveData
open Effective.EffectivePlaneModels

theorem importedSmallModelProof : SmallModel2 fun b => ack 28 (b + 5) := shafarevich_bound_of_uniform effective_height_results fun _ d two => plane_model_bound_ackermann two d

theorem shafarevich_companion_bound_holds : ShafarevichFiniteness := companion_bound_of_input effective_height_results finite_plane_model_list

theorem plane_genus_comparison : PlaneGenusModelEquivalence := plane_genus_of_curve_comparison effective_height_results

end ArithmeticCore.SmoothCurveData
