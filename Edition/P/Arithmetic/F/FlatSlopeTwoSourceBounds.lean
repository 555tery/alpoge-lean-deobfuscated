/- Reading edition
Assembles the source hypotheses and combines them with the flat auxiliary estimate and
slope-one data to obtain parameterized and explicit slope-two statements.
-/

import P.Arithmetic.P.ProjectiveBoundsToSlopeTwoAbc
import P.Arithmetic.E.ExplicitAbcInputAssembly
import P.Arithmetic.E.ExplicitAbcAuxiliaryIngredients
import P.NumberFields.D.DivisibleTraceDualFrame

namespace ArithmeticCore.Flat
open ArithmeticCore.NumberFields

theorem source_hypotheses : UniformProjectiveBound :=
  projective_bound_of_taylor_and_frame constant_taylor_jet_closure (reduction_with_scaled_taylor_lifting
      different_annihilates_differentials taylor_generation_cubic_scaling) divisible_trace_dual_frame_exists

theorem source_slope_two_with : sourceSlopeTwoWith ExplicitAbc.slopeTwoGrowth (NumberFields.ExplicitAbc.projectiveExponent 2) :=
  (slope_two_abc_of_projective_bound source_hypotheses explicit_abc_inputs ExplicitAbc.slope_one_ingredients).1

theorem slopeTwoProof : sourceSlopeTwoExplicit := (slope_two_abc_of_projective_bound source_hypotheses
    explicit_abc_inputs ExplicitAbc.slope_one_ingredients).2

end ArithmeticCore.Flat
