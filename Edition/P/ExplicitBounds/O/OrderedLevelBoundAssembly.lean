/- Reading edition
Combines regular lifting, specialized polynomial relation bounds, and the frame
specialization argument to establish the conditional ordered level estimate.
-/

import P.ExplicitBounds.R.RegularSystemLiftingBySpecialization
import P.ExplicitBounds.H.HeightsOfSpecializedRelationCoefficients
import P.ExplicitBounds.F.FrameSpecializationFromInverseBounds
import P.ExplicitBounds.R.RelativeHeightBoundAssembly

section

namespace ArithBounds.ProjectiveEstimates.WittBounds

theorem point_model_above_level_four : ProjectiveEstimates.OrderedLevels.PointModelFromMonicGenerator :=
  ProjectiveEstimates.OrderedLevels.relative_height_bounds_assembly regular_lift_of_trivial_chart_lift
      bounded_relation_of_subst_vanishing frame_specialization_of_inverse_bound

end ArithBounds.ProjectiveEstimates.WittBounds
