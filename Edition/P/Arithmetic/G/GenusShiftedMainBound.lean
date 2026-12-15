/- Reading edition
Uses a tower evaluated at the data size plus the absolute field degree. This value sets
one exceptional threshold and contributes additively to the logarithmic discriminant in
the error numerator.
-/

import P.Arithmetic.L.LangBoundsToEffectiveHeightEstimates
import P.Arithmetic.W.WeilFunctionHeightBoundTransfer

namespace ArithmeticCore.VarietyHeights
open ArithmeticCore.V.AtlasAssembly

theorem main_bound_at_data_size_add_degree : GlobalTruncatedHeightBound atlasSmallPointTowerBound (fun g j d => atlasPlaceTowerBound (g + d) j) fun g j d L => L + atlasPlaceTowerBound (g + d) j :=
  global_height_bound_of_local_bounds explicit_atlas_and_small_point_bounds.2 degree_dependent_log_divisor_bound

end ArithmeticCore.VarietyHeights
