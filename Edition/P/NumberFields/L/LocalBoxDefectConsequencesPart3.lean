/- Reading edition
Combines filtration merging and local height estimates to bound the local pairing of a box
sum and derive two further inequalities.
-/

import P.NumberFields.G.GrowthFunctionLatticeIdentitiesPart3
import P.NumberFields.D.DyadicLiftedConvolutionEstimatePart3
import P.NumberFields.G.GridFormulaForLiftedConvolutionPart3
import P.NumberFields.W.WeightedGridConvolutionEstimatePart3
import P.NumberFields.L.LocalBoxPairingFromMergePart3
import P.NumberFields.A.ApproximateLocalValueSubadditivity
import P.NumberFields.G.GramGapCorrectionForBusemannSums
import P.NumberFields.B.BusemannGapBoundUnderCommonScaling
import P.NumberFields.L.LocalHeightJoinMeetInequalityPart3

namespace ArithmeticCore.NumberFields.BoxEstimates.LiftedConvolution
open ArithmeticCore.NumberFields.BoxEstimates

theorem local_b_box_sum_lower_bound : ZeroVolumeConvolutionBound :=
  local_b_bound_of_merge_and_join (grid_bound_of_dyadic_and_grid_sum growth_function_lattice_laws
      (dyadic_bound_of_growth_laws growth_function_lattice_laws) map_vector_grid_sum_formula)
      JoinMeetEstimates.local_height_join_meet_bound

theorem box_sum_upper_bound_of_box_defect (box : BoxDefectLowerBound) : LocalValueBoxSumUpperBound :=
    local_value_box_sum_le_of_bounds box local_b_box_sum_lower_bound

theorem scaled_local_bound_of_box_sum : ScaledBusemannGramGapBound := scaled_gram_gap_le_of_busemann_bound local_b_box_sum_lower_bound

end ArithmeticCore.NumberFields.BoxEstimates.LiftedConvolution
