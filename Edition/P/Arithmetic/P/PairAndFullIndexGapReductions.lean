/- Reading edition
Combines cancellation, radius attainment and cross pair coordinate estimates to establish
the reductions excluding gaps for paired and full index sets.
-/

import P.Arithmetic.R.RadiusAttainmentAndFullIndexExclusion
import P.Arithmetic.R.RadiusAttainmentAcrossFirstPair
import P.Arithmetic.A.AdmissiblePairExclusionProof
import P.Arithmetic.C.CrossPairLogDerivativeBounds

namespace ArithmeticCore.DiophantineExamples

theorem pair_index_gap_exclusion_reduction : PairIndexGapExclusionReduction := coordinate_bounds_of_cross_pair
    (radius_eq_pair_product_of_two_small cancellation_of_pair_bound_gap) radius_attainment_zero_to_one
    admissible_pair_exclusion_holds cancellation_of_pair_bound_gap
theorem full_index_gap_exclusion_reduction : FullIndexGapExclusionReduction :=
    full_index_exclusion_of_cancellation cancellation_of_pair_bound_gap

end ArithmeticCore.DiophantineExamples
