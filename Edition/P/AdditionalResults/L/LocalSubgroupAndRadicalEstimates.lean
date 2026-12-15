/- Reading edition
Combines auxiliary Galois field properties and compatibility under embeddings to establish
local smallness of subgroup values and the normalized radical bound for Legendre
parameters.
-/

import Mathlib
import P.AdditionalResults.L.LocalValuationsToLegendreRadicals
import P.AdditionalResults.A.AuxiliaryGaloisFieldAndSubgroupDescent
import P.AdditionalResults.S.SubgroupBaseChangeAndSplittingDegree

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.F

theorem local_small_subgroup_value : CyclicIsogenyBounds.F.LocalSmallSubgroupValue :=
    CyclicIsogenyBounds.F.local_small_value_of_galois_and_map CyclicIsogenyBounds.F.auxiliary_galois_field_properties
    CyclicIsogenyBounds.F.subgroup_data_map_compatibility
theorem lambda_radical_bound : CyclicIsogenyBounds.F.LambdaRadicalBound :=
    CyclicIsogenyBounds.F.radical_bound_of_galois_and_map CyclicIsogenyBounds.F.auxiliary_galois_field_properties
    CyclicIsogenyBounds.F.subgroup_data_map_compatibility

end CyclicIsogenyBounds.F
