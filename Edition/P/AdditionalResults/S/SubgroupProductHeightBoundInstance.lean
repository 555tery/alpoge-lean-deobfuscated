/- Reading edition
Instantiates the product height bound for finite subgroups of the Legendre curve by
feeding the torsion valuation bound, the complex norm bound and the translated sum
identity into the general assembly.
-/

import Mathlib
import P.AdditionalResults.L.LegendreTorsionValuationEstimate
import P.AdditionalResults.C.ComplexLegendreTorsionEstimate
import P.AdditionalResults.L.LegendreSubgroupProductSumIdentity
import P.AdditionalResults.T.TorsionHeightBoundAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.V

theorem subgroup_product_height_bound_proof : CyclicIsogenyBounds.V.SubgroupProductHeightBound :=
    CyclicIsogenyBounds.V.HeightBoundAssembly3.product_height_of_torsion_bounds
    CyclicIsogenyBounds.C.torsion_x_valuation_bound CyclicIsogenyBounds.C.torsion_x_complex_norm_bound
    CyclicIsogenyBounds.C.subgroup_product_eq_translated_sum

end CyclicIsogenyBounds.V
