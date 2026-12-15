/- Reading edition
Combines realization of homogeneous equations by closed subsets with detection of closed
subset inclusion by algebraic points on abelian varieties.
-/

import P.AdditionalResults.H.HomogeneousEquationClosedLocus
import P.AdditionalResults.C.ClosedInclusionByAlgebraicPoints

namespace AbelianSetting2

theorem closed_locus_and_inclusion_properties : ClosedLocusAndInclusionProperties := fun _ _ _ c =>
  ⟨fun q m hq => ClosedLocusAndInclusionProperties.exists_closed_locus_of_homogeneous c q m hq, fun _ _ hY hDataZ h =>
      ClosedLocusAndInclusionProperties.closed_subset_of_algebraic_points hY hDataZ h⟩

end AbelianSetting2
