/- Reading edition
Combines the effective homogeneous ideal membership hypothesis with degree counting,
nonsingular selection, and adjugate representation and height estimates to assemble the
height lower bound.
-/

import P.Arithmetic.W.WeightedMinorHeightReductions
import P.Arithmetic.D.DegreeExponentCounting
import P.Arithmetic.H.HomogeneousSpanFromNoCommonZero
import P.Arithmetic.N.NonsingularCoefficientSelection
import P.Arithmetic.A.AdjugateRepresentationProof
import P.Arithmetic.A.AdjugateEntryHeightBound
import P.Arithmetic.M.MonomialEvaluationHeight
import P.Arithmetic.H.HeightLowerBoundAssembly

namespace ArithmeticCore.WeightedCopyFamily

theorem height_lower_bound_of_homog_span : heightBoundFromIdealMembership := fun hN =>
  MapsToProj.height_lower_bound_assembled hN MapsToProj.degree_exponent_count_holds
      MapsToProj.homogeneous_span_of_no_common_zero MapsToProj.nonsingular_selection_exists
      MapsToProj.adjugate_representation_holds
    MapsToProj.adjugate_height_bound_holds MapsToProj.monomial_eval_height_le

end ArithmeticCore.WeightedCopyFamily
