/- Reading edition
Combines the flat auxiliary estimate and slope-one criterion with the source hypotheses to
derive an explicit slope-one result and its fixed-degree corollary.
-/

import P.Arithmetic.F.FlatSlopeTwoSourceBounds
import P.Arithmetic.F.FlatSlopeOneSourceAssembly

namespace ArithmeticCore.Flat

theorem slopeOneProof : sourceSlopeOneExplicit :=
  One.source_slope_one_of_criterion source_hypotheses explicit_abc_inputs ExplicitAbc.slope_one_ingredients.hIndependent2

theorem importedFixedDegreeInequalityProof : NumberFields.Bounded2.InequalityFixedDegree2 :=
    One.all_degrees_of_explicit_slope_one slopeOneProof

end ArithmeticCore.Flat
