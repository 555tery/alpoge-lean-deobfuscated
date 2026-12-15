/- Reading edition
Combines auxiliary estimates for saturated filtrations to derive the two-row bound from
the row Gram bound.
-/

import P.NumberFields.T.TwoShearsPrimePowerIdentityPart2
import P.NumberFields.A.AdjacentLevelBlockGramIdentitiesPart2
import P.NumberFields.C.ConeDistanceFromGramConstraintsPart2
import P.NumberFields.A.AdjacentLevelRowBoundSpecializationPart2
import P.NumberFields.T.TwoInputInterpolationTailBoundPart2
import P.NumberFields.W.WittShearResidueReductionPart2

namespace ArithmeticCore.NumberFields

theorem two_row_bound_of_row_gram_bound : TwoRowBoundOfRowGramBound :=
  AuxiliaryEstimates.SaturatedFiltration.interpolation_bound_of_two_shears
      AuxiliaryEstimates.SaturatedFiltration.adjacent_shears_box_eq_prime_power
      AuxiliaryEstimates.SaturatedFiltration.adjacent_level_gram_identities
      AuxiliaryEstimates.SaturatedFiltration.scaled_distance_bound_of_gram
    AuxiliaryEstimates.SaturatedFiltration.adjacent_gram_bound_of_row_bound AuxiliaryEstimates.SaturatedFiltration.residue_interp_dist_box_le_tail

end ArithmeticCore.NumberFields
