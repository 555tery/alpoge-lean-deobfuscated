/- Reading edition
Combines saturated filtration results to derive the row Gram bound under the block torus,
frame transport, combination and action hypotheses.
-/

import P.NumberFields.R.RowInterpolationByInputStability
import P.NumberFields.P.ProjectivePairingsToRowGramBound
import P.NumberFields.S.SaturatedFiltrationGramAndAdditivity
import P.NumberFields.E.EqualWeightRowShearInvariance
import P.NumberFields.S.ScaledDepthWeightInterpolation
import P.NumberFields.F.FrobeniusTeichmullerTransvectionStep
import P.NumberFields.D.DepthWeightWitnessTransport
import P.NumberFields.R.RowGramBoundByDepthDecomposition
import P.NumberFields.W.WittWordCongruenceViaDefectIdeals

namespace ArithmeticCore.NumberFields

theorem row_gram_bound_of_block_torus : RowGramBoundOfBlockTorus :=
  AuxiliaryEstimates.SaturatedFiltration.row_gram_bound_of_depth_reduction AuxiliaryEstimates.SaturatedFiltration.row_gram_bound_of_exact_inputs AuxiliaryEstimates.SaturatedFiltration.exact_row_bound_of_witness
    AuxiliaryEstimates.SaturatedFiltration.saturated_filtration_additivity
        AuxiliaryEstimates.SaturatedFiltration.saturation_of_equal_paired_weights
        AuxiliaryEstimates.SaturatedFiltration.scaled_depth_witness_of_pair_witness
        AuxiliaryEstimates.SaturatedFiltration.transvection_step_holds
    AuxiliaryEstimates.SaturatedFiltration.depth_witness_of_identity_frame AuxiliaryEstimates.packed_of_teichmuller_word_congr

end ArithmeticCore.NumberFields
