/- Reading edition
Assembles many previously proved reductions into the main statement that every admissible
number field datum admits a compatible model satisfying the bound with constant 2000.
-/

import P.NumberFields.A.ArithmeticModelExistenceFromBasisBoundsPart2
import P.NumberFields.S.StepDimensionDifferenceLowerBoundPart2
import P.NumberFields.C.CoprimeFrobeniusLiftRelationBoundsPart2
import P.NumberFields.E.ExplicitScaledShiftLeftInversePart2
import P.NumberFields.F.FiberReductionDistanceEstimatesPart2
import P.NumberFields.A.AdaptedFiberEvaluationIdentitiesPart2
import P.NumberFields.C.CoprimeSymmetricPowerBasisChangePart2
import P.NumberFields.P.PrimeSelectionForLogNormApproximationPart2
import P.NumberFields.N.NormCoprimalityAndLogEstimatesPart2
import P.NumberFields.C.CongruenceValuationRelationBoundsPart2
import P.NumberFields.P.PowerSubmoduleTowerLowerBoundPart2
import P.NumberFields.S.ShiftMatrixAdjustedDegreeEstimatePart2
import P.NumberFields.C.CoprimeEvaluationLocalHeightPart2
import P.NumberFields.L.LocalValueAsDegreeSumPart2
import P.NumberFields.L.LocalHeightAdditivityAndSectionsPart2
import P.NumberFields.B.BinaryRowOperatorContainmentPart2

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

theorem bounded_slope_component : jetExtensionStatement :=
  jet_extension_of_jet_reduction arithmetic_model_exists (arithmetic_reduction_estimates_holds
      local_value_eq_neg_sum_degree adjusted_degree_section_bound
    (shift_degree_reduction exists_coprime_eval_basis_change exists_shift_matrix_scaled_left_inv)
        (local_height_bound exists_coprime_eval_basis_change) adapted_fiber_identities
    (coprime_congruence_bound tower_rel_lower_bound sum_rel_lift_le_of_pairwise_coprime eval_lift_le_weighted_sup
        exists_prime_log_norm_approximation step_dim_positive_part_sum_lower_bound adapted_fiber_identities)
        fiber_reduction_estimates)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
