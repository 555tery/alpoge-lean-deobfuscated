/- Reading edition
Assembles many previously proved reductions into the main statement that every admissible
number field datum admits a compatible model satisfying the bound with constant 2000.
-/

import P.NumberFields.A.ArithmeticModelExistenceFromBasisBounds
import P.NumberFields.S.StepDimensionDifferenceLowerBound
import P.NumberFields.C.CoprimeFrobeniusLiftRelationBounds
import P.NumberFields.E.ExplicitScaledShiftLeftInverse
import P.NumberFields.F.FiberReductionDistanceEstimates
import P.NumberFields.A.AdaptedFiberEvaluationIdentities
import P.NumberFields.C.CoprimeSymmetricPowerBasisChange
import P.NumberFields.P.PrimeSelectionForLogNormApproximation
import P.NumberFields.N.NormCoprimalityAndLogEstimates
import P.NumberFields.C.CongruenceValuationRelationBounds
import P.NumberFields.P.PowerSubmoduleTowerLowerBound
import P.NumberFields.S.ShiftMatrixAdjustedDegreeEstimate
import P.NumberFields.C.CoprimeEvaluationLocalHeight
import P.NumberFields.L.LocalValueAsDegreeSum
import P.NumberFields.L.LocalHeightAdditivityAndSections
import P.NumberFields.B.BinaryRowOperatorContainment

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
