/- Reading edition
Combines the auxiliary uniformity inputs to transfer any uniform degree bound to the
corresponding imported degree bound.
-/

import P.Arithmetic.S.SerreUniformityConstants
import P.Consequences.S.SubgroupDichotomiesToPrimeReduction
import P.Consequences.A.ApproximationToWeightedPrimeEstimate
import P.Consequences.D.DiscriminantBoundByRadicalAndDegree
import P.Consequences.C.CartanTraceWitnessConstruction
import P.Consequences.F.FrameExistenceForCartanNormalizerCurves
import P.Consequences.D.DiscriminantInertiaMovesEmbedding
import P.Consequences.F.FrameMatrixPowerCondition
import P.Consequences.D.DiscriminantRadicalEstimateAssembly
import P.Consequences.U.UniformPrimeBoundFromHeightEstimates

namespace ArithmeticCore.EllipticCurves.UniformityBounds

open ArithmeticResults.DegreeTheory

theorem transfer_uniform_degree_bound (B : ℕ → ℕ) (hB : stableCyclicTorsionBound B) : serreUniformityStatement (importedDegreeBound B) :=
  serre_uniformity_of_inputs prime_reduction_of_subgroup_cases log_discr_le_radical_and_degree uniform_prime_bound_of_estimates
    weighted_prime_bound_of_approximation exists_cartan_trace_witnesses exists_frame_of_cartan_hypotheses
        frame_matrix_power_condition exists_inertia_moving_embedding
    discr_radical_bound_of_frame_estimates B hB

end ArithmeticCore.EllipticCurves.UniformityBounds
