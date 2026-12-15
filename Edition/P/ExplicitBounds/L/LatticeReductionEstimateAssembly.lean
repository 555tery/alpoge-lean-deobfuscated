/- Reading edition
Combines shifted relation, degree, exceptional prime, lattice reduction and Gaussian step
estimates into a single conjunction.
-/

import P.ExplicitBounds.W.WeightedShiftedRelationInequalities
import P.ExplicitBounds.R.ReductionErrorsForLatticeExpressions
import P.ExplicitBounds.G.GaussianFiltrationStepStability

noncomputable section

namespace ArithBounds.LatticeReductionBounds

theorem lattice_reduction_estimates : LatticeReductionEstimates :=
  ⟨shifted_relation_range, shifted_relation_triangle, join_defect_degree_bounds, expression_degree_bound,
    summable_exceptional_prime_bound, finite_exceptional_prime_bound, expression_defect_prime_bound,
        reduction_join_meet_bounds, expression_reduction_bound,
    expression_reduction_prime_bound, gaussian_tail_lipschitz, gaussian_step_value, gaussian_step_distance_bound,
    reduced_gaussian_step_distance_bound⟩

end ArithBounds.LatticeReductionBounds
