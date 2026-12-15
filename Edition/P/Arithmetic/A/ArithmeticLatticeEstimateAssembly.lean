/- Reading edition
Combines weighted relation inequalities, degree bounds, exceptional prime estimates,
reduction errors, and Gaussian filtration estimates into a single theorem.
-/

import P.Arithmetic.A.ArithmeticLatticeEstimatePackages
import P.Arithmetic.W.WeightedShiftedRelationBounds
import P.Arithmetic.D.DegreeBoundsAndExceptionalPrimeCounts
import P.Arithmetic.R.ReductionOfLatticeExpressions
import P.Arithmetic.S.ScaledGaussianTailLipschitzBound
import P.Arithmetic.G.GaussianFiltrationStepComparison

noncomputable section

namespace ArithmeticCore.E.Preliminaries

theorem arithmetic_lattice_estimates : arithmeticLatticeEstimates :=
  assemble_arithmetic_lattice_estimates weightedShiftedRelation_bounds weightedShiftedRelation_triangle
      degree_and_join_defect_bounds eval_degree_bound_of_pair_bounds exists_exceptional_primes_of_tsum
    exists_exceptional_primes_of_sum eval_defect_exceptional_primes reduction_sup_inf_dist_le
        eval_reduction_bound_of_sup_inf scaled_gaussian_tail_diff_le
    val_step_eq_scaled_gaussian_tail step_estimate_of_gaussian_tail_bounds

end ArithmeticCore.E.Preliminaries
