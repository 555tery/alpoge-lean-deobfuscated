/- Reading edition
Combines the ten established local degree, symmetry, support, filtration and Busemann
estimates into a single proposition.
-/

import P.ExplicitBounds.S.SupportStepByPrimeAveraging
import P.ExplicitBounds.L.LocalDegreeRenamingInvariance
import P.ExplicitBounds.A.AdjustedDegreeMetricAndBoxBounds
import P.ExplicitBounds.J.JoinDefectsAwayFromOnePrime
import P.ExplicitBounds.I.IntegerFiltrationIntervalRemoval
import P.ExplicitBounds.B.BusemannBoxSumComparison

namespace ArithBounds.LocalDegreeBounds

theorem local_degree_estimates : LocalDegreeEstimates :=
  ⟨support_step_bound, renaming_invariance, local_lipschitz_bounds, indicator_and_box_sum_bounds, adjusted_degree_join_meet_bound,
    interval_removal_bounds, shifted_relation_bounds, shifted_relation_invariance, busemann_box_sum_lower_bound,
        scaled_busemann_gap_bound⟩

end ArithBounds.LocalDegreeBounds
