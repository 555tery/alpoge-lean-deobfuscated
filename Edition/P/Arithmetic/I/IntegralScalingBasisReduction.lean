/- Reading edition
Applies the auxiliary estimate assembly to established component results, including
monotonicity of basis sizes, to obtain basis reduction from integral scaling.
-/

import P.Arithmetic.I.IntegralScalingBasisReductionAssembly
import P.Arithmetic.U.UniformDenominatorsForAdmissibleVectors
import P.Arithmetic.I.IntegralityImpliesFiniteness
import P.Arithmetic.M.MinimaBasisFromLocalFiniteness
import P.Arithmetic.A.ArchimedeanSizeProperties
import P.Arithmetic.S.SuccessiveMinimaBasisMonotonicity
import P.Arithmetic.M.MinimaUpperBoundsFromHouseEstimates
import P.Arithmetic.S.SuccessiveMinimaLogSumAssembly

namespace ArithmeticCore.FixedDegree2

theorem fixed_degree_main_theorem : BasisReductionFromIntegralScaling :=
  assemble_auxiliary_estimates local_lattice_denominator_bound bounded_admissible_finite_of_denom
      exists_minima_basis_of_finiteness archimedean_size_properties
    minima_basis_sizes_monotone minima_upper_bound_of_house_bound minima_log_sum_bound

end ArithmeticCore.FixedDegree2
