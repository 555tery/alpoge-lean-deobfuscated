/- Reading edition
Combines the two-torsion field degree estimate and auxiliary height inequalities to reduce
the order or j-height alternative to frame existence, radical bounds, and discriminant
estimates.
-/

import Mathlib
import P.AdditionalResults.L.LegendreHeightAndOrderDichotomy
import P.AdditionalResults.S.SubgroupBaseChangeAndSplittingDegree
import P.AdditionalResults.A.AdicRamificationAndRadicalMonotonicity
import P.AdditionalResults.R.RadicalFormulaAndWittHenselDescent
import P.AdditionalResults.L.LegendreJInvariantHeightBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.F

theorem main_theorem_F : CyclicIsogenyBounds.F.IntegralScalingHeightBound :=
  CyclicIsogenyBounds.F.order_or_j_height_reduction CyclicIsogenyBounds.F.two_torsion_field_degree_bound CyclicIsogenyBounds.G.weighted_radical_monotonicity CyclicIsogenyBounds.G.normalized_log_radical_formula CyclicIsogenyBounds.G.legendre_j_height_bound

end CyclicIsogenyBounds.F
