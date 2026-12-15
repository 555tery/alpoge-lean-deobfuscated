/- Reading edition
Combines Teichmüller expansions, Witt frame completion and auxiliary constructions to
derive existence of orbit line data from existence of orbit point data.
-/

import P.NumberFields.O.OrbitLinesFromOrbitPointsPart2
import P.NumberFields.T.TeichmullerExpansionModuloPrimePowersPart2
import P.NumberFields.Z.ZeroErrorFiltrationEqualityPart2
import P.NumberFields.Z.ZeroCoordinateApproximationCancellationPart2
import P.NumberFields.G.GeometricClosureOfOrbitConditionsPart2
import P.NumberFields.T.TeichmullerWordSumsPart2
import P.NumberFields.O.OrbitPointCompatibilityProofPart2
import P.NumberFields.O.OrbitLineBaseCasePart2
import P.NumberFields.L.LineLawGeneratorMoveProofPart2
import P.NumberFields.T.TorusApproximationOfCoordinateScalingPart2
import P.NumberFields.S.SwapFixedLinePointsPart2
import P.NumberFields.S.SwapCommutesWithCoordinateStabilizerPart2
import P.NumberFields.S.SwapFixedTorusLimitsPart2
import P.NumberFields.P.PrimitiveVectorClosureCriterionPart2

namespace ArithmeticCore.NumberFields
open AuxiliaryEstimates AuxiliaryEstimates.ProjectiveLineIndex

theorem orbit_lines_of_orbit_points : OrbitLinesOfOrbitPoints :=
  orbitLines_of_orbitPoints exists_teichmuller_expansion_mod_pow zero_distance_eq shift_cancellation
      over_closed_under_limits teichmuller_words_of_digits orbitPoint_eq_of_compatible orbit_line_base_case
      line_law_generator_move line_law_torus_move
    swap_fixes_line_zeta swap_commutes_of_fixes swap_fixes_torus_limit primitive_mem_of_closure_props

end ArithmeticCore.NumberFields
