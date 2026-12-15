/- Reading edition
Combines Teichmüller expansions, Witt frame completion and auxiliary constructions to
derive existence of orbit line data from existence of orbit point data.
-/

import P.NumberFields.O.OrbitLinesFromOrbitPoints
import P.NumberFields.T.TeichmullerExpansionModuloPrimePowers
import P.NumberFields.Z.ZeroErrorFiltrationEquality
import P.NumberFields.Z.ZeroCoordinateApproximationCancellation
import P.NumberFields.G.GeometricClosureOfOrbitConditions
import P.NumberFields.T.TeichmullerWordSums
import P.NumberFields.O.OrbitPointCompatibilityProof
import P.NumberFields.O.OrbitLineBaseCase
import P.NumberFields.L.LineLawGeneratorMoveProof
import P.NumberFields.T.TorusApproximationOfCoordinateScaling
import P.NumberFields.S.SwapFixedLinePoints
import P.NumberFields.S.SwapCommutesWithCoordinateStabilizer
import P.NumberFields.S.SwapFixedTorusLimits
import P.NumberFields.P.PrimitiveVectorClosureCriterion

namespace ArithmeticCore.NumberFields
open AuxiliaryEstimates AuxiliaryEstimates.ProjectiveLineIndex

theorem orbit_lines_of_orbit_points : OrbitLinesOfOrbitPoints :=
  orbitLines_of_orbitPoints exists_teichmuller_expansion_mod_pow zero_distance_eq shift_cancellation
      over_closed_under_limits teichmuller_words_of_digits orbitPoint_eq_of_compatible orbit_line_base_case
      line_law_generator_move line_law_torus_move
    swap_fixes_line_zeta swap_commutes_of_fixes swap_fixes_torus_limit primitive_mem_of_closure_props

end ArithmeticCore.NumberFields
