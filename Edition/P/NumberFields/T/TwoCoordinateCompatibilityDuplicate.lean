/- Reading edition
Restates the two-coordinate level compatibility result as an assembly of ten component
lemmas, mirroring the main version of this file in a second project copy.
-/

import P.NumberFields.T.TwoCoordinateLevelCompatibility
import P.NumberFields.I.IntegralRowsAndCrossLevelGradings
import P.NumberFields.C.CoordinateGradingsAndPrimeFiltrations
import P.NumberFields.S.ShearEstimatesAndBlockTorusAssembly
import P.NumberFields.S.StandardPairReductionForTeichmullerRows
import P.NumberFields.C.ColumnTorusCompatibilityUnderRenaming
import P.NumberFields.W.WittFrameGradingsFromOrbitLines

namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields

theorem two_coordinate_level_compatibility : TwoCoordinateLevelCompatibility :=
  two_coordinate_compat_of_estimates integral_row_level_compatibility cross_level_gradings_of_renaming
      coordinate_gradings_commute sheared_coordinate_cancellation sheared_coordinate_prime_filtration
      preliminary_estimates_of_level_bounds
    two_coordinate_rows_of_standard_pair column_torus_compatibility_rename coordinate_filtration_renaming

end ArithmeticCore.NumberFields.AuxiliaryEstimates
