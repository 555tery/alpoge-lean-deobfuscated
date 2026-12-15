/- Reading edition
Combines shear and Witt translation estimates with embedded coordinate compatibility, last
digit agreement and uniform model bounds to derive block torus approximation from level
compatibility.
-/

import P.NumberFields.B.BlockTorusReductionToWittTranslation
import P.NumberFields.A.AffineTorusApproximationViaShears
import P.NumberFields.O.OddPrimeTorusPairApproximation
import P.NumberFields.W.WittTranslationByTorusProducts
import P.NumberFields.E.EmbeddedCoordinatePairTorusCompatibility
import P.NumberFields.E.EmbeddedPairLastDigitFiltration
import P.NumberFields.D.DisjointCoordinateBlockTorusConstruction

namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields

theorem block_torus_of_level_compatibility : BlockTorusOfLevelCompatibility :=
  block_torus_of_translation_estimates affine_torus_approx_of_column_compat torus_pair_approximation_of_shears
      witt_translation_approximation embedded_coord_pair_compatibility embedded_pair_last_digit_agreement
    block_torus_of_uniform_models

end ArithmeticCore.NumberFields.AuxiliaryEstimates
