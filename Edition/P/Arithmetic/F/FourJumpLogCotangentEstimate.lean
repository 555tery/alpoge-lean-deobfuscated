/- Reading edition
Establishes the logarithmic cotangent estimate for the fourth growth jump of the imported
Vojta constant and its degree adjusted counterpart.
-/

import P.Arithmetic.G.GeneratedCotangentEffectiveBounds
import P.Consequences.R.RestrictedHeightBoundFromBoxEstimates

namespace ArithmeticCore.Effective.LogCotangent2

open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2

theorem four_jump_log_cotangent_estimate :
    ArithmeticResults.LogCotangent2.UniformHeightConductorBound (ArithmeticCore.V.Vojta.jump2^[4] importedVojtaConst)
        (growthValue (ArithmeticCore.V.Vojta.jump2^[4] importedVojtaConst)) :=
  ArithmeticResults.LogCotangent2.restricted_height_bound_of_estimates _ _ ArithmeticCore.Effective.GeneratedCotangent2.four_jump_lift
    ArithmeticCore.Effective.GeneratedCotangent2.box_estimates_above_vojta_const Field.regularity_of_specialisation ArithmeticCore.EffectiveDiophantineBounds2.vojta_base_height_bound

end ArithmeticCore.Effective.LogCotangent2
