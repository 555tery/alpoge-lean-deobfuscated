/- Reading edition
Combines discriminant and logarithmic estimates with a height bound to derive a
conditional order estimate and its explicit specialization for cyclic isogenies.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.E.ExplicitIsogenyOrderConstants
import P.AdditionalResults.D.DiscriminantPrimeAndLogEstimates
import P.AdditionalResults.F.FromSpecializationToIsogenyOrder
import P.AdditionalResults.E.ExplicitIsogenyHeightEstimate

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.ExplicitBoundsAndTwoVarietyInputs

theorem order_or_j_height_bound : CyclicIsogenyBounds.OrderOrJHeightBound :=
    order_or_j_height_bound2 CyclicIsogenyBounds.F.discriminant_prime_and_log_bounds

theorem conditional_isogeny_order_bound : CyclicIsogenyBounds.ConditionalIsogenyOrderBound :=
    conditional_isogeny_order_bound2 CyclicIsogenyBounds.F.discriminant_prime_and_log_bounds

theorem explicit_isogeny_order_bound : CyclicIsogenyBounds.ExplicitIsogenyOrderBound :=
    CyclicIsogenyBounds.explicit_order_bound_of_height_bound conditional_isogeny_order_bound explicit_isogeny_height_bound

end CyclicIsogenyBounds.ExplicitBoundsAndTwoVarietyInputs
