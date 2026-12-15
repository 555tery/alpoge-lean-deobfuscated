/- Reading edition
Combines a weighted vanishing criterion with translation invariance of the analytic zero
set to obtain lower bounds on weighted orders at the specified translates.
-/

import Mathlib
import P.AdditionalResults.P.ProjectedDerivationIdealFiltration
import P.AdditionalResults.A.AnalyticStabilizerTranslation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod

theorem weighted_order_bound_at_translates : Z.TranslatedTaylorWeightedOrderBound :=
    weighted_vanishing_of_setup zero_set_stable_under_translation

end CyclicIsogenyBounds.PeriodMethod
