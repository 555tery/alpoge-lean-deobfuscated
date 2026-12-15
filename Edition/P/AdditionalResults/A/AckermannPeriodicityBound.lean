/- Reading edition
Defines a uniform eventual periodicity statement using the explicit Ackermann bound ack
(20σ + 40) σ.
-/

import P.AdditionalResults.U.UniformEventualPeriodicityOfReturnTimes
set_option autoImplicit false

namespace ImportedFramework

def UniformGenerationBound : Prop := EffectiveCompactness.UniformEventualPeriodicity fun σ => ack (20 * σ + 40) σ

end ImportedFramework
