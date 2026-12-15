/- Reading edition
Supplies uniform Witt vanishing, a plane model and a height estimate for an S-integral
coordinate to obtain the Siegel bound for all field degrees.
-/

import P.Arithmetic.M.MordellSourceFromHeightBound
import P.Arithmetic.E.ExplicitExponentReductionForSiegel
import P.Arithmetic.A.AuxiliaryModelForSiegelBounds
import P.Arithmetic.M.ModelHeightBoundAssembly

namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds

theorem siegelProof : sourceSiegel := siegel_of_witt_and_model_estimates uniform_witt_vanishing_holds exists_siegel_model_of_generators s_integral_point_height_bound

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
