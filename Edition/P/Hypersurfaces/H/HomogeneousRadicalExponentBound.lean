/- Reading edition
Shows that if n homogeneous polynomials of positive degree e have every variable in their
radical, then each variable raised to (n·e+1)ⁿ already lies in their ideal.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates
import P.Hypersurfaces.E.EffectiveNilpotenceInHomogeneousIdeals

set_option autoImplicit false
namespace SmoothHypersurfaces2.Vojta

theorem var_pow_mem_span_of_radical : UniformIdealPowerBound := fun n e L _ P he hP h i => by
  simpa only [Fintype.card_fin] using D_one_le_D.bounded_pow_x_mem_span he P hP h i

end SmoothHypersurfaces2.Vojta
