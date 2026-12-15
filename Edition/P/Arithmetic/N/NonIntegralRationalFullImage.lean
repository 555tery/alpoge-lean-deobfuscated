/- Reading edition
Uses that a non-integral j-invariant excludes complex multiplication to prove rational
elliptic curves with non-integral j have full mod p image for primes beyond the explicit
bound.
-/

import P.Arithmetic.F.FullImageProofAssembly
import P.Consequences.N.NonintegralJCriterionAndCMExamplePart3

namespace ArithmeticCore.EllipticCurves.SimplifiedThreshold

open ArithmeticResults ArithmeticCore.ExtendedVars.RationalPlaces

theorem non_integral_j_no_cm : NonintegralJAndCMExample := nonintegral_j_and_cm_example

theorem prime_three_mod_four_condition : GaussianCurveCartanImage :=
    consequence_of_torsion_product_identity torsion_product_identity_holds

theorem full_image_non_integral_j (W : WeierstrassCurve ℚ) (p : ℕ) (hΔ : W.Δ ≠ 0)
    (hj : ¬ IsIntegral ℤ (jInv2 W)) (hp : p.Prime) (hB : bound 1 1 < p) : GaloisImageIsGL W p :=
  full_image_rational_bound W p hΔ (non_integral_j_no_cm.1 ℚ W hΔ hj) hp hB

end ArithmeticCore.EllipticCurves.SimplifiedThreshold
