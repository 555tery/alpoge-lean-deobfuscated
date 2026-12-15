/- Reading edition
Combines height, discriminant, ramification, and image estimates to rule out p greater
than A⁶⁰⁰ when A is at least 10³⁰d⁷.
-/

module
public import P.Consequences.H.HeightBoundFromRamificationEstimates
public import P.Consequences.L.LargeParameterHeightContradiction

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open Real

theorem false_of_large_prime_height_bounds {p A d h P R D : ℝ} (hd : 1 ≤ d) (hA : 10 ^ 30 * d ^ 7 ≤ A)
    (hp : A ^ 600 < p) (hh : 0 ≤ h) (hHeightBound4 : h + 1 ≤ 3600 * (1 + A * (1 + D)) * log p)
    (hdisc : D ≤ d * R + d ^ 2 * log d)
    (hRam : R ≤ log (6 * p) + d * P + 2 * d ^ 2 * log p +
      10 ^ 33 * d ^ 6 * (h + log p ^ 3) / p ^ (1 / 4 : ℝ))
    (hUpperEstimate : P ≤ 2 / (p + 1) * h + 80) (himage : p ≤ 10 ^ 700 * (d + h) ^ 120) : False :=
  false_of_height_and_image_bounds hd hA hp hh (height_le_of_ramification_estimates hd hA hp hh hHeightBound4
      hdisc hRam hUpperEstimate) himage

end ArithmeticResults.DegreeTheory
