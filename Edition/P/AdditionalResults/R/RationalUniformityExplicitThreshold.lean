/- Reading edition
Specializes two results at k = 150 and l = 161. For primes strictly above 2^(2^161), the
first gives full Galois image over ℚ for non-CM elliptic curves. The second compares
curves with compatible torsion actions.
-/

import P.AdditionalResults.R.RationalTorsionUniformityStatements
import P.Arithmetic.R.RationalSerreUniformityThreshold

open ArithmeticCore.EllipticCurves.UniformityBounds

theorem ArithmeticCore.EllipticCurves.UniformityBounds.rational_torsion_bounds {k l : ℕ} (hk : 12 * 5 + 90 = k) (hl : k + 11 = l) :
    serreUniformityOverRat (2 ^ 2 ^ l) ∧ torsionComparisonOverRat (2 ^ 2 ^ l) :=
  rational_uniformity_and_curve_relation hk hl

theorem serre_uniformity_over_rat : serreUniformityOverRat (2 ^ 2 ^ 161) :=
  (rational_torsion_bounds (k := 150) (l := 161) (by norm_num) (by norm_num)).1

theorem torsion_comparison_over_rat : torsionComparisonOverRat (2 ^ 2 ^ 161) :=
  (rational_torsion_bounds (k := 150) (l := 161) (by norm_num) (by norm_num)).2
