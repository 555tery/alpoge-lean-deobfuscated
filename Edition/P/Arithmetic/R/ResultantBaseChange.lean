/- Reading edition
Proves that mapping the coefficients of the resultant along a field extension agrees with
taking the resultant of the base-changed chart polynomials.
-/

import P.Arithmetic.P.PlaneCurveShearChart
import P.Arithmetic.A.AdjoinRootNormBaseChange

noncomputable section
namespace ArithmeticCore.ControlledApproximation.heights
open D Polynomial

variable {F : Type} [Field F]

theorem map_upper_companion (L : Type) [Field L] [Algebra F L] {G : (BinaryPolynomial F)[X]} (hG : G.Monic) (H : (BinaryPolynomial F)[X]) :
    MvPolynomial.map (algebraMap F L) (normInAdjoinRoot G H) = normInAdjoinRoot (lift L G) (lift L H) :=
  map_adjoin_root_norm_mk (MvPolynomial.map (algebraMap F L)) hG H

end ArithmeticCore.ControlledApproximation.heights
