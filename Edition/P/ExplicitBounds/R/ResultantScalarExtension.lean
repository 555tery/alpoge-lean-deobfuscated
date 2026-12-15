/- Reading edition
Shows the resultant-type companion form of a monic polynomial and another commutes with
extending scalars along a field algebra map.
-/

import P.ExplicitBounds.P.PlaneCurveChartDefinitions
import P.ExplicitBounds.A.AdjoinRootNormBaseChange

noncomputable section
namespace ArithBounds.EffectiveMordell2.PlaneCurveChart
open ArithmeticCore
open D Polynomial

variable {F : Type} [Field F]

theorem map_upper_companion (L : Type) [Field L] [Algebra F L] {G : (BinaryPolynomial F)[X]} (hG : G.Monic) (H :
    (BinaryPolynomial F)[X]) :
    MvPolynomial.map (algebraMap F L) (normInAdjoinRoot G H) = normInAdjoinRoot (lift L G) (lift L H) :=
  map_norm_adjoin_root (MvPolynomial.map (algebraMap F L)) hG H

end ArithBounds.EffectiveMordell2.PlaneCurveChart
