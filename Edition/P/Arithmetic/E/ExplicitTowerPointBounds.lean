/- Reading edition
Defines the conjunction of three explicit bound statements, each instantiated with a
height-three tower function of a polynomial in g, such as 10²³(g+1)⁶⁰ or 10²⁶(g+1)³⁰.
-/

import P.NumberFields.F.FiveExplicitHeightBounds
import P.AdditionalResults.E.ExplicitAbcTowerBounds

namespace ArithmeticCore.PointBounds2
open StatementData (expTower)
open NumberFields.Constants2.ExplicitInequalities2

def TowerBoundInstances : Prop := (PeriodHeightTruncatedCountBound fun g => expTower 3 (10 ^ 23 * (g + 1) ^ 60)) ∧
  (HomogeneousHypersurfaceHeightBound fun g => expTower 3 (10 ^ 26 * (g + 1) ^ 30)) ∧ TupleHeightConductorBound fun g => expTower 3 (10 ^ 26 * (g + 1) ^ 30)

end ArithmeticCore.PointBounds2
