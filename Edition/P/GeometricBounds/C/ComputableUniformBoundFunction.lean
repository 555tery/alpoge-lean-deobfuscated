/- Reading edition
Defines an explicit bound function by iterating a jump operator twenty-four times on an
Ackermann seed and states that it is computable and controls all uniform bounds.
-/

import P.GeometricBounds.U.UniformExplicitBoundStatements
import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

namespace ArithmeticCore.MilnorWood2

def ackermannBound3 : ℕ → ℕ := V.Vojta.jump2^[24] fun b => ack (4 * b + 21) (b + 5)

def ComputableUniformBound : Prop :=
  Computable ackermannBound3 ∧ ∀ g d : ℕ, d ≤ g → AllUniformBounds d g (1 / (g + 1)) (ackermannBound3 g)

end ArithmeticCore.MilnorWood2
