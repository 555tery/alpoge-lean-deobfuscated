/- Reading edition
Defines an explicit Ackermann bound, the growth functions supporting three arithmetic
estimates and the properties holding above their iterated jumps.
-/

module
public import P.Vojta.E.ExplicitAckermannArithmeticBounds

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

def ackermannStartingBound (b : ℕ) : ℕ := ack (4 * b + 21) (b + 5)

def ArithmeticStartingBounds (A : ℕ → ℕ) : Prop :=
  Good A ∧ HoldsAbove A WeakArithmeticEstimates ∧ HoldsAbove A Local2 ∧ HoldsAbove A fun G => CoordinateRowTransformBound G fun _ => True

def HoldsAboveArithmeticJumps (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ A : ℕ → ℕ, ArithmeticStartingBounds A → HoldsAbove (jump2^[k] A) P

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
