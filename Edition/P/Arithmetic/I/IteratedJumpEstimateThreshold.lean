/- Reading edition
Defines when a property holds above the result of applying a fixed number of jumps to
every growth function satisfying an additional hypothesis.
-/

module
public import P.Vojta.E.ExplicitAckermannArithmeticBounds

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta

def HoldsAboveIteratedJump (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, Good G → EffectivePrimeSelectionBound G →
    HoldsAbove (jump2^[k] G) P

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
