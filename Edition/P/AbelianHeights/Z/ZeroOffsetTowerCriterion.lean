/- Reading edition
Defines the statement that bounding pairs satisfying a given compatibility condition yield
the derived tower bound with a zero offset function.
-/

module
public import P.AbelianHeights.S.SeparatingReductionEffectiveBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

def towerBoundZeroOffset : Prop :=
  ∀ T C : ℕ → ℕ, ordinaryVanishingBounds T C →
    wittVanishingBounds (wittDeltaExponentBound T) (wittMultiplierWeightBound T C)
      (fun _ _ => 0)

end ArithmeticCore.AbelianHeights2
