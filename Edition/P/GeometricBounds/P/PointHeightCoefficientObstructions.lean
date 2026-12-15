/- Reading edition
Defines two assertions ruling out uniform point height bounds with coefficients below one
for the exceptional places or the field discriminant.
-/

import P.GeometricBounds.D.DifferentialHeightCoefficientSharpness

namespace ArithmeticCore.MilnorWood2.Algebra3

def ExceptionalPlaceCoefficientLowerBound : Prop := ∀ n : ℕ, 0 < n → ∀ a < (1 : ℝ), ∀ b B, ¬ WeightedDifferentialHeightBound (2 * n + 1 - n.gcd 4) 1 a b B

def DiscriminantCoefficientLowerBound : Prop := ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ∀ b < (1 : ℝ), ∀ a B, ¬ WeightedDifferentialHeightBound g r a b B

end ArithmeticCore.MilnorWood2.Algebra3
