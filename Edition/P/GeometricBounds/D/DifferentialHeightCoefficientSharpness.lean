/- Reading edition
Defines differential height bounds with separate prime sum and discriminant coefficients
and formulates sharpness of each coefficient for specified genera and field degrees.
-/

import P.GeometricBounds.D.DifferentialHeightStatements

noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace ArithmeticCore.MilnorWood2.Algebra3

def WeightedDifferentialHeightBound (g r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E], finrank ℚ F ≤ r → ∀ (A : Subalgebra F F⸨X⸩) (S : Finset (FinitePlace F)), IsPointedCurve2 g A →
  (∀ w ∉ S, HasSmoothIntegralModel g A w.1) → ∀ m : ℕ, 0 < m → FormsLe2 m (extend2 A E) (m * finrank F E *
    (a * primeSum2 (S : Set (FinitePlace F)) + b * Real.log |(NumberField.discr F : ℝ)| + B))

theorem uniform_iff_weighted_height_bound (g r : ℕ) (ε B : ℝ) : UniformDifferentialHeightBound g r ε B ↔ WeightedDifferentialHeightBound g r (1 + ε) (1 + ε) B := by
  simp only [UniformDifferentialHeightBound, WeightedDifferentialHeightBound, mul_add (1 + ε)]

def RootsHeightSharp : Prop := ∀ a < (1 : ℝ), ∀ b B, ¬ WeightedDifferentialHeightBound 2 1 a b B

def DiscriminantCoefficientSharp : Prop := ∀ b < (1 : ℝ), ∀ a B,
  ¬ WeightedDifferentialHeightBound 2 2 a b B ∧ ∀ r, 2 ≤ r → ¬ WeightedDifferentialHeightBound (2 * r - 1) r a b B

end ArithmeticCore.MilnorWood2.Algebra3
