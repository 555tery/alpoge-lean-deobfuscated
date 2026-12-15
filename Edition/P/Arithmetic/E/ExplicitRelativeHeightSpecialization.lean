/- Reading edition
Defines an explicit relative height inequality for extensions of number fields and derives
its specialization to the rational base field using the rational discriminant.
-/

import P.Arithmetic.S.StageChainSmallTangentRelations

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2 ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht logarithmicRadical2)

def RelativeHeightInequality (r n C B : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F]
  [NumberField F]
  [Algebra k F], finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical2 x + Real.log |(discr F : ℝ)| / finrank ℚ F) + C *
      logDegreeDiscScale B k

def ExplicitRelativeHeightInequality2 : Prop := ∀ r n : ℕ,
  RelativeHeightInequality r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
    (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def RelativeHeightInequalityReduction : Prop := heightScaleProperties → GrowthIterationProperties → RegularStateReduction → (∀ d, zeroDimHeightBound d (importedProjectiveLevelBound d
  3)) →
  charpolyCoeffHeightComparison → HeightComparison → ExplicitRelativeHeightInequality2

theorem sharp_fixed_degree_of_relative (h : ExplicitRelativeHeightInequality2) : SharpInequalityFixedDegree2 := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [logDegreeDiscScale, logRootDiscriminant, discr_rat] using this

end ArithmeticCore.FixedDegree2
