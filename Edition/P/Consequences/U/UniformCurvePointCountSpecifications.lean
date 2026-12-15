/- Reading edition
Formulates uniform place count, affine zero count, small-height curve model, and number
field discriminant and bounded-height counting bounds, together with their high-level
implication specifications.
-/

module
public import P.Consequences.C.CurvePointCountingCorollaries
public import P.Consequences.D.DenseRelativeHeightReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds

def UniformPointCountBound (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K],
  IsCurveFunctionField F K → 2 ≤ genus2 F K → (points2 F K).encard ≤ G (genus2 F K + finrank ℚ F)

def BoundedModelOfManyPoints (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K],
  IsCurveFunctionField F K → 2 ≤ genus2 F K → G (genus2 F K) < (points2 F K).encard →
    ∃ (P : F[X][X]) (t y : K), importedIsModel P t y ∧ DegreeLe2 P (G (genus2 F K)) ∧
      height2 P ≤ G (genus2 F K + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def UniformAffineZeroCountBound (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (K : Type) [Field K]
  [Algebra F K] (P : F[X][X]) (t y : K), IsCurveFunctionField F K → 2 ≤ genus2 F K → importedIsModel P t y →
      DegreeLe2 P n → P.IsPrimitive →
    {p : F × F | P.evalEval p.1 p.2 = 0}.encard ≤ G (n + finrank ℚ F)

def DiscriminantAndHeightCountBound (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (T : Set F) (H : ℝ), IntermediateField.adjoin ℚ T = ⊤ → 0 ≤ H → (∀ x ∈ T, StatementData.ht x ≤ H) →
    Real.log |(discr F : ℝ)| ≤ G (finrank ℚ F) * (1 + H)) ∧
  ∀ H : ℕ, {x : F | StatementData.ht x ≤ H}.encard ≤ G (finrank ℚ F + H)

def DiscriminantNorthcottStatement : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → DiscriminantAndHeightCountBound G'

def QuantitativeIntegralAndThueBounds : Prop := ∀ G G' : ℕ → ℕ, IteratedLift 5 G G' →
  (UnrestrictedDenseHeightBound G → BoundedModelOfManyPoints G') ∧ (BoundedDegreeDenseHeightBound G →
      UniformPointCountBound G' ∧ UniformAffineZeroCountBound G')

end ArithmeticResults.Curves2
