/- Reading edition
Defines the assertion that sufficiently many rational points yield a curve model of degree
at most 12g³ with height controlled by the field discriminant.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds

def SmallModelOfManyPoints (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K]
  [Algebra F K], IsCurveFunctionField F K → 2 ≤ genus2 F K → G (genus2 F K) < (points2 F K).encard →
    ∃ (P : F[X][X]) (t y : K), importedIsModel P t y ∧ DegreeLe2 P (12 * genus2 F K ^ 3) ∧
      height2 P ≤ G (genus2 F K + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def ModelHeightBounds2 : Prop := HasGaussianFiltrationModel modelDegreeBound → ∀ G G', Lift G G' →
    LargeHeightPointCountBound G → SmallModelAndPointExistence G →
  UnrestrictedDenseHeightBound G → SmallModelOfManyPoints G'

end ArithmeticResults.Curves2
