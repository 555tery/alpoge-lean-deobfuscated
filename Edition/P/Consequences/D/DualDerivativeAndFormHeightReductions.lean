/- Reading edition
Defines height bounds for factorial-normalized derivatives of dual basis elements and
reductions connecting these estimates to specialized form coefficient heights.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

def NormalizedDualDerivativeHeightBound (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : IntegralBasisData F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : points2 F K), BoundedSmoothModel 𝓑 P₀ y g H →
    IsGoodPoint 𝓑 y H O → ∀ l (k : ℕ), ht (residueValue O (𝓑.D^[k] (𝓑.dual l)) / k.factorial) ≤ G (g + k) * (1 + H)

def DualDerivativeHeightReduction : Prop := PlaceResidueProperties → ∀ G G' : ℕ → ℕ, Lift G G' →
    FunctionArithmeticAndValueBounds G → NormalizedDualDerivativeHeightBound G'

def SpecializedFormHeightReduction : Prop := PlaceResidueProperties → ∀ G G' : ℕ → ℕ, Lift G G' →
    FunctionArithmeticAndValueBounds G → NormalizedDualDerivativeHeightBound G →
  SpecializedFormCoefficientHeight G'

end ArithmeticResults.Curves2
