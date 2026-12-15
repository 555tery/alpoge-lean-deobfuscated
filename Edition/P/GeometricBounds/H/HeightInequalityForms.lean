/- Reading edition
Defines height inequalities for number field points outside exceptional sets with
degree-dependent error terms, a normalization of tuples to start with 0 and 1, and
statements deriving uniform height bounds.
-/

import P.GeometricBounds.D.DivisorialLogJacobianPipelineSpec
import P.GeometricBounds.U.UniformArithmeticBoundReductions

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
open NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticModel

variable (G G' : ℕ → ℕ)

def HeightInequalityForm (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (g d : ℕ) (X :
    DifferentialFieldPresentation d), X.StructuralData g X.y →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (d + 2) → F), Function.Injective y → Specialises2 X.y y →
    Exceptional2 (e g (finrank ℚ F)) (y ∘ X.T) ∨ (1 - 2 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
      primeSum2 (collisionPlaces y) / finrank ℚ F + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def DegreeDependentHeightBound : Prop := HeightInequalityForm (fun g r => G (g + r)) fun g r L => L / r + G (g + r)

def PolylogDegreeHeightBound : Prop := HeightInequalityForm (fun g _ => G g) fun g r L => G g * (L / r + (1 + Real.log r) ^ G g)

def QuantitativeMatrixDescent : Prop := ∀ (g d : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (d + 2) → F), d + 2 ≤ g →
  Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ (s : ℕ) (X : DifferentialFieldPresentation d), g ≤ s ∧
      G^[9] s ≤ G' g ∧ X.StructuralData s X.y ∧
    Specialises2 X.y y ∧ ¬ Exceptional2 (G^[9] s) (y ∘ X.T)

def NormalizedTupleExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (y : Fin d → F), Function.Injective y →
  diffHeight2 y = 0 ∨ ∃ (d' : ℕ) (y' : Fin (d' + 2) → F), d = d' + 2 ∧ Function.Injective y' ∧ y' 0 = 0 ∧ y' 1 = 1 ∧
    collisionPlaces y' = collisionPlaces y ∧ diffHeight2 y ≤ logHeight y' + finrank ℚ F

def TowerHeightBound : Prop := charZeroPolynomialStatement → JacobianStatement → LogJacobianBounds.DualDerivationsExist2 →
    LogJacobianBounds.DerivationBasisExtensionality →
  ∀ G, Good G → Size2.BoxEstimates G → QuantitativeMatrixDescent G (jump2 G)
def UniformBoundFromDegreeForm : Prop := FinitePlaceFacts → NormalizedTupleExists → ∀ G G₁ G', Good G →
    Lift G₁ G' → QuantitativeMatrixDescent G G₁ →
  DegreeDependentHeightBound G → UniformBoundsAtReciprocalSucc UniformDifferenceHeightBound G'
def NormalizedBoundFromPolylogForm : Prop := FinitePlaceFacts → NormalizedTupleExists → ∀ G G₁ G', Good G →
    Lift G₁ G' → QuantitativeMatrixDescent G G₁ →
  PolylogDegreeHeightBound G → UniformBoundsAtReciprocalSucc (fun d _ => NormalizedDifferenceHeightBound d) G'

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
