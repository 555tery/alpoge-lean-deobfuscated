/- Reading edition
Defines a quadratic lift from a dyadic square decomposition and formulates sufficient
conditions for dyadic complex existence and transfer of derivation flows.
-/

import P.Arithmetic.D.DyadicValuationComplexConditions
import P.Arithmetic.A.AtlasAndRadiusGraphReductions

noncomputable section
namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

section
variable {F : Type} [Field F] (t : F) (A B C : F → F)
def SquareDecompositionBounds (w : Valuation F Γ) : Prop := ∀ g, w (A g ^ 2) ≤ w g ∧ w (t * B g ^ 2) ≤ w g ∧ w (C g) ≤ w g
def lift (δ : F → F) (g : F) : F := A g ^ 2 * t * B g ^ 2 +
  ((δ g - 2 * A g * δ (A g) - 2 * t * B g * δ (B g) - B g ^ 2 * δ t) / 2 - C g - δ (C g)) ^ 2
end

def ExistsControlledSquareDecomposition : Prop := Over fun p _ F _ _ D => p = 2 → ∀ z c η Φ (H : Hypotheses2 D z c),
    IsIntegralAnnulusPresentation z c η Φ → H.IsAdapted3 η →
  HasCoprimeRationalUnitFactorization z c η → ∀ a, InOpenDiscOrAnnulus c a ∨ a = 0 → ∃ A B C : F → F,
    (∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g) ∧
    (∀ ρ, AdmissibleRadius c a ρ → SquareDecompositionBounds (z - algebraMap _ F a) A B C (H.v a ρ)) ∧
    (InOpenDiscOrAnnulus c a → SquareDecompositionBounds (z - algebraMap _ F a) A B C (H.u a)) ∧
    ∀ b g, InOpenDiscOrAnnulus c b → H.u b g ≤ 1 → H.u b (A g) ≤ 1 ∧ H.u b (B g) ≤ 1 ∧ H.u b (C g) ≤ 1
def QuadraticCorrectionBoundsOfLift : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (w : Valuation F Γ) (δ : F → F) (t : F) (A B C : F → F), w 2 < 1 → IsApproximateDerivation2 2 w δ → Odd (secondaryOrder (w t)) →
  (∀ g, g = A g ^ 2 + t * B g ^ 2 + 2 * C g) → SquareDecompositionBounds t A B C w → QuadraticCorrectionBounds w δ (lift t A B C δ)
def DyadicComplexFromVanishingAtlas : Prop := Over fun p _ _ _ _ D => p = 2 → ∀ l (A : SquareStepRayCover l D),
    A.HasAdmissibleFactorizations → RegularDerivationWithConstantKernel D → DyadicComplexExistence D

def DyadicComplexFromGraphAndLift : Prop := LabeledRadiusGraphExistence → ExistsControlledSquareDecomposition →
    QuadraticCorrectionBoundsOfLift → DyadicComplexFromVanishingAtlas
def DyadicTransferFromModelAndAtlases : Prop := padicApproximateLogExists → NormalizedWeierstrassModelTransfer →
    DerivationFlowFromSmoothCubic → UnitDiscriminantAtlasWithChartData → LargeParameterAtlasWithChartData →
    DyadicComplexFromVanishingAtlas → DyadicFlowAndComplexTransfer

end ArithmeticCore.DiophantineExamples
