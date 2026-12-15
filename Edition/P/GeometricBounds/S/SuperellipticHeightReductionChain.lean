/- Reading edition
States place-by-place facts on root distance ratios, twisted good reduction and bad-place
conductor sums, then assembles these implications to derive superelliptic root height
bounds and integral point bounds from imported inputs.
-/

import P.GeometricBounds.S.SuperellipticHeightStatements
import P.GeometricBounds.A.AbcConsequenceAssembly

noncomputable section

open NumberField Height Module Polynomial

namespace ArithmeticCore.MilnorWood2.Curves2
open ArithmeticModel

def pairScoreBounds : Prop := ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (α : Fin d → E), 3 ≤ d → Function.Injective α →
  (∀ v, 1 ≤ placeSeparationRatio α v) ∧ {v | placeSeparationRatio α v ≠ 1}.Finite ∧ (d - 2 : ℝ) * localPairScore α ≤ d * diffHeight2 α

def twistedGoodReductionExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (f : F[X]), f.Monic → m ∣ f.natDegree →
  f.discr ≠ 0 → {w | ¬ HasTwistedGoodReduction m f w}.Finite ∧ ∀ w, HasTwistedGoodReduction m f w →
      ∃ (a b t : F) (g : F[X]), a ≠ 0 ∧ t ≠ 0 ∧
    g = C (t ^ m / a ^ f.natDegree) * f.comp (C a * X + C b) ∧ (∀ i, w (g.coeff i) ≤ 1) ∧ w g.discr = 1

def pairRatioAtGoodModel : Prop := ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (g : E[X]) (β : Fin d → E)
  (v : FinitePlace E), 3 ≤ d → g ≠ 0 → IsRootFactorization g β → (∀ i, v (g.coeff i) ≤ 1) → v g.discr = 1 →
    placeSeparationRatio β v = (v g.leadingCoeff)⁻¹

def conductorSumLowerBound : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (S : Set (FinitePlace F)) (u : FinitePlace E → ℝ), S.Finite → (∀ v, 0 ≤ u v) → (Function.support u).Finite →
  (∀ w ∈ S, ∃ t : F, t ≠ 0 ∧ w t < 1 ∧ ∀ v ∈ four_point_height_bound E {w}, -Real.log (v (algebraMap F E t)) ≤ u v) →
    finrank F E * primeSum2 S ≤ ∑ᶠ v, u v

def badPlaceSumBound : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d m : ℕ)
  (f : F[X]) (α : Fin d → E), 3 ≤ d → m ∣ d → Function.Injective α → f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
    primeSum2 {w | ¬ HasGoodReductionAt4 f w} ≤ primeSum2 {w | ¬ HasTwistedGoodReduction m f w} + localPairScore α / m / finrank F E

def discrImpliesTwistedReduction : Prop := DiscrRootFormula → twistedGoodReductionExists

def discrImpliesPairRatio : Prop := DiscrRootFormula → pairRatioAtGoodModel

def badPlaceBoundAssembly : Prop := DiscrRootFormula → FinitePlaceFacts → GoodReductionRootFacts → pairScoreBounds →
    twistedGoodReductionExists →
    pairRatioAtGoodModel → conductorSumLowerBound → badPlaceSumBound

def SuperellipticBoundOfPolynomialRootBound : Prop := FinitePlaceFacts → pairScoreBounds → badPlaceSumBound →
    PolynomialRootsHeightBound → SuperellipticRootHeightBound

def thueImpliesSuperellipticBound : Prop := BinaryFormRadicalBound2 → SuperellipticPointBound2

structure AuxiliaryParameterEstimates : Prop where
  baseData14 : pairScoreBounds
  comparisonData5 : conductorSumLowerBound
  leftInput3 : discrImpliesTwistedReduction
  rightInput3 : discrImpliesPairRatio
  compareInputs : badPlaceBoundAssembly
  firstConclusion : SuperellipticBoundOfPolynomialRootBound
  secondConclusion : thueImpliesSuperellipticBound

theorem AuxiliaryParameterEstimates.top (s : AuxiliaryParameterEstimates) (h₁ : DiscrRootFormula) (h₂ :
    FinitePlaceFacts) (h₃ : GoodReductionRootFacts) (h₄ : PolynomialRootsHeightBound) (h₅ : BinaryFormRadicalBound2) :
    SuperellipticRootHeightBound ∧ SuperellipticPointBound2 := by
  have leftInput3 := s.leftInput3 h₁
  have rightInput3 := s.rightInput3 h₁
  have compareInputs := s.compareInputs h₁ h₂ h₃ s.baseData14 leftInput3 rightInput3 s.comparisonData5
  have firstConclusion := s.firstConclusion h₂ s.baseData14 compareInputs h₄
  have secondConclusion := s.secondConclusion h₅
  exact ⟨firstConclusion, secondConclusion⟩

end ArithmeticCore.MilnorWood2.Curves2
