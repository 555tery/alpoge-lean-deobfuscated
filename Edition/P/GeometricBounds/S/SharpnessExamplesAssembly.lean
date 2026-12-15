/- Reading edition
States discriminant, root-gap, height and bad-prime properties of explicit polynomial
families and combines them as chained implications to prove four sharpness statements for
root heights, separation and approximation.
-/

import P.GeometricBounds.S.SharpnessStatements
import P.GeometricBounds.A.AbcConsequenceAssembly

noncomputable section

open NumberField Module Polynomial

namespace ArithmeticCore.MilnorWood2.AbcCriteria
open ArithmeticModel

def stageSlot {R : Type} [CommRing R] (n : ℕ) (u : R) : R[X] := X ^ (n + 1) + (C ((n : R) ^ n) + C u * X) ^ n

def StageFamilyDiscriminant : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (u : F), 0 < n → (stageSlot n u).Monic ∧
  (stageSlot n u).natDegree = n + 1 ∧ (stageSlot n u).discr ^ 2 = (n ^ n ^ 3 * (u ^ (n + 1) - (n + 1) ^ (n + 1))) ^ 2 ∧
  (u ^ (n + 1) ≠ (n + 1) ^ (n + 1) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (α : Fin (n + 1) → E), Function.Injective α ∧ stageSlot n (algebraMap F E u) = ∏ i, (X - C (α i)))

def RootGapLowerBound : Prop := ∀ n : ℕ, 2 ≤ n → ∃ K : ℕ, 0 < K ∧ ∀ (E : Type) [Field E] [NumberField E] (u : E)
  (α : Fin (n + 1) → E) (w : FinitePlace E), w u ≤ 1 → stageSlot n u = ∏ i, (X - C (α i)) → w K ≤ absoluteDiameter w.1 α

def RootHeightLowerBound : Prop := ∀ n : ℕ, 2 ≤ n → ∃ B ≥ (1 : ℝ), ∀ (E : Type) [Field E] [NumberField E] (u : E)
  (α : Fin (n + 1) → E) (t : ℝ), IsIntegral ℤ u → stageSlot n u = ∏ i, (X - C (α i)) → B ≤ t →
    (∀ v : InfinitePlace E, t ≤ v u) → finrank ℚ E * (n * Real.log t - B) ≤ diffHeight2 α

def PrimeSelectionBound2 : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (u : F) (m : ℕ), 0 < n → 0 < m →
  IsIntegral ℤ u → (∀ w : FinitePlace F, w m = 1 → w (n * (u ^ (n + 1) - (n + 1) ^ (n + 1))) = 1) →
    {w | ¬ HasGoodReductionAt4 (stageSlot n u) w}.Finite ∧ primeSum2 {w | ¬ HasGoodReductionAt4 (stageSlot n u) w} ≤ finrank ℚ F * Real.log m

def RadicalFieldDiscriminantBound : Prop := ∀ d m : ℕ, 0 < d → 0 < m → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : F), u ^ d = m ∧
  finrank ℚ F ≤ d ∧ Real.log |(NumberField.discr F : ℝ)| ≤ finrank ℚ F * ((d - 1) * (Real.log 2 + Real.log m / d))

def symmetricLiftPolynomial (e : ℕ) (t : ℂ) : ℂ[X] :=
  X * (X ^ 2 - 1) ^ e - C (t / 2) * (X + 1) ^ (2 * e) - C (1 / (2 * t)) * (X - 1) ^ (2 * e)

def TwistedFamilyDiscriminant : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ t : ℝ, B ≤ t → ∃ w : Fin (2 * e + 1) → ℂ,
  symmetricLiftPolynomial e t = ∏ i, (X - C (w i)) ∧ t ≤ B * ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 ∧
    ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 ≤ B * t

def TwistedFamilyLargeRoot : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ (t : ℝ) (w : Fin (2 * e + 1) → ℂ), B ≤ t →
  symmetricLiftPolynomial e t = ∏ i, (X - C (w i)) → (∀ i, w i ≠ 0) ∧ ∃ i j, t ≤ B * ‖w i‖ ∧ 2 * ‖w j‖ ≤ ‖w i‖

def TwistedFamilyIntegralModel : Prop := ∀ e : ℕ, ∃ B ≥ (1 : ℝ), ∀ M : ℝ, ∃ (t : ℝ) (f : ℤ[X]), M ≤ t ∧ size f ≤ B * t ∧
  (f.map (Int.castRingHom ℂ)).comp (C (√2 : ℂ) * X) = C ((√2 : ℂ) ^ (2 * e + 1)) * symmetricLiftPolynomial e t

def IntegralTwistedFamily : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ M : ℝ, ∃ (t : ℝ) (f : ℤ[X]), M ≤ t ∧ f.Monic ∧
  f.natDegree = 2 * e + 1 ∧ f.coeff 0 ≠ 0 ∧ size f ≤ B * t ∧ t ≤ B * |(f.discr : ℝ)| ∧ |(f.discr : ℝ)| ≤ B * t ∧
    ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, t ≤ B * ‖α‖ ∧ 2 * ‖β‖ ≤ ‖α‖

def DiscriminantStep : Prop := DiscrRootFormula → StageFamilyDiscriminant

def RootGapStep : Prop := DiscrRootFormula → StageFamilyDiscriminant → RootGapLowerBound

def HeightStep : Prop := RootGapLowerBound → RootHeightLowerBound

def BadPrimeStep : Prop := FinitePlaceFacts → StageFamilyDiscriminant → PrimeSelectionBound2

def RootsHeightSharpOfPrimeSelectionBounds : Prop := StageFamilyDiscriminant → RootHeightLowerBound → PrimeSelectionBound2 → RootsHeightSharp

def FieldSharpnessStep : Prop := StageFamilyDiscriminant → RootHeightLowerBound → PrimeSelectionBound2 → RadicalFieldDiscriminantBound → RootsHeightSharpOverField

def IntegralFamilyStep : Prop := DiscrRootFormula → TwistedFamilyDiscriminant → TwistedFamilyLargeRoot → TwistedFamilyIntegralModel → IntegralTwistedFamily

def SeparationStep : Prop := IntegralTwistedFamily → MonicSeparationSharp

def ApproximationStep : Prop := DiscrRootFormula → IntegralTwistedFamily → ApproximationSharp

structure AuxiliaryParameterEstimates : Prop where
  initialData7 : RadicalFieldDiscriminantBound
  inputLeft : TwistedFamilyDiscriminant
  inputMiddle : TwistedFamilyLargeRoot
  inputRight : TwistedFamilyIntegralModel
  hBaseStep5 : DiscriminantStep
  hNextStep2 : RootGapStep
  hStepResult3 : HeightStep
  hOtherStep : BadPrimeStep
  hCombinedStep3 : RootsHeightSharpOfPrimeSelectionBounds
  hFinalStep6 : FieldSharpnessStep
  hIntermediate10 : IntegralFamilyStep
  hFirstConclusion : SeparationStep
  hSecondConclusion : ApproximationStep

theorem AuxiliaryParameterEstimates.top (s : AuxiliaryParameterEstimates) (h₁ : DiscrRootFormula) (h₂ : FinitePlaceFacts) :
    RootsHeightSharp ∧ RootsHeightSharpOverField ∧ MonicSeparationSharp ∧ ApproximationSharp := by
  have hBaseStep5 := s.hBaseStep5 h₁
  have hNextStep2 := s.hNextStep2 h₁ hBaseStep5
  have hStepResult3 := s.hStepResult3 hNextStep2
  have hOtherStep := s.hOtherStep h₂ hBaseStep5
  have hCombinedStep3 := s.hCombinedStep3 hBaseStep5 hStepResult3 hOtherStep
  have hFinalStep6 := s.hFinalStep6 hBaseStep5 hStepResult3 hOtherStep s.initialData7
  have hIntermediate10 := s.hIntermediate10 h₁ s.inputLeft s.inputMiddle s.inputRight
  have hFirstConclusion := s.hFirstConclusion hIntermediate10
  have hSecondConclusion := s.hSecondConclusion h₁ hIntermediate10
  exact ⟨hCombinedStep3, hFinalStep6, hFirstConclusion, hSecondConclusion⟩

end ArithmeticCore.MilnorWood2.AbcCriteria
