/- Reading edition
Defines growth functions and intermediate reductions linking Frobenius data to height
conductor bounds, then combines them to obtain an explicit natural number abc inequality.
-/

import P.Arithmetic.T.TowerBoundReductionStatements
import P.Arithmetic.P.PrimeCombinationLiftExponents
import P.Elimination.E.EliminationBoundsAndGridVanishing

namespace ArithmeticCore.HasUniformCoordinateApproximation
open E HeightElimination PolynomialElimination
def poweredCubicBound (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * PreliminaryApproximation.combinedLiftExponent n)
def scaledGrowth (a k : ℕ) : ℕ := poweredCubicBound a (2 * k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * k ^ 4))
def amplificationFactor (a k : ℕ) : ℕ := (2 * k + 2) ^ (20 * (a + 1) ^ 4)
def amplifiedGrowth (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (F (5 * a ^ 2) (amplificationFactor a k) + 1) * amplificationFactor a k
def enlargeGrowth : ℕ → ℕ → ℕ := TowerConstants2.squareEnvelope (amplifiedGrowth scaledGrowth)
def size (d t : ℕ) : ℕ := importedBlockSize (encodedLevelBound LocalCertificateExistence.mul_integer_log_height_zero_le2
    LocalCertificateExistence.basePowerFourBound certificateSizeBound d t)
def stageHeightThreshold (B : ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  auxiliaryBound4 F.auxParamThreshold d t (B (TowerConstants2.rectangleParameter d t) (size d t))
      ((B (TowerConstants2.rectangleParameter d t) (size d t) + 1) * size d t)
end ArithmeticCore.HasUniformCoordinateApproximation

noncomputable section
namespace ArithmeticCore.HasUniformCoordinateApproximation
open E HeightElimination AuxiliaryTheory TowerConstants2 PolynomialElimination E.PreliminaryApproximation

def FrobeniusDataAtScale : Prop := ∀ {A : ArithmeticModel} (d : DegreeTheory A), d.DegreeEstimates 2000 →
    ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((hWMeasurable 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ combinedLiftExponent n ≤ J → Real.log J ≤ t → (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) →
  100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : FrobeniusData d n, ParameterSet S (liftScaleExponent n) J t ∧
    ContainsSpecialLinear2 n (liftScaleExponent n) (liftScaleExponent n * liftExponentMultiplier n) S.c₀ J t ∧ S.sizes = 𝔖
def PrimeCombinationLiftToFrobeniusData : Prop := primeCombinationLiftStatement → FrobeniusDataAtScale
def scaleToLengthReduction : Prop := FrobeniusDataAtScale → lengthBoundHolds scaledGrowth
def lengthToSelectionReduction : Prop := GridExtension gridBound → ∀ F, lengthBoundHolds F →
    IsUniformBound coordinateVanishingCriterion (HasUniformCoordinateApproximation.amplifiedGrowth F)
def PrimeSelectionToHeightReduction : Prop := CertificateFamily LocalCertificateExistence.mul_integer_log_height_zero_le2
    LocalCertificateExistence.basePowerFourBound certificateSizeBound → ∀ B, IsUniformBound PrimeSelectionBound B →
  ∀ d t : ℕ, StatementData.FieldInequalityAt d (1 / (t + 1)) (HasUniformCoordinateApproximation.stageHeightThreshold B d t)
def CutoffBound : Prop := ∀ d t : ℕ, HasUniformCoordinateApproximation.stageHeightThreshold
    HasUniformCoordinateApproximation.enlargeGrowth d t < StatementData.expTower 2 (5 * 10 ^ 5 * 2 ^ d * (t + 2) - 1)
def HeightToNaturalInequalityReduction : Prop := ∀ n A x : ℕ, A < StatementData.expTower 2 x →
    StatementData.FieldInequalityAt 1 (1 / (n + 1)) A →
  StatementData.AbcInequalityAt (1 / (n + 1)) (StatementData.expTower 3 (x + 1) : ℕ)

theorem natural_inequality_of_reductions (hS : GridExtension gridBound) (hC :
    CertificateFamily LocalCertificateExistence.mul_integer_log_height_zero_le2
    LocalCertificateExistence.basePowerFourBound certificateSizeBound) (hL : primeCombinationLiftStatement)
    (h₀ : PrimeCombinationLiftToFrobeniusData) (h₁ : HasUniformCoordinateApproximation.scaleToLengthReduction)
        (h₂ : HasUniformCoordinateApproximation.lengthToSelectionReduction) (h₃ : PrimeSelectionOfCoordinateVanishing)
        (h₄ : HasUniformCoordinateApproximation.PrimeSelectionToHeightReduction) (h₅ :
        HasUniformCoordinateApproximation.CutoffBound)
    (h₆ : HasUniformCoordinateApproximation.HeightToNaturalInequalityReduction) (n : ℕ) :
    StatementData.AbcInequalityAt (1 / (n + 1)) (StatementData.expTower 3 (5 * 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1) : ℕ) :=
  h₆ n _ _ (h₅ 1 n) (h₄ hC _ (h₃ _ (h₂ hS _ (h₁ (h₀ hL)))) 1 n)

end ArithmeticCore.HasUniformCoordinateApproximation
