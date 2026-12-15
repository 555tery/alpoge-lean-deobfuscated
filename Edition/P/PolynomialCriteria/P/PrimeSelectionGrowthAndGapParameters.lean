/- Reading edition
Defines amplification factors, depth and degree parameters, uniform bounds, and reductions
from logarithmic radical thresholds to natural inequalities and iterated logarithm gap
estimates.
-/

import P.PolynomialCriteria.P.PrimeSelectionRadicalThresholds
import P.Arithmetic.R.RuleCoordinatesAndDimensionComparison
import P.AdditionalResults.T.TowerBoundAbcStatementsPart2
import P.Arithmetic.N.NumberFieldReductionAndDegreeEstimates
import P.Arithmetic.E.ExistentialWitnessApplicationPart2
import P.Arithmetic.G.GeometricScaleEvaluation
import P.Arithmetic.S.ScaleEvaluationCompatibilitySpec
import P.Arithmetic.I.InfiniteDepthConstraintLatticeModel
import P.Arithmetic.C.CoordinateDepthBelowGlobalBound
import P.Arithmetic.S.StageCopyCoordinateEmbeddings
import P.Arithmetic.R.RecursiveBoundsAndConstraintSpaces
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.Arithmetic.W.WeightedDegenerationAndGridVanishing
import P.Arithmetic.T.ThetaClosedFormBounds
import P.Arithmetic.S.StageSubmoduleDefinition
import P.Arithmetic.M.MonomialSupportSubmoduleMembership
import P.Arithmetic.W.WittCoordinateCopyAndFrobeniusWeights
import P.Arithmetic.Z.ZerothCoordinateWeightLemmas
import P.Arithmetic.W.WittEvaluationAndCoordinateWeights
import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds
import P.Arithmetic.D.DegreeDependentCoefficientScaling
import P.Arithmetic.W.WittMatrixCoordinateSubstitution
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittAdditionPullbackVariables
import P.Arithmetic.H.HouseEstimatesForBezoutBounds
import P.Arithmetic.H.HouseEstimatesForCoordinatePolynomials
import P.Arithmetic.A.AbcHeightStatementsSubset
import P.Arithmetic.M.MonomialBoundsAndIntegralNorms
import P.Arithmetic.L.LogHouseClosurePropertiesDuplicate
import P.Arithmetic.H.HeightNormFormulaDuplicate
import P.Arithmetic.I.IdealPowerfulPartDecomposition
import P.Arithmetic.L.LogNormProductLemmasDuplicate
import P.Arithmetic.A.AuxiliaryVariableDepth
import P.Arithmetic.A.AuxiliaryTensorPowerPolynomials
import P.CoordinateModels.R.ReindexingAndWeightFiltrations
import P.CoordinateModels.S.SevenSlotEmbeddingControl
import P.Arithmetic.A.AuxiliaryWittPairConstruction
import P.Arithmetic.F.FourVariableWittWeightBound
import P.CoordinateModels.B.BinaryHomogeneousIdealMembership
import P.Arithmetic.I.IteratedWeightedNullMembership
import P.Arithmetic.S.StageDimensionAndScaleBounds
import P.Arithmetic.P.PlainLimitScaleComparison
import P.Arithmetic.C.CenteredCoordinateApproximationProof
import P.Arithmetic.C.CoordinateUpdateGramEstimates
import P.Arithmetic.S.ScalePrimeLimitDataBounds
import P.Arithmetic.P.PlainLimitErrorAssembly
import P.Arithmetic.F.FiberIdentityGramEstimate
import P.Arithmetic.P.PrimeSelectionInPowerIntervalsPart2
import P.Arithmetic.I.InfiniteDepthScalingLawAssembly
import P.Arithmetic.P.PowerFourGrowthOffsets
import P.Arithmetic.A.AuxiliaryCertificatesAndSelectionMonotonicity
import P.Arithmetic.S.ScaleLiftMonotonicityAndPrimeSystems
import P.Arithmetic.L.LimitEstimatesAndPrimeSelection
import P.Elimination.W.WittEliminationBoundsAndStatements

namespace ArithmeticCore.AbcCriteria
open E
def amplificationFactor (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 *
    (s + 2))
def squareEnvelope (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2

def depthExponent (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ depthExponent j
def rankParameter (j : ℕ) : ℕ := 600 * j
def scaleParameter (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def degreeParameter (j : ℕ) : ℕ := 10 * scaleParameter j * (2 * depthExponent j + 5)
def ambientDegree (j : ℕ) : ℕ := 2 * degreeParameter j + 77 * scaleParameter j
def size (j : ℕ) : ℕ := minimumSize (rankParameter j) (ambientDegree j)
    (PolynomialElimination.certificateDegreeBound 2 (depth j) (ambientDegree j))
def cutoffAt (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  B (3 * rankParameter j + 5) 2 (depth j + 1) (size j) + 2
end ArithmeticCore.AbcCriteria

noncomputable section
namespace ArithmeticCore.AbcCriteria
open E AuxiliaryTheory

def UniformBound (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
      Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k →
        C ι κ φ n s k (F a s n k) (F a s n k)

def PrimeSelectionOfNullVanishing : Prop := ∀ F, UniformBound coordinateVanishingCriterion F →
    UniformBound PrimeSelectionBound (squareEnvelope F)

def SizeBound : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def ThresholdReduction : Prop := ∀ n B x : ℕ, B ≤ StatementData.expTower 2 x → LogRadicalLowerBoundAboveCutoff (n + 2) B →
  StatementData.AbcInequalityAt (1 / (n + 1)) (StatementData.expTower 3 (x + 1) : ℕ)
def LogGap (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (StatementData.abcRadical (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def LogGapReduction : Prop := ∀ A C : ℕ, 0 < A →
    (∀ j, 2 ≤ j → ∃ B ≤ StatementData.expTower 2 (A * j + C), LogRadicalLowerBoundAboveCutoff j B) →
  LogGap A (A + C + 1 : ℕ)

end ArithmeticCore.AbcCriteria
