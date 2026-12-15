/- Reading edition
Defines explicit depth, degree and size parameters and formulates reductions from uniform
prime selection bounds to radical inequalities involving exponential towers and triple
logarithms.
-/

import P.PolynomialCriteria.P.PrimeSelectionRelationsAndCriteria
import P.Arithmetic.S.ScaledCongruenceVanishingCriteria
import P.AdditionalResults.T.TowerBoundAbcStatements
import P.Arithmetic.E.ExistentialWitnessApplication
import P.Arithmetic.S.ScaleExpressionEvaluationBridge
import P.Arithmetic.S.ScaleEvaluationCompatibility
import P.Arithmetic.S.SignedDigitScaleLatticeEncoding
import P.Arithmetic.P.PairShearAdditiveMap
import P.Arithmetic.Q.QuadraticScaleMomentComparison
import P.Arithmetic.C.CenteredCoordinateCertificateTransfer
import P.Arithmetic.C.CoordinateUpdateGramErrorBounds
import P.Arithmetic.S.ScalePrimeFrameProperties
import P.Arithmetic.G.GoodApproximationSystemAssembly
import P.Arithmetic.I.IteratedQuadraticGrowthParameters
import P.Arithmetic.M.MonotoneLiftBoundsAndCombinations
import P.Elimination.E.ExplicitWittGridAndEliminationBounds

namespace ArithmeticCore.AbcCriteria
open E
def amplificationFactor (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def squareEnvelope (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2

def depthExponent (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ depthExponent j
def rankParameter (j : ℕ) : ℕ := 600 * j
def scaleParameter (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def degreeParameter (j : ℕ) : ℕ := 10 * scaleParameter j * (2 * depthExponent j + 5)
def ambientDegree (j : ℕ) : ℕ := 2 * degreeParameter j + 77 * scaleParameter j
def size (j : ℕ) : ℕ := minimumSize (rankParameter j) (ambientDegree j) (PolynomialElimination.certificateDegreeBound 2
    (depth j) (ambientDegree j))
def cutoffAt (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := B (3 * rankParameter j + 5) 2 (depth j + 1) (size j) + 2
end ArithmeticCore.AbcCriteria

noncomputable section
namespace ArithmeticCore.AbcCriteria
open E AuxiliaryTheory

def UniformBound (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)

def PrimeSelectionOfNullVanishing : Prop := ∀ F, UniformBound coordinateVanishingCriterion F →
    UniformBound PrimeSelectionBound (squareEnvelope F)

def DyadicBalance : Prop := ∀ h t : ℕ, 1000 ≤ t →
  AuxiliaryPolynomials.HarmonicDegreeBound 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) (2 * (10 * t * (2 * h +
      5)) + 77 * t) (20 * t / Real.log 2)
def AdmissibleParameters : Prop := ∀ j : ℕ, 2 ≤ j → DegreeBalance j (rankParameter j) (depth j) (degreeParameter j)
    (ambientDegree j) ∧ 1000 ≤ scaleParameter j ∧
  3 * rankParameter j + 5 ≤ size j ∧ depth j + 1 ≤ size j
def RadicalBoundOfUniformSelection : Prop := DyadicBalance → AdmissibleParameters → CertificateFromBalance →
    LogRadicalBoundOfCertificateAndPrimeSelection →
  ∀ B, UniformBound PrimeSelectionBound B → ∀ j, 2 ≤ j → LogRadicalLowerBoundAboveCutoff j (cutoffAt B j)
def SizeBound : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def ThresholdReduction : Prop := ∀ n B x : ℕ, B ≤ StatementData.expTower 2 x → LogRadicalLowerBoundAboveCutoff (n + 2) B →
  StatementData.AbcInequalityAt (1 / (n + 1)) (StatementData.expTower 3 (x + 1) : ℕ)
def LogGap (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (StatementData.abcRadical (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def LogGapReduction : Prop := ∀ A C : ℕ, 0 < A → (∀ j, 2 ≤ j → ∃ B ≤ StatementData.expTower 2 (A * j + C),
    LogRadicalLowerBoundAboveCutoff j B) →
  LogGap A (A + C + 1 : ℕ)

end ArithmeticCore.AbcCriteria
