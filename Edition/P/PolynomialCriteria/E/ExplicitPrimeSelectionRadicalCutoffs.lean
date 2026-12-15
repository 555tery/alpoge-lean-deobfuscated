/- Reading edition
Combines certificate construction and uniform prime selection to establish logarithmic
radical bounds at explicit cutoffs and derives conditional tower and iterated logarithm
estimates.
-/

import P.PolynomialCriteria.P.PrimeSelectionCertificateFramework
import P.Arithmetic.E.ExplicitAbcReductionChain

namespace ArithmeticCore.AbcCriteria
open E
def scaledGrowth (b n k : ℕ) : ℕ := HasUniformCoordinateApproximation.poweredCubicBound n (2 * k * UniformDimensionBounds.importedComparisonConstant b n (20 * k ^ 4))
def amplificationFactor (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def amplifiedGrowth (F : ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a * n) n (amplificationFactor a s n k) + 1) * amplificationFactor a s n k
def squareEnvelope (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2
def enlargeGrowth : ℕ → ℕ → ℕ → ℕ → ℕ := squareEnvelope (amplifiedGrowth scaledGrowth)

def depthExponent (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ depthExponent j
def rankParameter (j : ℕ) : ℕ := 600 * j
def scaleParameter (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def degreeParameter (j : ℕ) : ℕ := 10 * scaleParameter j * (2 * depthExponent j + 5)
def ambientDegree (j : ℕ) : ℕ := 2 * degreeParameter j + 77 * scaleParameter j
def size (j : ℕ) : ℕ := minimumSize (rankParameter j) (ambientDegree j) (PolynomialElimination.certificateDegreeBound 2 (depth j) (ambientDegree j))
def cutoffAt (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := B (3 * rankParameter j + 5) 2 (depth j + 1) (size j) + 2
end ArithmeticCore.AbcCriteria

noncomputable section
namespace ArithmeticCore.AbcCriteria
open E AuxiliaryTheory

def lengthBoundHolds (F : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : RuleSystem) (b : ℕ), T.WellFormed → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι * T.n ≤ b → ruleSystemPrimeCriterion T (F b T.n T.k) (F b T.n T.k)
def IsUniformBound (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)

def scaleToLengthReduction : Prop := HasUniformCoordinateApproximation.FrobeniusDataAtScale → lengthBoundHolds scaledGrowth
def lengthToSelectionReduction : Prop := PolynomialElimination.GridExtension PolynomialElimination.gridBound → ∀ F, lengthBoundHolds F → IsUniformBound coordinateVanishingCriterion (amplifiedGrowth F)
def PrimeSelectionOfCoordinateVanishing : Prop := ∀ F, IsUniformBound coordinateVanishingCriterion F → IsUniformBound PrimeSelectionBound (squareEnvelope F)

def DyadicBalance : Prop := ∀ h t : ℕ, 1000 ≤ t →
  AuxiliaryPolynomials.HarmonicDegreeBound 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) (2 * (10 * t * (2 * h + 5)) + 77 * t) (20 * t / Real.log 2)
def AdmissibleParameters : Prop := ∀ j : ℕ, 2 ≤ j → DegreeBalance j (rankParameter j) (depth j) (degreeParameter j) (ambientDegree j) ∧ 1000 ≤ scaleParameter j ∧
  3 * rankParameter j + 5 ≤ size j ∧ depth j + 1 ≤ size j
def RadicalBoundOfUniformSelection : Prop := DyadicBalance → AdmissibleParameters → CertificateFromBalance → LogRadicalBoundOfCertificateAndPrimeSelection →
  ∀ B, IsUniformBound PrimeSelectionBound B → ∀ j, 2 ≤ j → LogRadicalLowerBoundAboveCutoff j (cutoffAt B j)
def SizeBound : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def CutoffBound : Prop := ∀ j : ℕ, 2 ≤ j → cutoffAt enlargeGrowth j ≤ StatementData.expTower 2 (36 * j + 107)
def SizeBoundToCutoff : Prop := SizeBound → CutoffBound
def NaturalInequalityReduction : Prop := ∀ n B x : ℕ, B ≤ StatementData.expTower 2 x → LogRadicalLowerBoundAboveCutoff (n + 2) B →
  StatementData.AbcInequalityAt (1 / (n + 1)) (StatementData.expTower 3 (x + 1) : ℕ)
def LogGap (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (StatementData.abcRadical (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def LogGapReduction : Prop := ∀ A C : ℕ, 0 < A → (∀ j, 2 ≤ j → ∃ B ≤ StatementData.expTower 2 (A * j + C), LogRadicalLowerBoundAboveCutoff j B) →
  LogGap A (A + C + 1 : ℕ)

section
variable (span : PolynomialElimination.GridExtension PolynomialElimination.gridBound) (elim : PolynomialElimination.Elimination)
  (aux : AuxiliaryPolynomials.AuxiliaryPolynomialExistence) (level : HasUniformCoordinateApproximation.FrobeniusDataAtScale) (hRule : scaleToLengthReduction) (loc : lengthToSelectionReduction)
  (of_le_const_level : PrimeSelectionOfCoordinateVanishing) (width_params_exist : DyadicBalance) (par : AdmissibleParameters) (cert : CertificateOfAuxiliaryAndElimination) (hFirst14 : WeightTransferSpec)
  (growthVertexInclusion : CoordinateSubstitutionSpec) (pairDegree : SubstitutionWeightBounds) (sum_product_of_injective_placement : FactorMembershipStep) (first : FirstStageImplication)
  (second : SecondStageReduction) (sort : PowerFactorizationLogBound) (hHeightBounds : RelationAndFactorBounds) (triple : PointAndWeightsOfCoprimePowers) (contradiction2 : ContradictionReduction)
  (radius2 : RadicalBoundOfUniformSelection)
include span elim aux level hRule loc of_le_const_level width_params_exist par cert hFirst14 growthVertexInclusion pairDegree sum_product_of_injective_placement first second sort hHeightBounds triple contradiction2 radius2

theorem log_radical_above_enlarged_cutoff2 (j : ℕ) (hj : 2 ≤ j) : LogRadicalLowerBoundAboveCutoff j (cutoffAt enlargeGrowth j) :=
  radius2 width_params_exist par (cert aux elim) (contradiction2 hHeightBounds (triple sort) (second hFirst14 (first hFirst14 (sum_product_of_injective_placement growthVertexInclusion pairDegree)))) _
    (of_le_const_level _ (loc span _ (hRule level))) j hj
end

theorem naturalInequality_tower2 (radius2 : ∀ j, 2 ≤ j → LogRadicalLowerBoundAboveCutoff j (cutoffAt enlargeGrowth j)) (expTower : CutoffBound) (nat : NaturalInequalityReduction)
    (n : ℕ) : StatementData.AbcInequalityAt (1 / (n + 1)) (StatementData.expTower 3 (36 * n + 180) : ℕ) :=
  nat n _ (36 * (n + 2) + 107) (expTower _ (by omega)) (radius2 _ (by omega))

theorem log_gap_36_144 (radius2 : ∀ j, 2 ≤ j → LogRadicalLowerBoundAboveCutoff j (cutoffAt enlargeGrowth j)) (expTower : CutoffBound)
    (h : LogGapReduction) : LogGap (36 : ℕ) (144 : ℕ) :=
  h 36 107 (by norm_num) fun j hj => ⟨_, expTower j hj, radius2 j hj⟩

end ArithmeticCore.AbcCriteria
