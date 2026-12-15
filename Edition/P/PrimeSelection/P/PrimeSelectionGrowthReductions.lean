/- Reading edition
Defines the growth function and prescribed-size Frobenius system conditions, then combines
auxiliary reductions to obtain uniform prime selection and explicit numerical bounds.
-/

import P.PrimeSelection.L.LiftBoundReductionStatementsPart2
import P.Arithmetic.L.LevelInductionApproximationFrameworkPart2

namespace ArithmeticCore.PrimeBounds
def explicitGrowth (n m : ℕ) : ℕ := ((100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2)) ^ (E.PrimeLifting.levelParameter2
    n * 530)
end ArithmeticCore.PrimeBounds

noncomputable section
namespace ArithmeticCore.PrimeBounds
open E AuxiliaryTheory PrimeLifting

def ExistsFrobeniusDataWithSizes2 : Prop := ∀ {A : ArithmeticModel} (d : DegreeTheory A), d.DegreeEstimates 2000 →
    ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((hWMeasurable 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (levelParameter2 n * 530) ≤ J →
      5 * (2 * Real.log J + 4) ^ n ≤ √t →
  (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : FrobeniusData d n,
      ParameterSet S (levelParameter2 n) J t ∧
    ContainsSpecialLinear2 n (levelParameter2 n) (levelParameter2 n * 530) S.c₀ J t ∧ S.sizes = 𝔖
def IntermediateScaleBound : Prop := ∀ (n : ℕ) (Q J : ℝ), 0 < n → 1 ≤ Q →
    (Q * 3 ^ (100 * n ^ 2)) ^ (levelParameter2 n * 530) ≤ J →
  ∃ t : ℝ, Q ≤ t ∧ t ^ (levelParameter2 n * 530) ≤ J ∧ 5 * (2 * Real.log J + 4) ^ n ≤ √t
def CutoffBound : Prop := ∀ j : ℕ, 2 ≤ j → AbcCriteria.cutoffAt (enlargeGrowth explicitGrowth) j ≤
    StatementData.expTower 2 (12 * j + 65)

def PrimeFrameOfLifts : Prop := PrimeCombinationFrameLifts → ExistsFrobeniusDataWithSizes2
def RuleLiftOfScaleAndFrame : Prop := IntermediateScaleBound → ExistsFrobeniusDataWithSizes2 → UniformRuleLiftBound explicitGrowth
def CutoffReduction : Prop := AbcCriteria.SizeBound → HeightBound → CutoffBound

theorem assemble_uniform_bound (span : PolynomialElimination.GridExtension PolynomialElimination.gridBound)
    (hAuxHeight : AuxiliaryEstimate auxiliaryHeight)
    (hConstruction3 : scaleToLengthReduction) (loc : lengthToSelectionReduction) (of_le_const_level :
        AbcCriteria.PrimeSelectionOfNullVanishing) {L : ℕ → ℕ → ℕ}
    (rule : UniformRuleLiftBound L) :
    AbcCriteria.UniformBound PrimeSelectionBound (enlargeGrowth L) :=
  of_le_const_level _ (loc span _ (hConstruction3 hAuxHeight L rule))

section
variable (hAboveCutoff : ∀ j, 2 ≤ j → AbcCriteria.LogRadicalLowerBoundAboveCutoff j (AbcCriteria.cutoffAt
    (enlargeGrowth explicitGrowth) j))
  (hCutoffBound : CutoffBound)
include hAboveCutoff hCutoffBound

theorem natural_inequality_tower (nat : AbcCriteria.ThresholdReduction) (n : ℕ) :
    StatementData.AbcInequalityAt (1 / (n + 1)) (StatementData.expTower 3 (12 * n + 90) : ℕ) :=
  nat n _ (12 * (n + 2) + 65) (hCutoffBound _ (by omega)) (hAboveCutoff _ (by omega))

theorem log_gap_12_78 (h : AbcCriteria.LogGapReduction) : AbcCriteria.LogGap (12 : ℕ) (78 : ℕ) :=
  h 12 65 (by norm_num) fun j hj => ⟨_, hCutoffBound j hj, hAboveCutoff j hj⟩
end

end ArithmeticCore.PrimeBounds
