/- Reading edition
Proves injectivity of the projective level exponent and characterizes its associated
height bound by separate field degree and Taylor jet inequalities.
-/

import P.NumberFields.S.ScaledWittComparisonAndGradeExposurePart2
import P.PolynomialCriteria.E.ExplicitPrimeSelectionRadicalCutoffs

namespace ArithmeticCore.NumberFields.ExplicitAbc
open E

def projectiveExponent (n : ℕ) : ℕ := 12000 * n * (E.PrimeLifting.levelParameter2 n * 530) ^ 2
def latticeRealizationSize (n m : ℕ) : ℕ := (200 * m ^ 3) ^ projectiveExponent n
def comparisonCoefficient (n a k : ℕ) : ℕ := latticeRealizationSize n (2 * k *
    UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * k ^ 4))
def amplifiedCoefficient (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (AbcCriteria.amplificationFactor a a n k) + 1) * AbcCriteria.amplificationFactor a a n k
theorem projective_level_exponent_injective : Function.Injective projectiveExponent :=
  (strictMono_nat_of_lt_succ fun n => by
    have h : E.PrimeLifting.levelParameter2 n * 530 ≤ E.PrimeLifting.levelParameter2 (n + 1) * 530 := by
      unfold E.PrimeLifting.levelParameter2 hWMeasurable
      omega
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_left h 2)
      (pow_pos (by unfold E.PrimeLifting.levelParameter2; omega) 2)).injective

end ArithmeticCore.NumberFields.ExplicitAbc

noncomputable section
namespace ArithmeticCore.NumberFields.ExplicitAbc
open NumberField Module

def importedProjectiveLevelBound (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  max (C * (1 + Real.log (finrank ℚ F)) ^ E) (taylorJetHeightBound (Function.invFun projectiveExponent E) F)

theorem imported_projective_level_bound_le_iff {n C : ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ} :
    importedProjectiveLevelBound (projectiveExponent n) C F ≤ J ↔
    C * (1 + Real.log (finrank ℚ F)) ^ projectiveExponent n ≤ J ∧ taylorJetHeightBound n F ≤ J := by
  rw [importedProjectiveLevelBound, Function.leftInverse_invFun projective_level_exponent_injective n, max_le_iff]

def lengthBoundHolds (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : RuleSystem) (J : ℝ), T.WellFormed → hasAtMostOnePlacement T → (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → importedProjectiveLevelBound E (B T.k) F ≤ J → ruleApproximationStatement F T (B T.k) J

end ArithmeticCore.NumberFields.ExplicitAbc
