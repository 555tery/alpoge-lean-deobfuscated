/- Reading edition
Defines an explicit transformation of height constants and formulates the period, minimal
curve and computability statements connecting Faltings height bounds to natural number
inequalities.
-/

module
public import P.Consequences.S.SzpiroHallHeightConjectureForms
public import P.Consequences.A.AbcTripleCurveFaltingsStatements

@[expose] public section

namespace ArithmeticResults

open StatementData Real

def naturalInequalityConst (C : ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ (3 * C (4 * n + 5) + 14) * (12 * n + 18) ^ 2

def NaturalInequalityOfFifthPrimary : Prop :=
  ∀ C : ℕ → ℕ, FaltingsHeightBound C → ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (naturalInequalityConst C n)

def NaturalInequalityConstComputable : Prop := ∀ C : ℕ → ℕ, Computable C → Computable (naturalInequalityConst C)

def ComplexPeriodUpperBound2 : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
    importedCurveArea W ≤ 1152 * π * invariantSize W ^ (-(1 / 6 : ℝ)) * (1 + log (invariantSize W / ‖W.Δ‖))

def CoprimeSumMinimalCurveBound : Prop :=
  ∀ η : ℝ, 0 < η → ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ ImportedIsGloballyMinimal W ∧
      curveWeightedRadical W ≤ 4 * abcRadical (a * b * c) ∧
      log c ≤ (2 + η) * importedFaltingsHeightInt W + (log 8 / 6 + (2 + η) *
        (1 / 2 * log (1152 * π) + η / (6 * (2 + η)) / 2 - 1 / 2 -
          1 / 2 * log (η / (6 * (2 + η)))))

def MinimalCurveBoundOfPeriodBounds : Prop := MinimalAbcCurveBounds → ComplexPeriodLowerBound →
    ComplexPeriodUpperBound2 → CoprimeSumMinimalCurveBound

def NaturalInequalityOfMinimalCurveBound : Prop := CoprimeSumMinimalCurveBound → NaturalInequalityOfFifthPrimary

end ArithmeticResults
