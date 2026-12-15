/- Reading edition
Defines the Weierstrass curve associated to a coprime integer triple and formulates
minimal model invariant bounds, Faltings height lower bounds, and reductions from complex
period and conductor estimates to the abc conjecture.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real

def abcTripleCurve (a b : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := b - a, a₃ := 0, a₄ := -(a * b), a₆ := 0 }

def MinimalAbcCurveBounds : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ ImportedIsGloballyMinimal W ∧
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        W.baseChange ℚ = C • (abcTripleCurve a b).baseChange ℚ) ∧
      (c : ℤ) ^ 2 ≤ 2 * |W.c₄| ∧ curveWeightedRadical W ≤ 4 * abcRadical (a * b * c)

def AbcCurveFaltingsHeightBound : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ ImportedIsGloballyMinimal W ∧
      (∃ C' : WeierstrassCurve.VariableChange ℚ,
        W.baseChange ℚ = C' • (abcTripleCurve a b).baseChange ℚ) ∧
      curveWeightedRadical W ≤ 4 * abcRadical (a * b * c) ∧
      log c ≤ (2 + η) * importedFaltingsHeightInt W + C

def PeriodBoundsToCurveFaltingsBound : Prop := MinimalAbcCurveBounds → ComplexPeriodLowerBound → ComplexPeriodUpperBound → AbcCurveFaltingsHeightBound

def CurveFaltingsBoundToAbc : Prop := AbcCurveFaltingsHeightBound → IntegralFaltingsConductorBound → ExplicitEstimateStatements

end ArithmeticResults
