/- Reading edition
States boundedness of lifted rules, transfer of a weighted list inequality under
approximate scaling by l0, a bound on sums of bounded list entries, and several elementary
numeric inequalities among the scale parameters.
-/

import P.Arithmetic.R.RuleCoordinatesAndDimensionComparison

namespace ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

def wellFormedRuleBounds : Prop := ∀ (T : ArithmeticCore.RuleSystem), T.WellFormed → ∀ k' : ℕ, T.k ≤ k' → ∀ r ∈ T.rules,
  r.S.everyAtom (ArithmeticCore.Constraint.withinBounds k') ∧ (r.K T.o).everyAtom (ArithmeticCore.Constraint.withinBounds k') ∧
      atomCount (r.K T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.everyAtom (ArithmeticCore.Constraint.withinBounds k') ∧ atomCount f.P ≤ T.k ∧
    (LatticeExpression.atom (ArithmeticCore.Constraint.t r.z {f.ϖ} r.θ) : LatticeExpression
        (ArithmeticCore.Constraint T.ι T.V)).everyAtom (ArithmeticCore.Constraint.withinBounds k')

def rescaledWeightedRuleInequality : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R D l₀ η e : ℝ),
  0 < l₀ → 0 ≤ η → (∀ f ∈ pl, 0 ≤ c f) → |R - l₀ * D| ≤ η * l₀ →
  (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * D ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
    ((|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * η + e / l₀)

def listSumBoundsOfLengthLe : Prop := ∀ {α : Type} (pl : List α) (c : α → ℝ) (k : ℕ) (b : ℝ),
  pl.length ≤ k → 0 ≤ b → (∀ f ∈ pl, 0 ≤ c f ∧ c f ≤ b) → 0 ≤ (pl.map c).sum ∧ (pl.map c).sum ≤ k * b

def rescaledRuleErrorBound : Prop := ∀ (k F m : ℕ) (C γ l₀ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * l₀ → 0 ≤ C → C ≤ k * (3 * k) →
  0 ≤ γ → γ ≤ k → (|C - γ| + 2 * C) * (1 / ((20 * k ^ 4 : ℕ) : ℝ)) + 1 / (m : ℝ) / l₀ ≤ 1 / (k : ℝ)
def comparisonStageParameterBounds : Prop := ∀ (k F m : ℕ) (A boxAverage : ℝ), 1 ≤ k → m = 2 * k * F → A ≤ F →
    boxAverage ≤ 1 → 1 ≤ F * boxAverage →
  k + 1 ≤ 20 * k ^ 4 ∧ k ≤ m ∧ A ≤ m ∧ 1 ≤ (m : ℝ) * boxAverage
def comparisonPrimeScaleBounds : Prop := ∀ (k F m p : ℕ) (boxAverage σ : ℝ), 1 ≤ k → m = 2 * k * F →
    1 ≤ F * boxAverage → boxAverage ≤ 1 → (m : ℝ) ≤ σ →
  σ ^ 3 ≤ p → (k : ℝ) ≤ boxAverage * σ ∧ (boxAverage * σ) ^ 3 ≤ p ∧ k < p ∧ (F : ℝ) ≤ σ

end ArithmeticCore.E.LiftedConstraints
