/- Reading edition
Defines the stage dimension approximation, a sufficient criterion using orthogonal
parameters, and numerical bounds, monotonicity, and computability requirements for uniform
comparison.
-/

import P.Arithmetic.U.UniformDimensionComparisonStatements
import P.Arithmetic.R.RuleCoordinatesAndDimensionComparison
import P.Arithmetic.S.ScaleEvaluationCompatibilitySpec

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.UniformDimensionBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)

def stageDimensionApproximation {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) (s :
    InfiniteDepthScaling) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (ζ : PrimePowerCombination W n) (σ : ℝ)
    (E : G.IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
    CoordinateModels.IsAdmissibleZeta ζ (σ ^ 2) → PrimeCoordinates.Uniform2 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ G.stageRelativeDimension s ζ E σ ∧ ∀ x x' : LatticeExpression (Constraint ι V),
        x.everyAtom (Constraint.withinBounds k) → x'.everyAtom (Constraint.withinBounds k) →
      CoordinateModels.AuxiliaryEstimate.atomCount x + CoordinateModels.AuxiliaryEstimate.atomCount x' ≤ k →
      |ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y x) (G.evalConstraintExpr s ζ E σ y x') -
          G.stageRelativeDimension s ζ E σ * relativeDimensionGain p dep (s.N * σ) y x x'| ≤
        1 / k * G.stageRelativeDimension s ζ E σ

def orthogonalToStageApproximation : Prop := G.ScaleEvalCompatibility → ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (C ε : ℝ) (hε : 0 < ε), 0 ≤ C → relativeDimensionBound dep C 1 → ε ≤ 1 → 100 * ((o097893 dep : ℝ) + 1) * ε ≤ 1 →
  C * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : CoordinateModels.AuxiliaryEstimate.Orthogonal2, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧
    P.withinBounds (CoordinateModels.AuxiliaryEstimate.coordLevel dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (CoordinateModels.AuxiliaryEstimate.simplex (CoordinateModels.WittPolynomials.CoordIndex dep) P.N)) →
  stageDimensionApproximation dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def errorConstantAndToleranceBounds : Prop :=
  (∀ b : ℕ, 1 ≤ b → 0 ≤ errorConstant b ∧ errorConstant b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b) ∧
  ∀ b k : ℕ, 1 ≤ k → 0 < comparisonTolerance b k ∧ comparisonTolerance b k ≤ 1 ∧ 100 * ((b : ℝ) + 1) * comparisonTolerance b k ≤ 1 ∧
    errorConstant b * k * comparisonTolerance b k ≤ 1 / k

def comparisonParameterBounds : Prop := ∀ b n k : ℕ, 1 ≤ b → 1 ≤ n → 1 ≤ k →
  1 ≤ comparisonHeight b n (comparisonTolerance b k) ∧
  1 ≤ (importedComparisonConstant b n k : ℝ) * (comparisonTolerance b k / comparisonHeight b n (comparisonTolerance b k)) ∧
  comparisonHeight b n (comparisonTolerance b k) ≤ importedComparisonConstant b n k ∧
  1 ≤ (importedComparisonConstant b n k : ℝ) * (volumeLowerBound b n (comparisonTolerance b k) / 2) ∧
  max (scaleThreshold b n (comparisonTolerance b k)) (radiusThreshold b n (comparisonTolerance b k)) ≤ importedComparisonConstant b n k
def toleranceToParameterBounds : Prop := errorConstantAndToleranceBounds → comparisonParameterBounds

def comparisonBoundMonotone : Prop := ∀ b b' n n' k k' : ℕ, b ≤ b' → n ≤ n' → k ≤ k' →
    importedComparisonConstant b n k ≤ importedComparisonConstant b' n' k'
def diagonalComparisonBoundComputable : Prop := Computable importedComparisonConstantDiagonal

end ArithmeticCore.E.UniformDimensionBounds
