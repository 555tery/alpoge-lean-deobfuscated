/- Reading edition
Defines translated filtration stages and formulates mass and relative dimension estimates
for arbitrary and standard frames under explicit scaling hypotheses.
-/

import P.NumberFields.W.WittDualityAndLatticeComparisonReductionsPart3
import P.Arithmetic.U.UniformComparisonBoundCriteriaPart2

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (ResidueClosureModel)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]

def standardFrame : G.IsPlaneNorm dep → G.IsPlaneNorm dep → ResidueClosureWittVectors p := fun α => Pi.single α 1

variable {dep p} [NeZero p] {W : ResidueClosureModel p} {n : ℕ}

def translatedStage (ξ : WittFrameCombination W n) (E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n)) (z : ι → ResidueClosureWittVectors p) (T : Finset ι) (a : ℝ) :
    W.M.Sub Unit :=
  stageSubmodule2 ξ E (standardFrame dep p) 1 ⟨z, ratIndicator (coordinatesOverSlots dep T), 0, a⟩
end Frame

section Constants
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def scaledFrameComparison (n k : ℕ) (s : InfiniteDepthScaling) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (σ : ℝ) (l : ℝ≥0)
    {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (w : G.IsPlaneNorm dep → A → ResidueClosureWittVectors p) {V : Type}
    (y : V → ι → ResidueClosureWittVectors p), AuxiliaryEstimates ζ ξ (σ ^ 2) l → Uniform2 (fun ω α => Z α ω) → IsFrame2 (Matrix.of w) → σ₀ ≤ σ →
    σ ^ 3 ≤ p → v₀ ≤ scaledRelativeMass ξ Z w σ s ∧ ∀ x x' : LatticeExpression (Constraint ι V), x.everyAtom (Constraint.withinBounds k) → x'.everyAtom (Constraint.withinBounds k) →
      atomCount x + atomCount x' ≤ k →
      |ValuedLattice.rel (evalScaledStage ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (evalScaledStage ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        scaledRelativeMass ξ Z w σ s * normalizedDimensionGain p dep (s.N * σ) y x x'| ≤ 1 / k * scaledRelativeMass ξ Z w σ s

def scaledStandardFrameComparison (n k : ℕ) (s : InfiniteDepthScaling) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (σ : ℝ) (l : ℝ≥0)
    (E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n)) {V : Type} (y : V → ι → ResidueClosureWittVectors p), AuxiliaryEstimates ζ ξ (σ ^ 2) l →
    Uniform2 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ scaledRelativeMass ξ E (standardFrame dep p) σ s ∧ ∀ x x' : LatticeExpression (Constraint ι V), x.everyAtom (Constraint.withinBounds k) →
      x'.everyAtom (Constraint.withinBounds k) → atomCount x + atomCount x' ≤ k →
      |ValuedLattice.rel (evalScaledStage ξ E (standardFrame dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (evalScaledStage ξ E (standardFrame dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        scaledRelativeMass ξ E (standardFrame dep p) σ s * normalizedDimensionGain p dep (s.N * σ) y x x'| ≤
        1 / k * scaledRelativeMass ξ E (standardFrame dep p) σ s
end Constants

def frameComparisonOfOrthogonalData : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.UniformDimensionBounds.o097893 dep : ℝ) + 1) * ε ≤ 1 → E.UniformDimensionBounds.errorConstant (E.UniformDimensionBounds.o097893 dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : Orthogonal2, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.withinBounds (coordLevel dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (simplex (WittPolynomials.CoordIndex dep) P.N)) →
  scaledFrameComparison dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def standardComparisonOfOrthogonalData : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.UniformDimensionBounds.o097893 dep : ℝ) + 1) * ε ≤ 1 → E.UniformDimensionBounds.errorConstant (E.UniformDimensionBounds.o097893 dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : Orthogonal2, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.withinBounds (coordLevel dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (simplex (WittPolynomials.CoordIndex dep) P.N)) →
  scaledStandardFrameComparison dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

end ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
