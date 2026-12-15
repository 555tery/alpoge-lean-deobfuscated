/- Reading edition
Formulates reductions linking Witt duality, translated filtrations, plane models and frame
invariance to comparison estimates for scaled lattice expressions.
-/

import P.NumberFields.S.ScaledWittComparisonStatementsPart3
import P.Arithmetic.S.ScaleEvaluationCompatibilitySpec

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure ResidueClosureModel)

def scaledComparisonOfFrameComparison : Prop := frameComparisonOfOrthogonalData → scaledWittComparisonBound E.UniformDimensionBounds.importedComparisonConstantDiagonal

def frameComparisonOfStandard : Prop := stageFrameInvariance → standardComparisonOfOrthogonalData → frameComparisonOfOrthogonalData

def StandardFrameEvaluation : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ) (l : ℝ≥0) (E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n)),
  AuxiliaryEstimates ζ ξ κ l → Uniform2 (fun ω α => E α ω) → ∀ (σ : ℝ) (s : InfiniteDepthScaling),
    (G.InfiniteDepthScaling.M dep s (V := ι → ResidueClosureWittVectors p)).eval (stageSubmodule2 ξ E (standardFrame dep p) σ) =
      (G.InfiniteDepthScaling.M dep s (V := ι → ZMod (p ^ n))).eval (G.stageSubspace ζ E σ) ∧
    (G.InfiniteDepthScaling.CoordPolynomial dep s (V := ι → ResidueClosureWittVectors p)).eval (stageSubmodule2 ξ E (standardFrame dep p) σ) =
      (G.InfiniteDepthScaling.CoordPolynomial dep s (V := ι → ZMod (p ^ n))).eval (G.stageSubspace ζ E σ) ∧
    scaledRelativeMass ξ E (standardFrame dep p) σ s = G.stageRelativeDimension s ζ E σ ∧
    ∀ (ω : ι → ℝ≥0) (γ : ℝ), (G.InfiniteDepthScaling.S dep s (V := ι → ResidueClosureWittVectors p) (.c ω γ)).eval (stageSubmodule2 ξ E (standardFrame dep p) σ) =
      (G.InfiniteDepthScaling.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (G.stageSubspace ζ E σ)

def translatedConstraintEvaluation : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ) (l : ℝ≥0) (E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n))
  (d : GaussianFiltrationData ζ κ (coordLevel dep) E) (P : Orthogonal2) (s : InfiniteDepthScaling) (σ : ℝ), AuxiliaryEstimates ζ ξ κ l → Nonempty (G.SignedDigitExpansion dep) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → ∀ (z : ι → ResidueClosureWittVectors p) (T : Finset ι) (θ : ℝ),
    (G.InfiniteDepthScaling.S dep s (.t z T θ)).eval (stageSubmodule2 ξ E (standardFrame dep p) σ) =
      d.interp.M P ⊓ translatedStage ξ E z T ((coordinatesOverSlots dep T).card * P.A - θ * P.N) ⊔ d.interp.CoordPolynomial P

def translatedDualityLiftExistence : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]
  (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : GeometricPoint2 p Ω (coordLevel dep) κ) (P : Orthogonal2) (D : ℕ) (m : AsympMonotone X P D), wittDualityLiftingStatement →
  P.withinBounds (coordLevel dep) κ → P.R + P.Δ + 3 ≤ p →
  ∃ (h : WittLiftWithBasis p (dep := dep) m.a.T D P.N) (χ : (ι → ResidueClosureWittVectors p) → CoordPolynomial (PrimeFieldClosure p) dep),
    (∀ y, IsTranslatedDualityElement h.π (χ y) y) ∧ ∀ x y, IsCompatibleOver D x y → HasGradedWittApproximation D m.a.T h.ϱ (χ y) x

def curveImageInTranslatedStage : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ) (l : ℝ≥0) (E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n))
  (P : Orthogonal2) (s : Finset (ι → ResidueClosureWittVectors p)), asymptoticWittTransportStatement → gaussianWittActionApproximation → p ≠ 2 → (∀ i, dep i ≤ n) →
  AuxiliaryEstimates ζ ξ κ l → Uniform2 (fun ω α => E α ω) → P.withinBounds (coordLevel dep) κ →
  ∃ (d : GaussianFiltrationData ζ κ (coordLevel dep) E) (D : ℕ) (m : AsympMonotone d.interp P D), ∀ y ∈ s, ∀ x, IsCompatibleOver D x y → ∀ T : Finset ι,
    (coordinatesOverSlots dep T).Nonempty → ∀ d' (a : ℝ), a ≤ ∑ β ∈ coordinatesOverSlots dep T, (P.A + P.Δ - 3 - AuxiliaryEstimate.relativeDimensionGain p (coordLevel dep) D d' β) →
      (m.a.G.sub2 {d'}).mapEnd (evaluate2 m.a.T x) ≤
        m.lift (translatedStage ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T a)

def translatedStageDimensionEquality : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ) (l : ℝ≥0) (E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n))
  (d : GaussianFiltrationData ζ κ (coordLevel dep) E) (P : Orthogonal2), stageFrameInvariance → AuxiliaryEstimates ζ ξ κ l → P.withinBounds (coordLevel dep) κ →
  ∀ (z : ι → ResidueClosureWittVectors p) (T : Finset ι) (a : ℝ), (coordinatesOverSlots dep T).Nonempty →
    FiniteRankModel.size2 (d.interp.M P ⊓ translatedStage ξ E z T a ⊔ d.interp.CoordPolynomial P) =
      FiniteRankModel.size2 (d.interp.M P ⊓ d.interp.Y 0 (ratIndicator (coordinatesOverSlots dep T)) 0 a ⊔ d.interp.CoordPolynomial P)

def LiesOverExistence : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] (D : ℕ)
  (y : ι → ResidueClosureWittVectors p), ∃ x : CoordIndex dep → ResidueClosureWittVectors p, IsCompatibleOver D x y

def finiteTranslatedFiltrationExistence : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ) (l : ℝ≥0) (E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n))
  (P : Orthogonal2) (ok : P.withinBounds (coordLevel dep) κ) (hCut3 : P.R + P.Δ + 3 ≤ p) (s : Finset (ι → ResidueClosureWittVectors p)), p ≠ 2 →
  (∀ i, dep i ≤ n) → AuxiliaryEstimates ζ ξ κ l → Uniform2 (fun ω α => E α ω) →
  ∃ (d : GaussianFiltrationData ζ κ (coordLevel dep) E) (D : ℕ) (m : AsympMonotone d.interp P D) (h : WittLiftWithBasis p (dep := dep) m.a.T D P.N), ∀ y ∈ s,
    ∀ T : Finset ι, (coordinatesOverSlots dep T).Nonempty →
      TranslatedFiltrationData (G.comparisonData d ok hCut3 h) y T (translatedStage ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T)

def translatedFiltrationReduction : Prop := wittDualityLiftingStatement → asymptoticWittTransportStatement → stageFrameInvariance → gaussianWittActionApproximation → translatedDualityLiftExistence →
  curveImageInTranslatedStage → translatedStageDimensionEquality → LiesOverExistence → finiteTranslatedFiltrationExistence

def constraintPlaneModelReduction : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ) (l : ℝ≥0) (E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n))
  (d : GaussianFiltrationData ζ κ (coordLevel dep) E) (P : Orthogonal2) (ok : P.withinBounds (coordLevel dep) κ) (hCut3 : P.R + P.Δ + 3 ≤ p) (D : ℕ) (m : AsympMonotone d.interp P D)
  (h : WittLiftWithBasis p (dep := dep) m.a.T D P.N) (s : InfiniteDepthScaling) (σ : ℝ) (k : ℕ) {V : Type} (y : V → ι → ResidueClosureWittVectors p) (a : Constraint ι V),
  StandardFrameEvaluation → translatedConstraintEvaluation → AuxiliaryEstimates ζ ξ κ l → (∀ i, 0 < dep i ∧ dep i ≤ n) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → a.withinBounds k →
  (∀ v T θ, a = .t v T θ → (coordinatesOverSlots dep T).Nonempty → TranslatedFiltrationData (G.comparisonData d ok hCut3 h) (y v) T
      (translatedStage ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y v i)) T)) →
  IsTranslatedOrOriginalPair (G.comparisonData d ok hCut3 h)
    ((G.InfiniteDepthScaling.S dep s (G.mapConstraint (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
      (stageSubmodule2 ξ E (standardFrame dep p) σ)) (constraintAnnihilator p dep P.N y a)

def standardFrameComparisonReduction : Prop := finiteTranslatedFiltrationExistence → StandardFrameEvaluation → translatedConstraintEvaluation → constraintPlaneModelReduction → latticeExpressionComparisonBound → standardComparisonOfOrthogonalData

end ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
