/- Reading edition
Defines conditions relating disk derivative estimates to frame and determinant bounds,
viscosity inequalities for period weights, and uniform root bounds on a parameter ball.
-/

import P.Arithmetic.V.VolumeAndHyperbolicHeightStatements
import P.Arithmetic.P.PeriodWeightSmoothingAndSectionBounds
import P.Hyperbolicity.W.WeightEnvelopesAndPeriodFrames

noncomputable section

open MeasureTheory Metric Set Filter Topology MvPolynomial

namespace ArithmeticCore.Brody2
open Hyperbolic2 Hyperbolic2.Log2 V.Vojta

def TransformedFrameGramBound : Prop := ∀ (N n : ℕ) (C : Log2.MetricCone3 N n) (φ : ComplexVec N → ℝ) (x : ComplexVec N) (D : ℝ)
  (g : ComplexVec N ≃ₗ[ℂ] ComplexVec N) (c : Fin n → ComplexVec C.R), C.isAdmissibleWeight2 0 φ → x ∈ C.openLocus → C.toPair.LowerBoundCondition 0 x →
  (∀ X, C.toPair.IsSmoothFormDisk X → X 0 = x → projectiveMetricSq (g x) (g (deriv X 0)) ≤ D) → C.IsPolyBasis x c →
    blockMinGram (Fin.cons (g x) fun j => g (evalFieldCombination C.field x (c j)) : Fin (n + 1) → ComplexVec N) ≤
      normSq2 (g x) ^ (n + 1) * Real.exp (D + C.weightedLogGramPotential 0 φ x c)

def ProjectedFrameDeterminantBound : Prop := ∀ (N n : ℕ) (C : Log2.MetricCone3 N n) (φ : ComplexVec N → ℝ) (x : ComplexVec N) (L : ℝ)
  (P : ComplexVec N →L[ℂ] ComplexVec n) (c : Fin n → ComplexVec C.R), C.isAdmissibleWeight2 0 φ → x ∈ C.openLocus → C.toPair.LowerBoundCondition 0 x →
  0 < L → P x = 0 → (∀ X, C.toPair.IsSmoothFormDisk X → X 0 = x → normSq2 (P (deriv X 0)) ≤ L) → C.IsPolyBasis x c →
    ‖(Matrix.of fun j => P (evalFieldCombination C.field x (c j))).det‖ ^ 2 ≤ 3 * L ^ n * Real.exp (C.weightedLogGramPotential 0 φ x c)

def ChartEnvelopeViscosityBound : Prop := ∀ (N n : ℕ) (C : Log2.MetricCone3 N n) (U : Set (ComplexVec n)) (χ : ComplexVec n → ComplexVec N)
  (c : ComplexVec n → Fin n → ComplexVec C.R) (g : ComplexVec n → ℂ) (w : ComplexVec n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U →
  AnalyticOnNhd ℂ c U → AnalyticOnNhd ℂ g U → (∀ t ∈ U, C.IsFrame2 (χ t) (chartFrame2 χ t) ∧ C.IsPolyBasis (χ t) (c t) ∧
    (∀ j, evalFieldCombination C.field (χ t) (c t j) = fderiv ℂ χ t (restrictToVar j)) ∧ g t ≠ 0 ∧
    w t = C.weightedLogGramPotential 0 (C.infimumEnvelope 0) (χ t) (c t) - (1 + 0) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.isAdmissibleWeight2 0 φ → -D ≤ φ (χ s)) →
  ∀ t ∈ U, viscosityLeviBoundAt (Real.exp (C.weightedLogGramPotential 0 (C.infimumEnvelope 0) (χ t) (c t))) w t

def Preliminaries4 {N n : ℕ} (C : Pair N n) (η : ComplexVec N → ComplexVec n) (L : ℝ) (x : ComplexVec N) : Prop := AnalyticAt ℂ η x ∧
  fderiv ℂ η x x = 0 ∧ ∀ X, C.IsSmoothFormDisk X → X 0 = x → normSq2 (fderiv ℂ η x (deriv X 0)) ≤ L

def PeriodWeightJacobianBound : Prop := ∀ (M n : ℕ) (C : Pair (M + 1) n) (Z : PeriodRepresentation n) (u : Log2.PeriodFrame C Z),
  0 < n → (∀ p ∈ Z.periodPoints2, ∃ D, ∀ᶠ x in 𝓝 (Z.ratio_const_of_sq_eq u.num 1 p), C.hasTangentGrowthBound x D) →
  (∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.periodPoints2, eval p.1 h ≠ 0 → C.LowerBoundCondition 0 (Z.ratio_const_of_sq_eq u.num 1 p)) →
  ∃ (w : ComplexVec n × ℂ → ℝ) (A : ℝ), Z.isViscosityPshOnBranches w ∧ (∀ p ∈ Z.periodPoints2, w p ≤ A + 1 * Real.log (1 + normSq2 p.1) -
      ((n + 1) * (C.k + 1) + 1 : ℕ) * Real.log (normSq2 (Z.ratio_const_of_sq_eq u.num 1 p))) ∧
    ∀ (η : ComplexVec (M + 1) → ComplexVec n) (L : ℝ) U t, 0 < L → Z.IsLocalSection U t →
      (∀ ξ ∈ U, Preliminaries4 C η L (Z.ratio_const_of_sq_eq u.num 1 (ξ, t ξ))) → ∀ ξ ∈ U,
        viscosityLeviBoundAt ((3 * L ^ n)⁻¹ * complexJacobianNormSq (fun ζ => η (Z.ratio_const_of_sq_eq u.num 1 (ζ, t ζ))) ξ) (fun ζ => w (ζ, t ζ)) ξ

def HomogeneousRatioDiskDerivativeBound : Prop := ∀ (N n M e : ℕ) (C : Pair N n) (S : Set (ComplexVec (M + 1)))
  (a₀ : Fin (M + 1) → MvPolynomial (Fin N) ℂ) (T : Fin n → Fin (M + 1)) (c R : ℝ), 0 ∉ S →
  (∀ y ∈ S, ∀ a : ℂ, a ≠ 0 → a • y ∈ S) → HasDiscDerivativeBound S c → (∀ i, (a₀ i).IsHomogeneous e) → Function.Injective T →
  (∀ y ∈ C.openLocus, ∃ a : Fin (M + 1) → MvPolynomial (Fin N) ℂ, (fun i => eval y (a i)) ∈ S ∧
    ∀ z ∈ C.periodPoints2, ∀ i j, eval z (a i * a₀ j) = eval z (a j * a₀ i)) →
  ∀ x ∈ C.openLocus, eval x (a₀ 0) ≠ 0 → normSq2 (fun i => eval x (a₀ i) / eval x (a₀ 0)) ≤ R →
    Preliminaries4 C (fun y j => eval y (a₀ (T j)) / eval y (a₀ 0)) (c * R ^ 2) x

def GenericComplexSpecialisation : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (u : ι → K), IsTranscendenceBasis k τ → ∃ f : MvPolynomial (Fin n) k, f ≠ 0 ∧
    ∀ η : ComplexVec n, aeval η f ≠ 0 → ∃ z : ι → ℂ, ∀ H : MvPolynomial (Fin n ⊕ ι) k,
      aeval (Sum.elim τ u) H = 0 → aeval (Sum.elim η z) H = 0

def UniformRootBoundOnBall (G : ℕ → ℕ) : Prop := ∀ (g n N : ℕ) (H : Fin N → MvPolynomial (Option (Fin n)) ℤ), n + N ≤ g →
  (∀ b, H b ≠ 0 ∧ Bounded2 g (H b)) → ∃ baseMap : ComplexVec n, ∀ η ∈ ball baseMap (G g : ℝ)⁻¹, ∀ b (x : ℂ),
    aeval (fun o : Option (Fin n) => o.elim x η) (H b) = 0 → ‖x‖ ≤ G g

def TransformedFrameGramBoundStep : Prop := leviFormCalculus → GramExistenceAndDeterminantChange → ConeGeometry3 → PairFrameProperties → Log2.FormRepresentationInput → Log2.AdmissiblePotentialLowerBound → TransformedFrameGramBound
def ProjectedFrameDeterminantBoundStep : Prop := GramExistenceAndDeterminantChange → ConeGeometry3 → PairFrameProperties → TransformedFrameGramBound → ProjectedFrameDeterminantBound
def ChartEnvelopeViscosityBoundStep : Prop := leviFormCalculus → GramExistenceAndDeterminantChange → ConeGeometry3 → TensorValuationExtension → Log2.FormRepresentationInput → Log2.AdmissibleWeightStability → Log2.StrictMinorantOfLocalApproximation →
  ChartEnvelopeViscosityBound
def PeriodWeightJacobianBoundStep : Prop := holomorphicMeanValueAndMontel → GramExistenceAndDeterminantChange → mongeAmpereLeviBounds → PairFrameProperties → Log2.MetricMatrixExists → Log2.AdmissibleWeightStability →
  Log2.AdmissiblePotentialLowerBound → Log2.ChartEnvelopeViscosityCondition → ProjectedFrameDeterminantBound → ChartEnvelopeViscosityBound → PeriodWeightJacobianBound
def HomogeneousRatioDerivativeStep : Prop := GramExistenceAndDeterminantChange → HomogeneousRatioDiskDerivativeBound
def UniformRootBoundLiftStep : Prop := ∀ G G', Lift G G' → UniformRootBoundOnBall G'

end ArithmeticCore.Brody2
