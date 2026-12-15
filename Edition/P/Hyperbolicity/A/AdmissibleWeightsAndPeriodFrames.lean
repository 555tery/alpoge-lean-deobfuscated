/- Reading edition
Defines conditions for perturbing admissible weights, controlling their lower envelope and
transferring projective derivative and growth bounds to polynomial frames on period
representations.
-/

import P.Hyperbolicity.C.ConeDiscVariationConditions
import P.Hyperbolicity.P.PeriodRepresentationAnalyticConditions

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2

def AdmissibleWeightStability : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ), 0 < n → (∃ c : ℝ, C.isAdmissibleWeight2 δ fun _ => c) ∧
  (∀ φ, C.isAdmissibleWeight2 δ φ → ∀ᶠ δ' in 𝓝 δ, C.isAdmissibleWeight2 δ' φ) ∧
  (∀ φ, isScaleInvariantSmooth φ → ∀ y ∈ C.periodPoints2, (∀ c : ℂ, c ≠ 0 → C.IsGoodPoint3 δ φ y → C.IsGoodPoint3 δ φ (c • y)) ∧
    ∀ V, C.IsTangent2 y V → C.tripleForm δ φ y V < 0 → C.IsGoodPoint3 δ φ y) ∧
  ∀ φ, isScaleInvariantSmooth φ → ∀ S ⊆ C.periodPoints2, IsCompact S → (∀ y ∈ S, C.IsGoodPoint3 δ φ y) → ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.periodPoints2 →
    ∀ ψ, φ y - η ≤ ψ y → (∀ V, C.IsTangent2 y V → leviForm2 ψ y V ≤ leviForm2 φ y V + η * projectiveMetricSq y V) → C.IsGoodPoint3 δ ψ y

def SmallTransversePerturbation : Prop := ∀ (N n : ℕ) (C : Cone N n) (f : ComplexVec N → ℝ), isScaleInvariantSmooth f → ∀ η > 0,
  ∃ g : ComplexVec N → ℝ, isScaleInvariantSmooth g ∧ (∀ y, y ≠ 0 → |g y| ≤ η ∧ ∀ V, |leviForm2 g y V| ≤ η * projectiveMetricSq y V) ∧
    ∀ y ∈ C.periodPoints2, f y + g y = 0 → ∃ V, C.IsTangent2 y V ∧ fderiv ℝ (f + g) y V ≠ 0

def AdmissibleWeightMinorant : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ ψ : ComplexVec N → ℝ) (η : ℝ), 0 < n → 0 < η →
  C.isAdmissibleWeight2 δ φ → isScaleInvariantSmooth ψ → (∀ y ∈ C.periodPoints2, ψ y ≤ φ y + η → C.IsGoodPoint3 δ ψ y) →
    ∃ χ, C.isAdmissibleWeight2 δ χ ∧ ∀ y ∈ C.periodPoints2, χ y ≤ φ y ∧ χ y ≤ ψ y + η

def StrictMinorantOfLocalApproximation : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (ψ : ComplexVec N → ℝ) (y : ComplexVec N), 0 < n →
  isScaleInvariantSmooth ψ → C.IsGoodPoint3 δ ψ y → (∀ᶠ z in 𝓝[C.periodPoints2] y, ∀ η > 0, ∃ φ, C.isAdmissibleWeight2 δ φ ∧ φ z < ψ z + η) →
    ∃ φ, C.isAdmissibleWeight2 δ φ ∧ φ y < ψ y

def TensorValuationExtension : Prop := ∀ (N n : ℕ) (χ : ComplexVec n → ComplexVec N) (t₀ : ComplexVec n) (ψ : ComplexVec n → ℝ), AnalyticAt ℂ χ t₀ →
  LinearIndependent ℂ (chartFrame2 χ t₀) → (∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ ψ t) →
    ∃ φ, isScaleInvariantSmooth φ ∧ ∀ᶠ t in 𝓝 t₀, φ (χ t) = ψ t

def ChartEnvelopeViscosityCondition : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (U : Set (ComplexVec n)) (χ : ComplexVec n → ComplexVec N)
  (g : ComplexVec n → ℂ) (w : ComplexVec n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U → AnalyticOnNhd ℂ g U →
  (∀ t ∈ U, C.IsFrame2 (χ t) (chartFrame2 χ t) ∧ g t ≠ 0 ∧
    w t = weightedLogGramPotential δ (C.infimumEnvelope δ) (χ t) (chartFrame2 χ t) - (1 + δ) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.isAdmissibleWeight2 δ φ → -D ≤ φ (χ s)) →
  IsExpBounded2 U w ∧ ∀ t ∈ U, ∃ r > 0, ∃ c > 0, isViscosityMongeAmpereBound (ball t r) c w

def NoEntireCurve2 {N : ℕ} (S : Set (ComplexVec N)) : Prop := ∀ f : ℂ → ComplexVec N, Differentiable ℂ f → (∀ z, f z ∈ S) →
  ∀ z w i j, f z i * f w j = f z j * f w i

def IsPuncturedClosedCone {N : ℕ} (S : Set (ComplexVec N)) : Prop :=
  0 ∉ S ∧ IsClosed (insert 0 S) ∧ ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S

def Brody2 : Prop := ∀ (N : ℕ) (S : Set (ComplexVec N)), IsPuncturedClosedCone S → NoEntireCurve2 S → ∃ D, ∀ X : ℂ → ComplexVec N,
  DifferentiableOn ℂ X (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) → projectiveMetricSq (X 0) (deriv X 0) ≤ D

def LocalBoundOfConstantEntireCurves : Prop := ∀ (N n M e : ℕ) (C : Cone N n) (S : Set (ComplexVec M)) (a : Fin M → MvPolynomial (Fin N) ℂ)
  (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ), IsPuncturedClosedCone S → NoEntireCurve2 S → 0 < e →
  (∀ i, (b i).IsHomogeneous e) → (∀ y ∈ C.periodPoints2, (fun i => MvPolynomial.eval y (a i)) ∈ insert 0 S ∧
    ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.periodPoints2, MvPolynomial.eval y h ≠ 0 → ∃ D, ∀ᶠ x in 𝓝 y, C.hasTangentGrowthBound x D

def partner_orientation_spec {R : Type} [CommRing R] {k N : ℕ} (l : Fin N → (Fin k → Fin N) → R) (y : Fin N → R)
    (B : Fin k → Fin N → R) : R := ∑ i, ∑ α, l i α * (y i * columnMinor B α)

structure PeriodFrame {M n : ℕ} (C : Cone (M + 1) n) (Z : PeriodRepresentation n) where
  e : ℕ
  num : Fin (n + 1) → Fin (M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)
  coeff : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ
  num_zero : num 0 0 = Polynomial.C (Z.additional_joint_input_proof ^ e)
  frame : ∀ p ∈ Z.periodPoints2, C.IsFrame2 (Z.ratio_const_of_sq_eq (num 0) e p) fun a => Z.ratio_const_of_sq_eq (num a) e p
  derivRatio2 : ∀ U t, Z.IsLocalSection U t → ∀ ξ ∈ U,
    chartFrame2 (fun ζ => Z.ratio_const_of_sq_eq (num 0) e (ζ, t ζ)) ξ = fun a => Z.ratio_const_of_sq_eq (num a) e (ξ, t ξ)
  compare : ∃ B : ℝ, ∀ p ∈ Z.periodPoints2,
    normSq2 (Z.ratio_const_of_sq_eq (num 0) e p) * blockMinGram (fun a => Z.ratio_const_of_sq_eq (num a) e p) ≤
      B * (‖partner_orientation_spec coeff (Z.ratio_const_of_sq_eq (num 0) e p) fun a => Z.ratio_const_of_sq_eq (num a) e p‖ ^ 2 * (1 + normSq2 p.1)) ∧
    ‖partner_orientation_spec coeff (Z.ratio_const_of_sq_eq (num 0) e p) fun a => Z.ratio_const_of_sq_eq (num a) e p‖ ^ 2 * (1 + normSq2 p.1) ≤
      B * (normSq2 (Z.ratio_const_of_sq_eq (num 0) e p) * blockMinGram fun a => Z.ratio_const_of_sq_eq (num a) e p)

def PeriodFrame.trivialAbelianVariety {M n : ℕ} {C : Cone (M + 1) n} {Z : PeriodRepresentation n} (u : PeriodFrame C Z) (p : ComplexVec n × ℂ) :
    ComplexVec (M + 1) := Z.ratio_const_of_sq_eq (u.num 0) u.e p

def LowerLengthBoundOfPolynomialGrowth : Prop := ∀ (M n e m j : ℕ) (C : Cone (M + 1) n) (Z : PeriodRepresentation n) (u : PeriodFrame C Z)
  (A B : MvPolynomial (Fin (M + 1)) ℂ) (δ c : ℝ), A.IsHomogeneous e → B.IsHomogeneous e → 0 < m →
  (j : ℝ) ≤ (1 + δ) * m → (∀ y ∈ C.periodPoints2, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.periodPoints2, y = y 0 • u.trivialAbelianVariety p) →
  (∀ p ∈ Z.periodPoints2, ‖MvPolynomial.eval (u.trivialAbelianVariety p) A‖ ^ 2 * normSq2 (u.trivialAbelianVariety p) ^ ((n + 2) * m) ≤
    c * ‖MvPolynomial.eval (u.trivialAbelianVariety p) B‖ ^ 2 * (1 + normSq2 p.1) ^ j) →
  ∀ p ∈ Z.periodPoints2, MvPolynomial.eval (u.trivialAbelianVariety p) (A * B) ≠ 0 → C.LowerBoundCondition δ (u.trivialAbelianVariety p)

def PeriodWeightExistence : Prop := ∀ (M n : ℕ) (C : Cone (M + 1) n) (Z : PeriodRepresentation n) (u : PeriodFrame C Z) (δ : ℝ),
  0 < n → 0 ≤ δ → (∀ p ∈ Z.periodPoints2, ∃ D, ∀ᶠ x in 𝓝 (u.trivialAbelianVariety p), C.hasTangentGrowthBound x D) →
  (∀ δ' > δ, ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.periodPoints2, MvPolynomial.eval p.1 h ≠ 0 →
    C.LowerBoundCondition δ' (u.trivialAbelianVariety p)) →
  ∃ (w : ComplexVec n × ℂ → ℝ) (A : ℝ), Z.hasLocalMongeAmpereBound w ∧
    ∀ p ∈ Z.periodPoints2, w p ≤ A + (1 + δ) * Real.log (1 + normSq2 p.1) - (n + 2 : ℕ) * Real.log (normSq2 (u.trivialAbelianVariety p))

end ArithmeticCore.Hyperbolic2
