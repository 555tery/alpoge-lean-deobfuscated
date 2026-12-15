/- Reading edition
Defines stability and minorant conditions for admissible weights, viscosity bounds for
chart envelopes, and period frame hypotheses connecting polynomial growth to disk
estimates.
-/

import P.Hyperbolicity.L.LogConeMetricsAndExtremalDisks

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2

def AdmissibleWeightStability : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ), 0 < n → (∃ c : ℝ, C.isAdmissibleWeight2 δ fun _ => c) ∧
  (∀ φ, C.isAdmissibleWeight2 δ φ → ∀ᶠ δ' in 𝓝 δ, C.isAdmissibleWeight2 δ' φ) ∧
  (∀ φ, isScaleInvariantSmooth φ → ∀ y ∈ C.periodPoints2, (∀ c : ℂ, c ≠ 0 → C.IsGoodPoint3 δ φ y → C.IsGoodPoint3 δ φ (c • y)) ∧
    (y ∉ C.openLocus → C.IsGoodPoint3 δ φ y) ∧ ∀ V, C.IsTangent2 y V → C.tripleForm δ φ y V < 0 → C.IsGoodPoint3 δ φ y) ∧
  ∀ φ, isScaleInvariantSmooth φ → ∀ S ⊆ C.periodPoints2, IsCompact S → (∀ y ∈ S, C.IsGoodPoint3 δ φ y) → ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.periodPoints2 →
    ∀ ψ, φ y - η ≤ ψ y → (∀ V, C.IsTangent2 y V → leviForm2 ψ y V ≤ leviForm2 φ y V + η * projectiveMetricSq y V) → C.IsGoodPoint3 δ ψ y

def AdmissibleWeightMinorant : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ ψ : ComplexVec N → ℝ) (η : ℝ), 0 < n → 0 < η →
  C.isAdmissibleWeight2 δ φ → isScaleInvariantSmooth ψ → (∀ y ∈ C.periodPoints2, ψ y ≤ φ y + η → C.IsGoodPoint3 δ ψ y) →
    ∃ χ, C.isAdmissibleWeight2 δ χ ∧ ∀ y ∈ C.periodPoints2, χ y ≤ φ y ∧ χ y ≤ ψ y + η

def StrictMinorantOfLocalApproximation : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (ψ : ComplexVec N → ℝ) (y : ComplexVec N), 0 < n →
  isScaleInvariantSmooth ψ → C.IsGoodPoint3 δ ψ y → (∀ᶠ z in 𝓝[C.periodPoints2] y, ∀ η > 0, ∃ φ, C.isAdmissibleWeight2 δ φ ∧ φ z < ψ z + η) →
    ∃ φ, C.isAdmissibleWeight2 δ φ ∧ φ y < ψ y

def ChartEnvelopeViscosityCondition : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (U : Set (ComplexVec n)) (χ : ComplexVec n → ComplexVec N)
  (c : ComplexVec n → Fin n → ComplexVec C.R) (g : ComplexVec n → ℂ) (w : ComplexVec n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U →
  AnalyticOnNhd ℂ c U → AnalyticOnNhd ℂ g U → (∀ t ∈ U, C.IsFrame2 (χ t) (chartFrame2 χ t) ∧ C.IsPolyBasis (χ t) (c t) ∧
    (∀ j, evalFieldCombination C.field (χ t) (c t j) = fderiv ℂ χ t (restrictToVar j)) ∧ g t ≠ 0 ∧
    w t = C.weightedLogGramPotential δ (C.infimumEnvelope δ) (χ t) (c t) - (1 + δ) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.isAdmissibleWeight2 δ φ → -D ≤ φ (χ s)) →
  IsExpBounded2 U w ∧ ∀ t ∈ U, ∃ r > 0, ∃ c > 0, isViscosityMongeAmpereBound (ball t r) c w

def LocalBoundOfConstantEntireCurves : Prop := ∀ (N n M e e' : ℕ) (C : Pair N n) (S Δ : Set (ComplexVec M)) (a₀ : Fin M → MvPolynomial (Fin N) ℂ)
  (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ), 0 ∉ S → (∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) →
  importedHyperbolicModulo S Δ → 0 < e → (∀ i, (b i).IsHomogeneous e) → (∀ i, (a₀ i).IsHomogeneous e') →
  (∀ y ∈ C.openLocus, ∃ a : Fin M → MvPolynomial (Fin N) ℂ, (fun i => MvPolynomial.eval y (a i)) ∈ S ∧
    ∀ z ∈ C.periodPoints2, ∀ i j, MvPolynomial.eval z (a i * a₀ j) = MvPolynomial.eval z (a j * a₀ i)) →
  (∀ y ∈ C.periodPoints2, ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a₀ i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.openLocus, MvPolynomial.eval y h ≠ 0 → (fun i => MvPolynomial.eval y (a₀ i)) ∉ Δ →
    ∃ D, ∀ᶠ x in 𝓝 y, C.hasTangentGrowthBound x D

def partner_orientation_spec {A : Type} [CommRing A] {r N P : ℕ} (l : Fin N → (Fin r → Fin P) → A) (y : Fin N → A)
    (B : Fin r → Fin P → A) : A := ∑ i, ∑ α, l i α * (y i * columnMinor B α)

structure PeriodFrame {M n : ℕ} (C : Pair (M + 1) n) (Z : PeriodRepresentation n) where
  num : Fin (M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)
  lift : Fin n → Fin C.R → Polynomial (MvPolynomial (Fin n) ℂ)
  coeff : Fin (M + 1) → (Fin (n + 1) → Fin C.P) → ℂ
  num_zero : num 0 = Polynomial.C (Z.additional_joint_input_proof ^ 1)
  basis : ∀ p ∈ Z.periodPoints2, Z.ratio_const_of_sq_eq num 1 p ∈ C.openLocus ∧ C.IsPolyBasis (Z.ratio_const_of_sq_eq num 1 p) fun j => Z.ratio_const_of_sq_eq (lift j) 1 p
  derivRatio2 : ∀ U t, Z.IsLocalSection U t → ∀ ξ ∈ U, ∀ j, fderiv ℂ (fun ζ => Z.ratio_const_of_sq_eq num 1 (ζ, t ζ)) ξ (restrictToVar j) =
    evalFieldCombination C.field (Z.ratio_const_of_sq_eq num 1 (ξ, t ξ)) (Z.ratio_const_of_sq_eq (lift j) 1 (ξ, t ξ))
  compare : ∃ B : ℝ, ∀ p ∈ Z.periodPoints2, ∀ W, W = C.valueFrame (Z.ratio_const_of_sq_eq num 1 p) (fun j => Z.ratio_const_of_sq_eq (lift j) 1 p) →
    normSq2 (Z.ratio_const_of_sq_eq num 1 p) * blockMinGram W ≤ B * (‖partner_orientation_spec coeff (Z.ratio_const_of_sq_eq num 1 p) W‖ ^ 2 * (1 + normSq2 p.1)) ∧
    ‖partner_orientation_spec coeff (Z.ratio_const_of_sq_eq num 1 p) W‖ ^ 2 * (1 + normSq2 p.1) ≤ B * (normSq2 (Z.ratio_const_of_sq_eq num 1 p) * blockMinGram W)

def LowerLengthBoundOfPolynomialGrowth : Prop := ∀ (M n e m j : ℕ) (C : Pair (M + 1) n) (Z : PeriodRepresentation n) (u : PeriodFrame C Z)
  (A B : MvPolynomial (Fin (M + 1)) ℂ) (δ c : ℝ), A.IsHomogeneous e → B.IsHomogeneous e → 0 < m →
  (j : ℝ) ≤ (1 + δ) * m → (∀ y ∈ C.periodPoints2, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.periodPoints2, y = y 0 • Z.ratio_const_of_sq_eq u.num 1 p) →
  (∀ p ∈ Z.periodPoints2, ‖MvPolynomial.eval (Z.ratio_const_of_sq_eq u.num 1 p) A‖ ^ 2 * normSq2 (Z.ratio_const_of_sq_eq u.num 1 p) ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
    c * ‖MvPolynomial.eval (Z.ratio_const_of_sq_eq u.num 1 p) B‖ ^ 2 * (1 + normSq2 p.1) ^ j) →
  ∀ p ∈ Z.periodPoints2, MvPolynomial.eval (Z.ratio_const_of_sq_eq u.num 1 p) (A * B) ≠ 0 → C.LowerBoundCondition δ (Z.ratio_const_of_sq_eq u.num 1 p)

def PeriodWeightExistence : Prop := ∀ (M n : ℕ) (C : Pair (M + 1) n) (Z : PeriodRepresentation n) (u : PeriodFrame C Z) (δ : ℝ),
  0 < n → 0 ≤ δ → (∀ p ∈ Z.periodPoints2, ∃ D, ∀ᶠ x in 𝓝 (Z.ratio_const_of_sq_eq u.num 1 p), C.hasTangentGrowthBound x D) →
  (∀ δ' > δ, ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.periodPoints2, MvPolynomial.eval p.1 h ≠ 0 →
    C.LowerBoundCondition δ' (Z.ratio_const_of_sq_eq u.num 1 p)) →
  ∃ (w : ComplexVec n × ℂ → ℝ) (A : ℝ), Z.hasLocalMongeAmpereBound w ∧ ∀ p ∈ Z.periodPoints2, w p ≤ A + (1 + δ) * Real.log (1 + normSq2 p.1) -
    ((n + 1) * (C.k + 1) + 1 : ℕ) * Real.log (normSq2 (Z.ratio_const_of_sq_eq u.num 1 p))

end ArithmeticCore.Hyperbolic2.Log2
