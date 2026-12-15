/- Reading edition
Formulates trace dual approximation, bounded presentations of rings of integers,
generators of evaluation kernels, and quantitative lifting of truncated Taylor expansions.
-/

import P.NumberFields.N.NumberFieldWeightedCoefficientLifts

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial

section Defs
variable {F : Type} [Field F] [NumberField F]
def hasIntegralTracePairings {ι : Type} (b : ι → 𝓞 F) (g : F) : Prop := ∀ i, ∃ m : ℤ, Algebra.trace ℚ F (g * (b i : F)) = m
def nearTraceDual {ι : Type} (b : ι → 𝓞 F) (x : F) (ε : ℝ) : Prop := ∃ g, hasIntegralTracePairings b g ∧ house (x - g) ≤ ε
def hasBoundedTraceDualFrame (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) : Prop := (∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) ∧
  ∃ b' : Fin (finrank ℚ F) → F, (∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i = j then 1 else 0) ∧
    ∀ i, house (b' i) * G ≤ 4
def hasBoundedDenominatorApproximation (g : F) (R ε D : ℝ) : Prop := ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
  (∀ s : 𝓞 F, s ∈ I ↔ hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
  Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D
def taylorExpansion {r : ℕ} (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) (𝓞 F) :=
  aeval (fun i => C (s i) + X i) P
def congrBelowDegree {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (η η' : MvPolynomial (Fin r) R) : Prop :=
    ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = η'.coeff μ
def hasWeightedJetBound {r : ℕ} (ℓ : ℝ) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) (B : ℝ) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) ≤ B
def hasWeightedPolynomialBound {r : ℕ} (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) : Prop :=
  (∀ i, P.degreeOf i ≤ k) ∧ ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B
structure BoundedIntegralPresentationWithFrame {r : ℕ} (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) : Prop where
  jacobianMatrix : BoundedIntegralPresentation s Λ
  house_le_of_places : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  size : 0 ≤ ℓ ∧ ℓ * r ≤ Λ ∧ logApproximationScale F + Real.log (integralBasisConstant F) + r ≤ Λ
  frame : ∃ (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (G : ℝ), 0 < G ∧ hasBoundedTraceDualFrame (fun i => value2 s (c i)) G ∧
    ∀ i, WeightedCoefficientBound ℓ (c i) (2 * G)
end Defs

def boundedTraceFrameStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ),
    8 * dual_core_variant F * finrank ℚ F * idealApproximationConstant F ≤ g →
  ∃ (s : Fin (dual_core_variant F + 1) → 𝓞 F) (c : Fin (finrank ℚ F) → Finset (Fin (dual_core_variant F + 1)) → ℤ),
    (∀ i, house ((s i : 𝓞 F) : F) ≤ 2 * g ∧ ∀ w : InfinitePlace F, (g : ℝ) / 2 ≤ w (s i)) ∧
    hasBoundedTraceDualFrame (fun i => value2 s (c i)) ((2 * g) ^ dual_core_variant F * g) ∧
    ∀ i, WeightedCoefficientBound (Real.log (2 * g)) (c i) (2 * ((2 * g) ^ dual_core_variant F * g))
def traceDualMultiplierStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F) (G D ε : ℝ), 1 ≤ G →
  hasBoundedTraceDualFrame b G → 2 * Real.log (2 * finrank ℚ F * G) + 2 * logApproximationScale F + 5 ≤ D →
      0 < ε → ε ≤ Real.exp (-9 * D) →
  ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) ∧
    ∀ g, hasIntegralTracePairings b g → nearTraceDual b ((s : F) * g) ε → hasBoundedDenominatorApproximation g (Real.exp (7 * D)) ε D
def SimultaneousIntegralApproximation : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (D ε : ℝ),
    2 * logApproximationScale F + 5 ≤ D →
  0 < ε → ε ≤ 1 → (∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
    hasBoundedDenominatorApproximation (∑ g ∈ t, g) (Real.exp (7 * D)) ε D) →
  ∃ a : 𝓞 F, a ≠ 0 ∧ house (a : F) ≤ Real.exp (4 * D) ∧ ∀ g ∈ S, nearTraceDual (id : 𝓞 F → 𝓞 F) ((a : F) * g) ε
def boundedResidueLiftStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : 𝓞 F) (A : ℝ), a ≠ 0 → house (a : F) ≤ Real.exp A →
  ∃ t : Fin (3 * dual_core_variant F) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ idealApproximationConstant F * Real.exp A) ∧
    ∀ x : 𝓞 F, ∃ c, a ∣ x - value2 t c ∧ ∀ J, |(c J : ℝ)| ≤ 2 ^ dual_core_variant F * (Real.exp A + 2)
def boundedFrameDecompositionStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) →
    𝓞 F) (G : ℝ) (a : 𝓞 F) (A : ℝ),
  1 ≤ G → hasBoundedTraceDualFrame b G → a ≠ 0 → house (a : F) ≤ Real.exp A → logApproximationScale F + Real.log (2 * G) ≤ A →
  ∃ t : Fin (dual_core_variant F + 1) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ Real.exp (3 * A)) ∧ ∀ x : 𝓞 F,
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (dual_core_variant F + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i, value2 t (c i) * b i + a * x₁ ∧
      house (x₁ : F) ≤ Real.exp (10 * dual_core_variant F * A) ∧
      ∀ i J, |(c i J : ℝ)| ≤ Real.exp (10 * dual_core_variant F * A) * (1 + house ((a * x : 𝓞 F) : F))
def integerKernelApproximationStatement : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (ε : ℝ), 0 < ε →
  (∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ, M.mulVec k = 0 → ξ ⬝ᵥ k = 0) →
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∃ k : Fin N → ℤ, M.mulVec k = 0 ∧ ∀ j, |x j - k j| ≤ (N : ℝ) ^ 2 / ε
def boundedPresentationReduction : Prop := boundedTraceFrameStatement → traceDualMultiplierStatement →
    SimultaneousIntegralApproximation → boundedResidueLiftStatement → boundedFrameDecompositionStatement →
  integerKernelApproximationStatement → boundedPresentationStatement

def evaluationIdeal {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) : Ideal (MvPolynomial (Fin r) ℤ) :=
  RingHom.ker (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F)
def weightedPolynomialEstimates : Prop := ∀ (F : Type) [Field F] [NumberField F] (r k k' m : ℕ) (s : Fin r → 𝓞 F) (ℓ B B' : ℝ),
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) →
  (∀ P, hasWeightedPolynomialBound ℓ k P B → hasWeightedJetBound ℓ m (taylorExpansion s P) (Real.exp (2 * k * r) * B)) ∧
  (∀ P P', hasWeightedPolynomialBound (r := r) ℓ k P B → hasWeightedPolynomialBound ℓ k' P' B' →
      hasWeightedPolynomialBound ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B'))) ∧
  ∀ c, WeightedCoefficientBound ℓ c B → ∃ P, hasWeightedPolynomialBound ℓ 1 P B ∧ aeval s P = value2 s c
def translatedPresentationExtension : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F)
  (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (Λ ℓ : ℝ), BoundedIntegralPresentation s Λ → (∀ i, s' (e i) = s i + v i) → 1 ≤ ℓ → ℓ * r' ≤ Λ →
  (∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) → (∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ) → BoundedIntegralPresentation s' (10 * Λ + 5)
def weightedValueLiftStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r →
    𝓞 F) (ℓ Λ : ℝ), BoundedIntegralPresentationWithFrame s ℓ Λ →
  ∀ x : 𝓞 F, ∃ c, value2 s c = x ∧ WeightedCoefficientBound ℓ c (8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ))
def boundedKernelGeneratorsStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ),
  BoundedIntegralPresentationWithFrame s ℓ Λ → ∃ κ : Fin (4 ^ r) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range κ) = evaluationIdeal s ∧
    ∀ j, hasWeightedPolynomialBound ℓ 2 (κ j) (Real.exp (8 * Λ))
def differentLinearLiftStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) (δ : 𝓞 F),
  BoundedIntegralPresentationWithFrame s ℓ Λ → δ ∈ differentIdeal ℤ (𝓞 F) → house (δ : F) ≤ Real.exp Λ →
  ∀ i, ∃ P, congrBelowDegree 2 (taylorExpansion s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) ∧
      hasWeightedPolynomialBound ℓ 4 P (Real.exp (40 * Λ))
def scaledJetSurjectivityStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F),
  Function.Surjective (value2 s) → (∀ i, ∃ P, congrBelowDegree 2 (taylorExpansion s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, congrBelowDegree m (taylorExpansion s P) (C (δ ^ m ^ 3) * η)
def maximalIdealGeneratorsStatement : Prop := ∀ (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ)) (p : ℕ), M.IsMaximal → p.Prime →
  (p : MvPolynomial (Fin r) ℤ) ∈ M → ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range g) = M
def localKernelGeneratorsStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
  (M : Ideal (MvPolynomial (Fin r) ℤ)), Function.Surjective (value2 s) → M.IsMaximal → evaluationIdeal s ≤ M →
  ∃ f : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, f i ∈ evaluationIdeal s) ∧ ∃ t ∉ M, ∀ P ∈ evaluationIdeal s,
      t * P ∈ Ideal.span (Set.range f)
def taylorVanishingImpliesKernelPower : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F), δ ≠ 0 →
  Function.Surjective (value2 s) → (∀ i, ∃ P, congrBelowDegree 2 (taylorExpansion s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ P, congrBelowDegree a (taylorExpansion s P) 0 → P ∈ evaluationIdeal s ^ a
def leadingJetLiftStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r →
    𝓞 F) (ℓ Λ B : ℝ), BoundedIntegralPresentationWithFrame s ℓ Λ →
  1 ≤ B → ∀ P, congrBelowDegree a (taylorExpansion s P) 0 → hasWeightedJetBound ℓ (a + 1) (taylorExpansion s P) B →
    ∃ P', congrBelowDegree (a + 1) (taylorExpansion s P') (taylorExpansion s P) ∧ hasWeightedPolynomialBound ℓ (4 *
        a + 1) P' (Real.exp (70 * (a + 1) ^ 2 * Λ) * B)
def approximateJetLiftStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r →
    𝓞 F) (ℓ Λ B : ℝ), BoundedIntegralPresentationWithFrame s ℓ Λ →
  0 ≤ B → ∀ η, hasWeightedJetBound ℓ m η B → ∃ P, hasWeightedJetBound ℓ m (η - taylorExpansion s P) (Real.exp (10 * m * Λ)) ∧
    hasWeightedPolynomialBound ℓ (3 * m) P (Real.exp (30 * m ^ 3 * (r + dual_core_variant F)) * B + Real.exp (3 * m * Λ))
def exactJetLiftStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r →
    𝓞 F) (ℓ Λ B : ℝ), BoundedIntegralPresentationWithFrame s ℓ Λ →
  0 ≤ B → ∀ P, hasWeightedJetBound ℓ m (taylorExpansion s P) B → ∃ P', congrBelowDegree m (taylorExpansion s P') (taylorExpansion s P) ∧
    hasWeightedPolynomialBound ℓ (4 * m) P' (Real.exp (30 * m ^ 3 * (r + dual_core_variant F)) * B + Real.exp (200 * m ^ 3 * Λ))
def distinguishedCoordinateStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ : 𝓞 F), δ ≠ 0 → ∃ θ : 𝓞 F,
  house (θ : F) ≤ idealApproximationConstant F * house (δ : F) ^ 2 ∧ ∀ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ : Fin r) (v : ℤ), s i₁ = θ + v →
    Function.Surjective (value2 s) → (∀ i, ∃ P, congrBelowDegree 2 (taylorExpansion s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
    ∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), congrBelowDegree 2 (taylorExpansion s P) (X i - C a * X i₁)

end ArithmeticCore.NumberFields
