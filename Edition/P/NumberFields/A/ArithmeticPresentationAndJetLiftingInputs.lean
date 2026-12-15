/- Reading edition
Defines trace dual approximation, weighted Taylor bounds and presentation hypotheses, and
specifies how lattice estimates and polynomial lifting statements combine to yield bounded
and weighted presentations.
-/

import P.NumberFields.W.WeightedIntegralLiftsAndShiftFlags

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial

section Defs
variable {F : Type} [Field F] [NumberField F]
def hasIntegralTracePairings {ι : Type} (b : ι → 𝓞 F) (g : F) : Prop :=
  ∀ i, ∃ m : ℤ, Algebra.trace ℚ F (g * (b i : F)) = m
def nearTraceDual {ι : Type} (b : ι → 𝓞 F) (x : F) (ε : ℝ) : Prop := ∃ g, hasIntegralTracePairings b g ∧ house (x - g) ≤ ε
def hasBoundedTraceDualFrame (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) : Prop :=
  (∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) ∧
  ∃ b' : Fin (finrank ℚ F) → F, (∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i =
      j then 1 else 0) ∧
    ∀ i, house (b' i) * G ≤ 4
def hasBoundedDenominatorApproximation (g : F) (R ε D : ℝ) : Prop := ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
  (∀ s : 𝓞 F, s ∈ I ↔ hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
  Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤
      finrank ℚ F * D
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
  frame : ∃ (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (G : ℝ), 0 < G ∧
      hasBoundedTraceDualFrame (fun i => value2 s (c i)) G ∧
    ∀ i, WeightedCoefficientBound ℓ (c i) (2 * G)
end Defs

def boundedTraceFrameStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ),
    8 * dual_core_variant F * finrank ℚ F * idealApproximationConstant F ≤ g →
  ∃ (s : Fin (dual_core_variant F + 1) → 𝓞 F) (c : Fin (finrank ℚ F) → Finset (Fin (dual_core_variant F + 1)) → ℤ),
    (∀ i, house ((s i : 𝓞 F) : F) ≤ 2 * g ∧ ∀ w : InfinitePlace F, (g : ℝ) / 2 ≤ w (s i)) ∧
    hasBoundedTraceDualFrame (fun i => value2 s (c i)) ((2 * g) ^ dual_core_variant F * g) ∧
    ∀ i, WeightedCoefficientBound (Real.log (2 * g)) (c i) (2 * ((2 * g) ^ dual_core_variant F * g))
def traceDualMultiplierStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (G D ε : ℝ), 1 ≤ G →
  hasBoundedTraceDualFrame b G → 2 * Real.log (2 * finrank ℚ F * G) + 2 * logApproximationScale F + 5 ≤ D → 0 < ε → ε ≤
      Real.exp (-9 * D) →
  ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) ∧
    ∀ g, hasIntegralTracePairings b g → nearTraceDual b ((s : F) * g) ε → hasBoundedDenominatorApproximation g (Real.exp (7 * D)) ε D
def SimultaneousIntegralApproximation : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (D ε : ℝ),
    2 * logApproximationScale F + 5 ≤ D →
  0 < ε → ε ≤ 1 → (∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
    hasBoundedDenominatorApproximation (∑ g ∈ t, g) (Real.exp (7 * D)) ε D) →
  ∃ a : 𝓞 F, a ≠ 0 ∧ house (a : F) ≤ Real.exp (4 * D) ∧ ∀ g ∈ S,
      nearTraceDual (id : 𝓞 F → 𝓞 F) ((a : F) * g) ε
def boundedResidueLiftStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : 𝓞 F) (A : ℝ), a ≠ 0 →
    house (a : F) ≤ Real.exp A →
  ∃ t : Fin (3 * dual_core_variant F) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ idealApproximationConstant F * Real.exp A) ∧
    ∀ x : 𝓞 F, ∃ c, a ∣ x - value2 t c ∧ ∀ J, |(c J : ℝ)| ≤ 2 ^ dual_core_variant F * (Real.exp A + 2)
def boundedFrameDecompositionStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (G : ℝ) (a : 𝓞 F) (A : ℝ),
  1 ≤ G → hasBoundedTraceDualFrame b G → a ≠ 0 → house (a : F) ≤ Real.exp A →
      logApproximationScale F + Real.log (2 * G) ≤ A →
  ∃ t : Fin (dual_core_variant F + 1) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ Real.exp (3 * A)) ∧ ∀ x : 𝓞 F,
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (dual_core_variant F + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i,
        value2 t (c i) * b i + a * x₁ ∧
      house (x₁ : F) ≤ Real.exp (10 * dual_core_variant F * A) ∧
      ∀ i J, |(c i J : ℝ)| ≤ Real.exp (10 * dual_core_variant F * A) * (1 + house ((a * x : 𝓞 F) : F))
def integerKernelApproximationStatement : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (ε : ℝ), 0 < ε →
  (∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ,
      M.mulVec k = 0 → ξ ⬝ᵥ k = 0) →
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∃ k : Fin N → ℤ, M.mulVec k = 0 ∧
      ∀ j, |x j - k j| ≤ (N : ℝ) ^ 2 / ε
def boundedPresentationReduction : Prop := boundedTraceFrameStatement → traceDualMultiplierStatement → SimultaneousIntegralApproximation → boundedResidueLiftStatement →
    boundedFrameDecompositionStatement →
  integerKernelApproximationStatement → boundedPresentationStatement

def evaluationIdeal {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) :
    Ideal (MvPolynomial (Fin r) ℤ) :=
  RingHom.ker (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F)
def weightedPolynomialEstimates : Prop := ∀ (F : Type) [Field F] [NumberField F] (r k k' m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ B B' : ℝ),
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) →
  (∀ P, hasWeightedPolynomialBound ℓ k P B → hasWeightedJetBound ℓ m (taylorExpansion s P) (Real.exp (2 * k * r) * B)) ∧
  (∀ P P', hasWeightedPolynomialBound (r := r) ℓ k P B → hasWeightedPolynomialBound ℓ k' P' B' →
      hasWeightedPolynomialBound ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B'))) ∧
  ∀ c, WeightedCoefficientBound ℓ c B → ∃ P, hasWeightedPolynomialBound ℓ 1 P B ∧ aeval s P = value2 s c
def translatedPresentationExtension : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (s : Fin r → 𝓞 F)
    (s' : Fin r' → 𝓞 F)
  (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (Λ ℓ : ℝ), BoundedIntegralPresentation s Λ → (∀ i, s' (e i) = s i + v i) →
      1 ≤ ℓ → ℓ * r' ≤ Λ →
  (∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) → (∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ) →
      BoundedIntegralPresentation s' (10 * Λ + 5)
def weightedValueLiftStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ),
    BoundedIntegralPresentationWithFrame s ℓ Λ →
  ∀ x : 𝓞 F, ∃ c, value2 s c = x ∧ WeightedCoefficientBound ℓ c
      (8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ))
def boundedKernelGeneratorsStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ : ℝ),
  BoundedIntegralPresentationWithFrame s ℓ Λ → ∃ κ : Fin (4 ^ r) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range κ) =
      evaluationIdeal s ∧
    ∀ j, hasWeightedPolynomialBound ℓ 2 (κ j) (Real.exp (8 * Λ))
def differentLinearLiftStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ : ℝ) (δ : 𝓞 F),
  BoundedIntegralPresentationWithFrame s ℓ Λ → δ ∈ differentIdeal ℤ (𝓞 F) → house (δ : F) ≤ Real.exp Λ →
  ∀ i, ∃ P, congrBelowDegree 2 (taylorExpansion s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) ∧
      hasWeightedPolynomialBound ℓ 4 P (Real.exp (40 * Λ))
def scaledJetSurjectivityStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (δ : 𝓞 F),
  Function.Surjective (value2 s) → (∀ i, ∃ P,
      congrBelowDegree 2 (taylorExpansion s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, congrBelowDegree m (taylorExpansion s P) (C (δ ^ m ^ 3) * η)
def maximalIdealGeneratorsStatement : Prop := ∀ (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ)) (p : ℕ),
    M.IsMaximal → p.Prime →
  (p : MvPolynomial (Fin r) ℤ) ∈ M → ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ,
      Ideal.span (Set.range g) = M
def localKernelGeneratorsStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
  (M : Ideal (MvPolynomial (Fin r) ℤ)), Function.Surjective (value2 s) → M.IsMaximal →
      evaluationIdeal s ≤ M →
  ∃ f : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, f i ∈ evaluationIdeal s) ∧ ∃ t ∉ M, ∀ P ∈ evaluationIdeal s,
      t * P ∈ Ideal.span (Set.range f)
def taylorVanishingImpliesKernelPower : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F)
    (δ : 𝓞 F), δ ≠ 0 →
  Function.Surjective (value2 s) → (∀ i, ∃ P,
      congrBelowDegree 2 (taylorExpansion s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ P, congrBelowDegree a (taylorExpansion s P) 0 → P ∈ evaluationIdeal s ^ a
def leadingJetLiftStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), BoundedIntegralPresentationWithFrame s ℓ Λ →
  1 ≤ B → ∀ P, congrBelowDegree a (taylorExpansion s P) 0 → hasWeightedJetBound ℓ (a + 1) (taylorExpansion s P) B →
    ∃ P', congrBelowDegree (a + 1) (taylorExpansion s P') (taylorExpansion s P) ∧
        hasWeightedPolynomialBound ℓ (4 * a + 1) P' (Real.exp (70 * (a + 1) ^ 2 * Λ) * B)
def approximateJetLiftStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), BoundedIntegralPresentationWithFrame s ℓ Λ →
  0 ≤ B → ∀ η, hasWeightedJetBound ℓ m η B → ∃ P, hasWeightedJetBound ℓ m (η - taylorExpansion s P) (Real.exp (10 * m * Λ)) ∧
    hasWeightedPolynomialBound ℓ (3 * m) P (Real.exp (30 * m ^ 3 * (r + dual_core_variant F)) * B + Real.exp (3 * m * Λ))
def exactJetLiftStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), BoundedIntegralPresentationWithFrame s ℓ Λ →
  0 ≤ B → ∀ P, hasWeightedJetBound ℓ m (taylorExpansion s P) B → ∃ P', congrBelowDegree m (taylorExpansion s P') (taylorExpansion s P) ∧
    hasWeightedPolynomialBound ℓ (4 * m) P' (Real.exp (30 * m ^ 3 * (r + dual_core_variant F)) * B + Real.exp (200 * m ^ 3 * Λ))
def distinguishedCoordinateStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ : 𝓞 F), δ ≠ 0 →
    ∃ θ : 𝓞 F,
  house (θ : F) ≤ idealApproximationConstant F * house (δ : F) ^ 2 ∧
      ∀ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ : Fin r) (v : ℤ), s i₁ = θ + v →
    Function.Surjective (value2 s) → (∀ i, ∃ P,
        congrBelowDegree 2 (taylorExpansion s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
    ∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), congrBelowDegree 2 (taylorExpansion s P) (X i - C a * X i₁)

end ArithmeticCore.NumberFields

end

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial

def positiveDegreeIndicesBelow (r m : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
  Ideal.span (Set.range X) ^ m
def weightedHouseSum {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def hasGreaterWeightPair {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  μ.degree - μ i₁ < ν.degree - ν i₁ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ μ i₂ < ν i₂)
def RefinedMonomialOrder {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  hasGreaterWeightPair i₁ i₂ ν μ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ ν i₂ = μ i₂ ∧ ν i₁ < μ i₁)
def shearedCoordinate2 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (i : Fin r) :
    MvPolynomial (Fin r) R := aeval (fun j => X j - C (a j) * X i₁) (X i + h i)
def areTruncatedInverses {R : Type} [CommRing R] {r : ℕ} (m : ℕ)
    (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, congrBelowDegree m (aeval Φ (aeval G η)) η ∧ congrBelowDegree m (aeval G (aeval Φ η)) η

section Data
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
structure BoundedTaylorRelations (s : Fin r → 𝓞 F) (m : ℕ) (i₁ i₂ : Fin r) (β A : ℝ) where
  a : Fin r → 𝓞 F
  h : Fin r → MvPolynomial (Fin r) (𝓞 F)
  first : a i₁ = 0 ∧ h i₁ = 0
  houseBound4 : ∀ i, i ≠ i₂ → house ((a i : 𝓞 F) : F) ≤ Real.exp β
  placeBounds : ∀ w : InfinitePlace F, Real.exp A ≤ w (a i₂) ∧ w (a i₂) ≤ 3 * Real.exp A
  hVanishDeg : ∀ i, congrBelowDegree 2 (h i) 0 ∧ (h i).totalDegree < m
  h_le : ∀ i μ, house (((h i).coeff μ : 𝓞 F) : F) ≤ Real.exp β
  rel : ∀ i, i ≠ i₁ → ∃ P, congrBelowDegree m (taylorExpansion s P) (shearedCoordinate2 i₁ a h i)
def BoundedTaylorRelations.jets {s : Fin r → 𝓞 F} {m : ℕ} {i₁ i₂ : Fin r} {β A : ℝ}
    (N : BoundedTaylorRelations s m i₁ i₂ β A) (i : Fin r) :
    MvPolynomial (Fin r) F := map (algebraMap (𝓞 F) F) (shearedCoordinate2 i₁ N.a N.h i)
def TriangularCongruence {R : Type} [CommRing R] (m : ℕ) (i₁ i₂ : Fin r)
    (G Γ : Fin r → MvPolynomial (Fin r) R) : Prop :=
  Γ i₁ - G i₁ ∈ Ideal.span (G '' {i₁}ᶜ) ⊔ low R r m ∧
      Γ i₂ - G i₂ ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ low R r m ∧
    ∀ i, i ≠ i₁ → Γ i - G i ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ Ideal.span {G i₂} ⊔ low R r m
structure WeightedTaylorShiftFlag (s : Fin r → 𝓞 F) (m k : ℕ) (ℓ H E : ℝ) where
  Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)
  inv : ∃ G, areTruncatedInverses m Φ G
  rank : (Fin r →₀ ℕ) → ℕ
  rank_inj : Set.InjOn rank (positiveDegreeIndicesBelow r m)
  step : (Fin r →₀ ℕ) → 𝓞 F
  step_bound2 : ∀ μ, step μ ≠ 0 ∧ house ((step μ : 𝓞 F) : F) ≤ Real.exp H
  wt : (Fin r →₀ ℕ) → ℝ
  weaken_factorial_parameter : ∀ μ ∈ positiveDegreeIndicesBelow r m, |wt μ| ≤ H
  shift : ∀ μ ∈ positiveDegreeIndicesBelow r m, ∀ N : ℤ, ∃ P, P ∈ evaluationIdeal s ∧ (aeval Φ (taylorExpansion s P)).coeff μ =
      N * step μ ∧
    (∀ ν ∈ positiveDegreeIndicesBelow r m, rank μ < rank ν → (aeval Φ (taylorExpansion s P)).coeff ν = 0) ∧
    hasWeightedPolynomialBound ℓ k P (|(N : ℝ)| * Real.exp (wt μ) + Real.exp H)
  total : ∑ μ ∈ positiveDegreeIndicesBelow r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) ≤ E
end Data

def boundedShearExistenceStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (γ : 𝓞 F)
  (β A : ℝ), 2 ≤ m → i₁ ≠ i₂ → γ ≠ 0 → (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P,
      congrBelowDegree m (taylorExpansion s P) (C γ * η)) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), congrBelowDegree 2 (taylorExpansion s P) (X i - C a * X i₁)) →
  idealApproximationConstant F * house (γ : F) ≤ Real.exp β → β ≤ A → Nonempty (BoundedTaylorRelations s m i₁ i₂ β A)
def shearInverseStatement : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ : Fin r) (a : Fin r → R)
  (h : Fin r → MvPolynomial (Fin r) R), a i₁ = 0 → (∀ i, congrBelowDegree 2 (h i) 0) → ∃ Φ,
      areTruncatedInverses m Φ (shearedCoordinate2 i₁ a h)
def smallCoordinateSolutionStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : BoundedTaylorRelations s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ x : Fin r → MvPolynomial (Fin r) F, (∀ i, weightedHouseSum ℓ (x i) ≤ 2 * Real.exp (ℓ - A) ∧
      constantCoeff (x i) = 0 ∧
      X i - C ((N.a i : 𝓞 F) : F) * X i₁ - x i ∈ Ideal.span (N.jets '' {i₁}ᶜ) ⊔ low F r m) ∧
    C ((N.a i₂ : 𝓞 F) : F) * x i₁ + x i₂ = X i₂ ∧
    ∀ i, i ≠ i₁ → x i + aeval x (map (algebraMap (𝓞 F) F) (N.h i)) ∈ low F r m
def boundedRepresentativesStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ)
    (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r)
  (ℓ β A : ℝ) (N : BoundedTaylorRelations s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β →
      ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ Γ, TriangularCongruence m i₁ i₂ N.jets Γ ∧ weightedHouseSum ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A) ∧ weightedHouseSum ℓ (Γ i₂) ≤
      8 * Real.exp (ℓ + A) ∧
    ∀ i, i ≠ i₂ → weightedHouseSum ℓ (Γ i) ≤ 8 * Real.exp ℓ
def representativeCoefficientsStatement : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ i₂ : Fin r)
    (Φ G Γ : Fin r → MvPolynomial (Fin r) R),
  i₁ ≠ i₂ → areTruncatedInverses m Φ G → TriangularCongruence m i₁ i₂ G Γ → ∀ μ ν : Fin r →₀ ℕ, ν.degree < m →
      ¬ hasGreaterWeightPair i₁ i₂ ν μ →
    (aeval Φ (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0
def boundedTaylorShiftStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : BoundedTaylorRelations s m i₁ i₂ β A) (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (γ : 𝓞 F), i₁ ≠ i₂ → 0 ≤
      ℓ → 0 ≤ β →
  ℓ + 3 * β + 3 * m * (r + 3) ≤ A → areTruncatedInverses m Φ (shearedCoordinate2 i₁ N.a N.h) → γ ≠ 0 →
  (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, congrBelowDegree m (taylorExpansion s P) (C γ * η)) →
      idealApproximationConstant F * house (γ : F) ≤ Real.exp β →
  ∀ μ ∈ positiveDegreeIndicesBelow r m, ∀ M : ℤ, ∃ P, P ∈ evaluationIdeal s ∧
    (aeval Φ (taylorExpansion s P)).coeff μ = M * (if μ.degree = μ i₁ then γ else 1) ∧
    (∀ ν ∈ positiveDegreeIndicesBelow r m, ν ≠ μ → ¬ RefinedMonomialOrder i₁ i₂ ν μ → (aeval Φ (taylorExpansion s P)).coeff ν = 0) ∧
    hasWeightedJetBound ℓ m (taylorExpansion s P) (|(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) * 8 ^ m *
      Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A))
def monomialRankingAndCountStatement : Prop := ∀ (r m : ℕ) (i₁ i₂ : Fin r),
    (∃ rank : (Fin r →₀ ℕ) → ℕ, Set.InjOn rank (positiveDegreeIndicesBelow r m) ∧
    ∀ μ ∈ positiveDegreeIndicesBelow r m, ∀ ν ∈ positiveDegreeIndicesBelow r m, RefinedMonomialOrder i₁ i₂ ν μ → rank ν < rank μ) ∧
  ∑ μ ∈ positiveDegreeIndicesBelow r m, ((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂) = 0 ∧ (positiveDegreeIndicesBelow r m).card ≤ (r + 1) ^ m ∧
  ((positiveDegreeIndicesBelow r m).filter fun μ => μ.degree = μ i₁).card ≤ m
def taylorShiftFlagExistenceStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ Λ : ℝ)
  (δ : 𝓞 F), BoundedIntegralPresentationWithFrame s ℓ Λ → i₁ ≠ i₂ → δ ≠ 0 → house (δ : F) ≤ Real.exp (logApproximationScale F) →
  (∀ i, ∃ P, congrBelowDegree 2 (taylorExpansion s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), congrBelowDegree 2 (taylorExpansion s P) (X i - C a * X i₁)) →
  Nonempty (WeightedTaylorShiftFlag s m (4 * m) ℓ (500 * (m + 1) ^ 5 * (Λ + dual_core_variant F))
    (m ^ 5 * logApproximationScale F + 40 * m ^ 4 * (r + dual_core_variant F) * (r + 1) ^ m))
def repeatedVariableShiftFlagStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k k' : ℕ) (s : Fin r → 𝓞 F)
    (ℓ H E : ℝ), m ≤ k → k' ≤ k →
  0 ≤ ℓ → ℓ * m ≤ H → Nonempty (WeightedTaylorShiftFlag s m k' ℓ H E) →
  Nonempty (WeightedShiftFlag (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H E)
def shiftedPresentationStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * logApproximationScale F) →
      ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * dual_core_variant F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    BoundedIntegralPresentationWithFrame s ℓ (2 * 10 ^ 6 * dual_core_variant F ^ 2 * (logApproximationScale F + Real.log (K + 1)))

def shiftedPresentationReduction : Prop := boundedPresentationStatement → boundedTraceFrameStatement → translatedPresentationExtension →
    shiftedPresentationStatement
def boundedKernelGeneratorsReduction : Prop := weightedPolynomialEstimates → weightedValueLiftStatement → boundedKernelGeneratorsStatement
def differentLinearLiftReduction : Prop := weightedPolynomialEstimates → weightedValueLiftStatement → differentLinearLiftStatement
def localKernelGeneratorsReduction : Prop := maximalIdealGeneratorsStatement → localKernelGeneratorsStatement
def taylorVanishingReduction : Prop := localKernelGeneratorsStatement → taylorVanishingImpliesKernelPower
def leadingJetLiftReduction : Prop := weightedPolynomialEstimates → weightedValueLiftStatement → boundedKernelGeneratorsStatement → differentLinearLiftStatement →
    taylorVanishingImpliesKernelPower → leadingJetLiftStatement
def approximateJetLiftReduction : Prop := weightedPolynomialEstimates → approximateJetLiftStatement
def exactJetLiftReduction : Prop := weightedPolynomialEstimates → leadingJetLiftStatement → approximateJetLiftStatement → exactJetLiftStatement
def boundedRepresentativesReduction : Prop := smallCoordinateSolutionStatement → boundedRepresentativesStatement
def boundedTaylorShiftReduction : Prop := boundedRepresentativesStatement → representativeCoefficientsStatement → boundedTaylorShiftStatement
def taylorShiftFlagReduction : Prop := scaledJetSurjectivityStatement → exactJetLiftStatement → boundedShearExistenceStatement → shearInverseStatement →
    boundedTaylorShiftStatement → monomialRankingAndCountStatement →
  taylorShiftFlagExistenceStatement
def weightedPresentationReduction : Prop := shiftedPresentationStatement → weightedValueLiftStatement → differentLinearLiftStatement →
    distinguishedCoordinateStatement → taylorShiftFlagExistenceStatement →
  repeatedVariableShiftFlagStatement → weightedPresentationStatement

end ArithmeticCore.NumberFields

end

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module

def traceDualHouseLowerBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F),
  hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) x → x ≠ 0 → Real.exp (-logRootDiscriminant F) ≤ house x

def commonTraceDualApproximationStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F) (R ε : ℝ),
  0 ≤ R → 0 ≤ ε → 4 * R * ε < Real.exp (-logRootDiscriminant F) →
  ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
    (∀ s : 𝓞 F, s ∈ I ↔ hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
    ∀ s : 𝓞 F, house (s : F) ≤ R →
      (∃ η, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ ε) →
      s ∈ I ∧ house ((s : F) * (g - y)) ≤ ε

def commonTraceDualApproximationReduction : Prop := traceDualHouseLowerBound → commonTraceDualApproximationStatement

def houseBallCardLowerBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (R : ℝ), 0 ≤ R →
  (R / (4 * idealApproximationConstant F)) ^ finrank ℚ F ≤
    (({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℕ) : ℝ)

def traceDualCosetRepresentatives : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ), hasBoundedTraceDualFrame b G →
  ∃ T : Finset F, (T.card : ℝ) ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F ∧ (∀ t ∈ T, hasIntegralTracePairings b t) ∧
    ∀ g, hasIntegralTracePairings b g → ∃ t ∈ T, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) (g - t)

def idealBoxCardUpperBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F))
  (ρ : InfinitePlace F → ℝ), I ≠ ⊥ → (∀ w, 0 ≤ ρ w) →
  (({s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.ncard : ℕ) : ℝ) ≤
    (1 + 4 * ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹)) ^
      finrank ℚ F

def traceDualApproximationCountBound : Prop := ∀ (F : Type) [Field F] [NumberField F] {ι : Type}
  (b : ι → 𝓞 F) (T : Finset F) (g : F) (R ε : ℝ),
  (∀ l, hasIntegralTracePairings b l → ∃ t ∈ T, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) (l - t)) →
  (({s : 𝓞 F | house (s : F) ≤ R ∧ nearTraceDual b ((s : F) * g) ε}.ncard : ℕ) : ℝ) ≤
    T.card * (({s : 𝓞 F | house (s : F) ≤ 2 * R ∧
      ∃ η, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε}.ncard : ℕ) : ℝ)

def traceDualMultiplierReduction : Prop := houseBallCardLowerBound → traceDualCosetRepresentatives → idealBoxCardUpperBound →
  traceDualApproximationCountBound → commonTraceDualApproximationStatement → traceDualMultiplierStatement

end ArithmeticCore.NumberFields

end

namespace ArithmeticCore.NumberFields

def integerAndRealKernelBasisStatement : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ),
  ∃ (n : ℕ) (b : Fin n → Fin N → ℤ),
  LinearIndependent ℝ (fun i j => (b i j : ℝ)) ∧ (∀ i, M.mulVec (b i) = 0) ∧
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → k ∈ Submodule.span ℤ (Set.range b)) ∧
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
    x ∈ Submodule.span ℝ (Set.range fun i j => (b i j : ℝ))

def integerKernelFunctionalExtension : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (y : Fin N → ℝ),
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → ∃ m : ℤ, ∑ j, y j * k j = m) →
  ∃ ξ : Fin N → ℤ, ∀ k : Fin N → ℤ, M.mulVec k = 0 → ∑ j, y j * k j = ∑ j, ((ξ j * k j : ℤ) : ℝ)

def kernelAnnihilatorRowSpanStatement : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (z : Fin N → ℝ),
  (∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∑ j, z j * x j = 0) →
  ∃ y : Fin d → ℝ, ∀ j, z j = ∑ i, y i * M i j

def integerKernelApproximationReduction : Prop := integerAndRealKernelBasisStatement → integerKernelFunctionalExtension → kernelAnnihilatorRowSpanStatement →
  integerKernelApproximationStatement

end ArithmeticCore.NumberFields

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial

def boundedTraceDualBasisStatement : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)), IntegralBasisBounds F ω → ∃ ω' : Fin (finrank ℚ F) → F,
    (∀ j k, Algebra.trace ℚ F (ω' k * ((ω j : 𝓞 F) : F)) = if j = k then 1 else 0) ∧
    ∑ j, ((ω j : 𝓞 F) : F) * ω' j = 1 ∧
    (∀ (x : 𝓞 F) k, (x : F) * ω' k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * ω' j) ∧
    (∀ j, house (ω' j) ≤ 2 * integralBasisConstant F) ∧
    ∀ δ ∈ differentIdeal ℤ (𝓞 F), ∀ j, ∃ z : 𝓞 F, (z : F) = (δ : F) * ω' j

def linearJetFromMultiplicationMatrices : Prop := ∀ (F : Type) [Field F] [NumberField F] (r n : ℕ)
  (s : Fin r → 𝓞 F) (i : Fin r) (t : Fin n → Fin n → ℤ) (ω L : Fin n → MvPolynomial (Fin r) ℤ)
  (δ : 𝓞 F), (∀ j, s i * aeval s (ω j) = ∑ k, (t j k : 𝓞 F) * aeval s (ω k)) →
  (∀ k, s i * aeval s (L k) = ∑ j, (t j k : 𝓞 F) * aeval s (L j)) →
  ∑ j, aeval s (ω j) * aeval s (L j) = δ →
  congrBelowDegree 2 (taylorExpansion s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j))
    (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))

def weightedPolynomialBoundRules : Prop := ∀ (r k k' : ℕ) (ℓ B B' : ℝ),
  hasWeightedPolynomialBound ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 ∧
  (∀ i : Fin r, hasWeightedPolynomialBound ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ)) ∧
  (∀ P Q : MvPolynomial (Fin r) ℤ, hasWeightedPolynomialBound ℓ k P B → hasWeightedPolynomialBound ℓ k Q B' →
    hasWeightedPolynomialBound ℓ k (P + Q) (B + B')) ∧
  (∀ (P : MvPolynomial (Fin r) ℤ) (n : ℤ), hasWeightedPolynomialBound ℓ k P B →
    hasWeightedPolynomialBound ℓ k (C n * P) (|(n : ℝ)| * B)) ∧
  ∀ P : MvPolynomial (Fin r) ℤ, k ≤ k' → B ≤ B' → hasWeightedPolynomialBound ℓ k P B → hasWeightedPolynomialBound ℓ k' P B'

def differentLinearLiftReductionInputs : Prop :=
  boundedTraceDualBasisStatement → linearJetFromMultiplicationMatrices → weightedPolynomialBoundRules → differentLinearLiftReduction

end ArithmeticCore.NumberFields

end
