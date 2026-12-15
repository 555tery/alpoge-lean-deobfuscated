/- Reading edition
Defines weighted polynomial norms, truncated inverse substitutions and triangular Taylor
shifts, then specifies the implications needed to construct weighted presentations over
number fields.
-/

import P.NumberFields.T.TraceDualApproximationAndTaylorLifting

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial

def positiveDegreeIndicesBelow (r m : ℕ) : Finset (Fin r →₀ ℕ) := (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) := Ideal.span (Set.range X) ^ m
def weightedHouseSum {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def hasGreaterWeightPair {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  μ.degree - μ i₁ < ν.degree - ν i₁ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ μ i₂ < ν i₂)
def RefinedMonomialOrder {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  hasGreaterWeightPair i₁ i₂ ν μ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ ν i₂ = μ i₂ ∧ ν i₁ < μ i₁)
def shearedCoordinate2 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R) (i : Fin r) :
    MvPolynomial (Fin r) R := aeval (fun j => X j - C (a j) * X i₁) (X i + h i)
def areTruncatedInverses {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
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
def BoundedTaylorRelations.jets {s : Fin r → 𝓞 F} {m : ℕ} {i₁ i₂ : Fin r} {β A : ℝ} (N : BoundedTaylorRelations s m i₁ i₂ β A) (i : Fin r) :
    MvPolynomial (Fin r) F := map (algebraMap (𝓞 F) F) (shearedCoordinate2 i₁ N.a N.h i)
def TriangularCongruence {R : Type} [CommRing R] (m : ℕ) (i₁ i₂ : Fin r) (G Γ : Fin r → MvPolynomial (Fin r) R) : Prop :=
  Γ i₁ - G i₁ ∈ Ideal.span (G '' {i₁}ᶜ) ⊔ low R r m ∧ Γ i₂ - G i₂ ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ low R r m ∧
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
  shift : ∀ μ ∈ positiveDegreeIndicesBelow r m, ∀ N : ℤ, ∃ P, P ∈ evaluationIdeal s ∧ (aeval Φ (taylorExpansion s P)).coeff μ = N * step μ ∧
    (∀ ν ∈ positiveDegreeIndicesBelow r m, rank μ < rank ν → (aeval Φ (taylorExpansion s P)).coeff ν = 0) ∧
    hasWeightedPolynomialBound ℓ k P (|(N : ℝ)| * Real.exp (wt μ) + Real.exp H)
  total : ∑ μ ∈ positiveDegreeIndicesBelow r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) ≤ E
end Data

def boundedShearExistenceStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (γ : 𝓞 F)
  (β A : ℝ), 2 ≤ m → i₁ ≠ i₂ → γ ≠ 0 → (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, congrBelowDegree m (taylorExpansion s P) (C γ * η)) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), congrBelowDegree 2 (taylorExpansion s P) (X i - C a * X i₁)) →
  idealApproximationConstant F * house (γ : F) ≤ Real.exp β → β ≤ A → Nonempty (BoundedTaylorRelations s m i₁ i₂ β A)
def shearInverseStatement : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ : Fin r) (a : Fin r → R)
  (h : Fin r → MvPolynomial (Fin r) R), a i₁ = 0 → (∀ i, congrBelowDegree 2 (h i) 0) → ∃ Φ, areTruncatedInverses m Φ (shearedCoordinate2 i₁ a h)
def smallCoordinateSolutionStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : BoundedTaylorRelations s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ x : Fin r → MvPolynomial (Fin r) F, (∀ i, weightedHouseSum ℓ (x i) ≤ 2 * Real.exp (ℓ - A) ∧ constantCoeff (x i) = 0 ∧
      X i - C ((N.a i : 𝓞 F) : F) * X i₁ - x i ∈ Ideal.span (N.jets '' {i₁}ᶜ) ⊔ low F r m) ∧
    C ((N.a i₂ : 𝓞 F) : F) * x i₁ + x i₂ = X i₂ ∧
    ∀ i, i ≠ i₁ → x i + aeval x (map (algebraMap (𝓞 F) F) (N.h i)) ∈ low F r m
def boundedRepresentativesStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r)
  (ℓ β A : ℝ) (N : BoundedTaylorRelations s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ Γ, TriangularCongruence m i₁ i₂ N.jets Γ ∧ weightedHouseSum ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A) ∧ weightedHouseSum ℓ (Γ i₂) ≤ 8 * Real.exp (ℓ + A) ∧
    ∀ i, i ≠ i₂ → weightedHouseSum ℓ (Γ i) ≤ 8 * Real.exp ℓ
def representativeCoefficientsStatement : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ i₂ : Fin r) (Φ G Γ : Fin r → MvPolynomial (Fin r) R),
  i₁ ≠ i₂ → areTruncatedInverses m Φ G → TriangularCongruence m i₁ i₂ G Γ → ∀ μ ν : Fin r →₀ ℕ, ν.degree < m → ¬ hasGreaterWeightPair i₁ i₂ ν μ →
    (aeval Φ (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0
def boundedTaylorShiftStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : BoundedTaylorRelations s m i₁ i₂ β A) (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (γ : 𝓞 F), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β →
  ℓ + 3 * β + 3 * m * (r + 3) ≤ A → areTruncatedInverses m Φ (shearedCoordinate2 i₁ N.a N.h) → γ ≠ 0 →
  (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, congrBelowDegree m (taylorExpansion s P) (C γ * η)) → idealApproximationConstant F * house (γ : F) ≤ Real.exp β →
  ∀ μ ∈ positiveDegreeIndicesBelow r m, ∀ M : ℤ, ∃ P, P ∈ evaluationIdeal s ∧
    (aeval Φ (taylorExpansion s P)).coeff μ = M * (if μ.degree = μ i₁ then γ else 1) ∧
    (∀ ν ∈ positiveDegreeIndicesBelow r m, ν ≠ μ → ¬ RefinedMonomialOrder i₁ i₂ ν μ → (aeval Φ (taylorExpansion s P)).coeff ν = 0) ∧
    hasWeightedJetBound ℓ m (taylorExpansion s P) (|(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) * 8 ^ m *
      Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A))
def monomialRankingAndCountStatement : Prop := ∀ (r m : ℕ) (i₁ i₂ : Fin r), (∃ rank : (Fin r →₀ ℕ) → ℕ, Set.InjOn rank (positiveDegreeIndicesBelow r m) ∧
    ∀ μ ∈ positiveDegreeIndicesBelow r m, ∀ ν ∈ positiveDegreeIndicesBelow r m, RefinedMonomialOrder i₁ i₂ ν μ → rank ν < rank μ) ∧
  ∑ μ ∈ positiveDegreeIndicesBelow r m, ((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂) = 0 ∧ (positiveDegreeIndicesBelow r m).card ≤ (r + 1) ^ m ∧
  ((positiveDegreeIndicesBelow r m).filter fun μ => μ.degree = μ i₁).card ≤ m
def taylorShiftFlagExistenceStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ Λ : ℝ)
  (δ : 𝓞 F), BoundedIntegralPresentationWithFrame s ℓ Λ → i₁ ≠ i₂ → δ ≠ 0 → house (δ : F) ≤ Real.exp (logApproximationScale F) →
  (∀ i, ∃ P, congrBelowDegree 2 (taylorExpansion s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), congrBelowDegree 2 (taylorExpansion s P) (X i - C a * X i₁)) →
  Nonempty (WeightedTaylorShiftFlag s m (4 * m) ℓ (500 * (m + 1) ^ 5 * (Λ + dual_core_variant F))
    (m ^ 5 * logApproximationScale F + 40 * m ^ 4 * (r + dual_core_variant F) * (r + 1) ^ m))
def repeatedVariableShiftFlagStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k k' : ℕ) (s : Fin r → 𝓞 F) (ℓ H E : ℝ), m ≤ k → k' ≤ k →
  0 ≤ ℓ → ℓ * m ≤ H → Nonempty (WeightedTaylorShiftFlag s m k' ℓ H E) →
  Nonempty (WeightedShiftFlag (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H E)
def shiftedPresentationStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * logApproximationScale F) → ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * dual_core_variant F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    BoundedIntegralPresentationWithFrame s ℓ (2 * 10 ^ 6 * dual_core_variant F ^ 2 * (logApproximationScale F + Real.log (K + 1)))

def shiftedPresentationReduction : Prop := boundedPresentationStatement → boundedTraceFrameStatement → translatedPresentationExtension → shiftedPresentationStatement
def boundedKernelGeneratorsReduction : Prop := weightedPolynomialEstimates → weightedValueLiftStatement → boundedKernelGeneratorsStatement
def differentLinearLiftReduction : Prop := weightedPolynomialEstimates → weightedValueLiftStatement → differentLinearLiftStatement
def localKernelGeneratorsReduction : Prop := maximalIdealGeneratorsStatement → localKernelGeneratorsStatement
def taylorVanishingReduction : Prop := localKernelGeneratorsStatement → taylorVanishingImpliesKernelPower
def leadingJetLiftReduction : Prop := weightedPolynomialEstimates → weightedValueLiftStatement → boundedKernelGeneratorsStatement → differentLinearLiftStatement → taylorVanishingImpliesKernelPower → leadingJetLiftStatement
def approximateJetLiftReduction : Prop := weightedPolynomialEstimates → approximateJetLiftStatement
def exactJetLiftReduction : Prop := weightedPolynomialEstimates → leadingJetLiftStatement → approximateJetLiftStatement → exactJetLiftStatement
def boundedRepresentativesReduction : Prop := smallCoordinateSolutionStatement → boundedRepresentativesStatement
def boundedTaylorShiftReduction : Prop := boundedRepresentativesStatement → representativeCoefficientsStatement → boundedTaylorShiftStatement
def taylorShiftFlagReduction : Prop := scaledJetSurjectivityStatement → exactJetLiftStatement → boundedShearExistenceStatement → shearInverseStatement → boundedTaylorShiftStatement → monomialRankingAndCountStatement →
  taylorShiftFlagExistenceStatement
def weightedPresentationReduction : Prop := shiftedPresentationStatement → weightedValueLiftStatement → differentLinearLiftStatement → distinguishedCoordinateStatement → taylorShiftFlagExistenceStatement →
  repeatedVariableShiftFlagStatement → weightedPresentationStatement

end ArithmeticCore.NumberFields
