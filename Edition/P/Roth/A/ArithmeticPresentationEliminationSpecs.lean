/- Reading edition
Defines null spaces for polynomial presentations and formulates elimination, arithmetic
witness, complexity, and discriminant bounds for the height argument.
-/

module
public import P.Roth.S.SubspacePresentationWeightBounds
public import P.Arithmetic.H.HeightConductorEliminationFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore

def presentationWeightFiltration (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (m k : ℕ) (ρ : HomRelationIndex N q d → MvPolynomial (HomVariableIndex N q d) R)
    (τ : HomVariableIndex N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : HomVariableIndex N q d × Fin d => m) :=
  null (ι := HomVariableIndex N q d × Fin d) (κ := HomRelationIndex N q d × Fin d) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => wittVariables p (fun _ : HomVariableIndex N q d × Fin d => m) (PrimeCoordinates.PrimeFieldClosure p) (l, x.2)) (ρ x.1)) (fun x => τ x.1) γ
    (fun j _ => (∏ i, wittFrobeniusSubstitution p _ _ (X (alternatingVariable j, i))) ^ g j)

def PresentationNullSpaceEliminationSpec : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], presentationParameterBound N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N),
    shiftCoeff2 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p)
            (∏ i, X (HomVariableIndex.energy, i) ^ presentationDegreeWeightFactor N q d t * X (HomVariableIndex.g, i) ^ presentationDegreeGrowthBound N q d t * X (HomVariableIndex.oneFour, i) ^ ex i) ∈
      presentationWeightFiltration p N q d σ (presentationQuadraticDegree N q t + 1) (presentationParameterBound N q d t u)
        (homogeneousRelations R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (presentationWeightDenominator N q d t) (presentationDegreeGapProduct N q t) (presentationUpperDegree N q t)) (presentationVariableWeight N q d t c h') (presentationStageWeightBound N q d t u h')
        (presentationStageExponent N q d t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def presentationNormProduct {N q d : ℕ} (z : HomVariableIndex N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z HomVariableIndex.energy) * Algebra.norm ℤ (z HomVariableIndex.g) * Algebra.norm ℤ (z HomVariableIndex.oneFour) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure ArithmeticPresentationWitness (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ)
    (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : HomVariableIndex N q d → 𝓞 F) : Prop where
  rel : ∀ x, eval z (homogeneousRelations (𝓞 F) B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (presentationWeightDenominator N q d t) (presentationDegreeGapProduct N q t) (presentationUpperDegree N q t) x) = 0
  coeff : ∀ x a, HeightElimination.logHouse ((homogeneousRelations (𝓞 F) B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (presentationWeightDenominator N q d t) (presentationDegreeGapProduct N q t) (presentationUpperDegree N q t) x).coeff a) ≤ o
  size : ∀ l, HeightElimination.logHouse (z l) ≤ presentationVariableWeight N q d t c h' l * J
  weight : ∀ l, presentationVariableWeight N q d t c h' l ≤ presentationParameterBound N q d t u
  finalCost : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  hDegreeLe5 : shiftCoeff2 ≤ d
  derivation_det_ne_zero : j₁ ≠ j₂
  sum_product_of_injective_placement : ∀ j ≤ d, integerLogHeight (Algebra.norm ℤ (z (alternatingVariable j))) ≤ (presentationParameterBound N q d t u : ℝ) * J ∧ 0 ≤ presentationStageWeightBound N q d t u h' j ∧
    presentationStageWeightBound N q d t u h' j + 1 / (presentationParameterBound N q d t u : ℝ) ≤ presentationStageExponent N q d t u j * (integerLogHeight (Algebra.norm ℤ (z (alternatingVariable j))) / J)
  ne : presentationNormProduct z B M M₀ ≠ 0
  small : integerLogHeight (presentationNormProduct z B M M₀) ≤ (presentationParameterBound N q d t u : ℝ) * J
end Field

def ArithmeticPresentationExistenceSpec (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (archIndex : InfinitePlace F → Fin q) (finiteIndex3 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (blockMatrixRow B (archIndex w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (blockMatrixRow B (finiteIndex3 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J -
        ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * matrixLogBound T B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) + 1) < absoluteLogProjectiveHeight ξ →
    ∃ (z : HomVariableIndex N q d → 𝓞 F) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), ArithmeticPresentationWitness N q d t u B matrixIndex M M₀ shiftCoeff2 j₁ j₂ c' h' ((cF N q d t u : ℝ) * matrixLogBound T B) J z

def PresentationCardinalityBounds : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (HomVariableIndex N q d) ≤ presentationParameterBound N q d t u ∧ Fintype.card (HomRelationIndex N q d) ≤ presentationParameterBound N q d t u ∧
    d + 1 ≤ presentationParameterBound N q d t u ∧ presentationQuadraticDegree N q t + 1 ≤ presentationParameterBound N q d t u ∧ (∀ j ≤ d, presentationStageExponent N q d t u j ≤ presentationParameterBound N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ)
      (j₁ j₂ : Fin N) (x : HomRelationIndex N q d),
      (homogeneousRelations R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (presentationWeightDenominator N q d t) (presentationDegreeGapProduct N q t) (presentationUpperDegree N q t) x).totalDegree ≤ presentationParameterBound N q d t u

def DiscriminantScaleBoundSpec : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (T : Finset (FinitePlace F))
    (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ matrixLogBound T B

end ArithmeticCore.Roth2.Subspace2
