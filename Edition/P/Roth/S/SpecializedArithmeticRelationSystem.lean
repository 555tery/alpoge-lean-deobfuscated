/- Reading edition
Defines specialized polynomial relations, their Witt coordinate null spaces and the
height, norm, degree and size conditions required of arithmetic solutions.
-/

module
public import P.Roth.M.MultiIndexPresentationConstants
public import P.Roth.N.NormalHeightAndExponentRescaling
public import P.Arithmetic.H.HeightConductorEliminationFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore

def presentationRelations (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q)
    (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) : RelationIndex2 N q d (rankBound2 N t) → MvPolynomial (VariableIndex2 N q d (rankBound2 N t)) R :=
  relationFamily2 R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (approxDenominator N q d t) (controlExponent N q t) (maxExponent2 N q t)

def multiIndexNullFiltration (p : ℕ) [Fact p.Prime] (N q d r₁ : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (m k : ℕ)
    (ρ : RelationIndex2 N q d r₁ → MvPolynomial (VariableIndex2 N q d r₁) R) (τ : VariableIndex2 N q d r₁ → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d r₁ × Fin d => m) :=
  null (ι := VariableIndex2 N q d r₁ × Fin d) (κ := RelationIndex2 N q d r₁ × Fin d) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => wittVariables p (fun _ : VariableIndex2 N q d r₁ × Fin d => m) (PrimeCoordinates.PrimeFieldClosure p) (l, x.2)) (ρ x.1)) (fun x => τ x.1) γ
    (fun j _ => (∏ i, wittFrobeniusSubstitution p _ _ (X (alternatingVariable2 j, i))) ^ g j)

def MultiIndexFinalNullMembership : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], totalSize N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N),
    shiftCoeff2 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p)
            (∏ i, X (VariableIndex2.energy, i) ^ relationDegree N q d t * X (VariableIndex2.g, i) ^ importedOrder N q d t * X (VariableIndex2.oneFour, i) ^ ex i) ∈
      multiIndexNullFiltration p N q d (rankBound2 N t) σ (wittLength N q t + 1) (totalSize N q d t u)
        (presentationRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂) (variableWeightBound N q d t c h') (slotHeightSeq N q d t u h') (shiftedSlotDegree N q d t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def presentationNormProduct2 {N q d r₁ : ℕ} (z : VariableIndex2 N q d r₁ → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z VariableIndex2.energy) * Algebra.norm ℤ (z VariableIndex2.g) * Algebra.norm ℤ (z VariableIndex2.oneFour) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure BoundedMultiIndexPresentation (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ)
    (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : VariableIndex2 N q d (rankBound2 N t) → 𝓞 F) : Prop where
  rel : ∀ x, eval z (presentationRelations N q d t (𝓞 F) B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x) = 0
  coeff : ∀ x a, HeightElimination.logHouse ((presentationRelations N q d t (𝓞 F) B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, HeightElimination.logHouse (z l) ≤ variableWeightBound N q d t c h' l * J
  weight : ∀ l, variableWeightBound N q d t c h' l ≤ totalSize N q d t u
  finalCost : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  hDegreeLe5 : shiftCoeff2 ≤ d
  derivation_det_ne_zero : j₁ ≠ j₂
  sum_product_of_injective_placement : ∀ j ≤ d, integerLogHeight (Algebra.norm ℤ (z (alternatingVariable2 j))) ≤ (totalSize N q d t u : ℝ) * J ∧ 0 ≤ slotHeightSeq N q d t u h' j ∧
    slotHeightSeq N q d t u h' j + 1 / (totalSize N q d t u : ℝ) ≤ shiftedSlotDegree N q d t u j * (integerLogHeight (Algebra.norm ℤ (z (alternatingVariable2 j))) / J)
  ne : presentationNormProduct2 z B M M₀ ≠ 0
  small : integerLogHeight (presentationNormProduct2 z B M M₀) ≤ (totalSize N q d t u : ℝ) * J
end Field

def BoundedPresentationExistence (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (archIndex : InfinitePlace F → Fin q) (finiteIndex3 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, blockMatrixRow B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    finiteExponentSum T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (blockMatrixRow B (archIndex w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (blockMatrixRow B (finiteIndex3 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finiteExponentExcessSum T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * matrixDiscriminantHeight B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) + 1) < absoluteLogProjectiveHeight ξ →
    ∃ (z : VariableIndex2 N q d (rankBound2 N t) → 𝓞 F) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), BoundedMultiIndexPresentation N q d t u B matrixIndex M M₀ shiftCoeff2 j₁ j₂ c' h' ((cF N q d t u : ℝ) * matrixDiscriminantHeight B) J z

def MultiIndexPresentationBounds : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (VariableIndex2 N q d (rankBound2 N t)) ≤ totalSize N q d t u ∧ Fintype.card (RelationIndex2 N q d (rankBound2 N t)) ≤ totalSize N q d t u ∧
    d + 1 ≤ totalSize N q d t u ∧ wittLength N q t + 1 ≤ totalSize N q d t u ∧ (∀ j ≤ d, shiftedSlotDegree N q d t u j ≤ totalSize N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ)
      (j₁ j₂ : Fin N) (x : RelationIndex2 N q d (rankBound2 N t)),
      (presentationRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x).totalDegree ≤ totalSize N q d t u

def MatrixDiscriminantHeightLowerBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ matrixDiscriminantHeight B

end ArithmeticCore.Roth2.Subspace2
