/- Reading edition
Defines the specialized polynomial relations, associated Witt null spaces, and arithmetic
solution conditions, including height, norm, cardinality, and degree bounds.
-/

import P.ExplicitBounds.M.MultiIndexPresentationBounds
import P.Roth.N.NormalHeightAndExponentRescalingPart2
import P.Arithmetic.H.HeightBoundEliminationSetup
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial _root_.NumberField ArithmeticCore

def specializedRelations (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d
    → Fin q)
    (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) : MultiIndexRelationIndex N q d (importedKappa5 N t) →
        MvPolynomial (MultiIndexPresentationVariable N q d (importedKappa5
        N t)) R :=
  multiIndexRelations R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa13 N q d t) (multiIndexProductExponent N q t)
      (importedKappa15 N q t)

def specializedNullSpace (p : ℕ) [Fact p.Prime] (N q d r₁ : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (m k : ℕ)
    (ρ : MultiIndexRelationIndex N q d r₁ → MvPolynomial (MultiIndexPresentationVariable N q d r₁) R) (τ :
        MultiIndexPresentationVariable N q d r₁ → ℝ) (γ : ℕ → ℝ) (g :
        ℕ → ℕ) :
    ℕ → Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        MultiIndexPresentationVariable N q d r₁ × Fin d => m) :=
  null (ι := MultiIndexPresentationVariable N q d r₁ × Fin d) (κ := MultiIndexRelationIndex N q d r₁ × Fin d) (φ :=
      Unit) p (PrimeCoordinates.PrimeFieldClosure p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => wittVariables p (fun _ : MultiIndexPresentationVariable N q d r₁ × Fin d =>
          m) (PrimeCoordinates.PrimeFieldClosure p) (l, x.2)) (ρ
          x.1)) (fun x => τ x.1) γ
    (fun j _ => (∏ i, wittFrobeniusSubstitution p _ _ (X (distinguishedPresentationVariable j, i))) ^ g j)

def FinalNullMembership : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], importedKappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N),
    shiftCoeff2 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p)
            (∏ i, X (MultiIndexPresentationVariable.energy, i) ^ importedKappa12 N q d t *
                X (MultiIndexPresentationVariable.g, i) ^ importedKappa16 N q d t *
                X (MultiIndexPresentationVariable.fifthSingleton, i) ^ ex
                i) ∈
      specializedNullSpace p N q d (importedKappa5 N t) σ (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
        (specializedRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂) (multiIndexVariableWeight N q d t c h')
            (multiIndexStageWeightBound N q d t u h') (multiIndexExponentSequence N q d
            t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def exceptionalNormProduct {N q d r₁ : ℕ} (z : MultiIndexPresentationVariable N q d r₁ → 𝓞 F) (B : Fin q →
    Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀
    : ℤ) : ℤ :=
  Algebra.norm ℤ (z MultiIndexPresentationVariable.energy) * Algebra.norm ℤ (z MultiIndexPresentationVariable.g) *
      Algebra.norm ℤ (z MultiIndexPresentationVariable.fifthSingleton) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure ArithmeticRelationSolution (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (matrixIndex : Fin d → Fin q) (M
    M₀ : ℤ)
    (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : MultiIndexPresentationVariable N q d
        (importedKappa5 N t) → 𝓞
             F) : Prop where
  rel : ∀ x, eval z (specializedRelations N q d t (𝓞 F) B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x) = 0
  coeff : ∀ x a, HeightElimination.logHouse ((specializedRelations N q d t (𝓞 F) B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, HeightElimination.logHouse (z l) ≤ multiIndexVariableWeight N q d t c h' l * J
  weight : ∀ l, multiIndexVariableWeight N q d t c h' l ≤ importedKappa22 N q d t u
  hbHeight : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  hShiftLe3 : shiftCoeff2 ≤ d
  hIndexNe4 : j₁ ≠ j₂
  sum_product_of_injective_placement : ∀ j ≤ d, ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z
      (distinguishedPresentationVariable j))) ≤ (importedKappa22 N q d t u :
          ℝ) * J ∧ 0 ≤ multiIndexStageWeightBound N q d t u h' j ∧
    multiIndexStageWeightBound N q d t u h' j + 1 / (importedKappa22 N q d t u :
        ℝ) ≤ multiIndexExponentSequence N q d t u j * (ArithmeticCore.integerLogHeight (Algebra.norm ℤ
        (z (distinguishedPresentationVariable j))) / J)
  ne : exceptionalNormProduct z B M M₀ ≠ 0
  small : ArithmeticCore.integerLogHeight (exceptionalNormProduct z B M M₀) ≤ (importedKappa22 N q d t u : ℝ) * J
end Field

def ArithmeticSolutionExistence (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (matrixIndex2 : InfinitePlace F → Fin q) (hSmulFixed5 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, blockMatrixRow B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    finiteExponentSum T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (blockMatrixRow B (matrixIndex2 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (blockMatrixRow B (hSmulFixed5 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finiteExponentExcessSum T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * matrixDiscriminantHeight B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) +
        1) < absoluteLogProjectiveHeight ξ →
    ∃ (z : MultiIndexPresentationVariable N q d (importedKappa5 N t) → 𝓞 F) (matrixIndex : Fin d →
        Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), ArithmeticRelationSolution N q d t u B matrixIndex M M₀ shiftCoeff2 j₁ j₂ c' h' ((cF N q d t u :
          ℝ) * matrixDiscriminantHeight B) J z

def RelationSystemSizeBounds : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (MultiIndexPresentationVariable N q d (importedKappa5 N t)) ≤ importedKappa22 N q d t u ∧
        Fintype.card (MultiIndexRelationIndex N q d (importedKappa5 N
        t)) ≤ importedKappa22 N q d t u ∧
    d + 1 ≤ importedKappa22 N q d t u ∧ importedKappa10 N q t + 1 ≤ importedKappa22 N q d t u ∧ (∀ j ≤ d,
        multiIndexExponentSequence N q d t u j ≤ importedKappa22 N q d
        t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ :
        ℤ) (shiftCoeff2 : ℕ)
      (j₁ j₂ : Fin N) (x : MultiIndexRelationIndex N q d (importedKappa5 N t)),
      (specializedRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x).totalDegree ≤ importedKappa22 N q d t u

def DiscriminantHeightBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ matrixDiscriminantHeight B

end ArithBounds.SubspaceTheorem2
