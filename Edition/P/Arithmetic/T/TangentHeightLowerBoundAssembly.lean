/- Reading edition
Formulates reductions combining polynomial spanning, interpolation, tangent frame
normalization and local determinant estimates to obtain a lower bound for augmented minor
heights.
-/

module
public import P.Arithmetic.L.LocalTangentDeterminantEstimates
public import P.Arithmetic.P.ProjectiveTangentHeightReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound

open MvPolynomial

def TangentFrameChangePreservesTangency : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ),
    (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F)
    (G : Matrix (Fin n) (Fin n) F) (c : Fin n → F), (∀ j, IsTangentVectorAt3 ρ z (y j)) →
    ∀ j, IsTangentVectorAt3 ρ z (∑ k, G j k • y k + c j • z)

def NonzeroTangentEvaluationDeterminant : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (g : MvPolynomial (Fin (r + 1)) F) (s : LogTangentForms ρ), s.SeparatesTangentDirections g → ∀ n : ℕ, 0 < n →
    ∃ (N₀ D : ℕ) (τ : Fin D → Fin n → ℤ), 0 < D ∧ IsUnisolvent F τ (N₀ + (2 * N₀ + 1) * s.m) ∧
      ∀ (b : Fin (r + 1)) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F), (∀ j, IsTangentVectorAt3 ρ z (y j)) →
        eval z g ≠ 0 → z b ≠ 0 → augmentedMinor z y ≠ 0 →
        ∃ selectionMatrix : Fin D → (Fin (2 * N₀ + 1) → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1)),
          (evaluationMatrix2 τ fun k => formProduct (restrictedTangentForm s z y b) (tangentWedgeForm z y) (selectionMatrix k).1 (selectionMatrix k).2).det ≠ 0

def TangentEvaluationSelectionReduction : Prop :=
  TangentIncidenceRadicalMembership → HomogeneousFormsInTangentIdeal → RestrictedTangentFormHomogeneity → LogFormsHomogeneousAndSpanning → HomogeneousFormProductSpanning → IntegerUnisolventPoints → UnisolventBasisSelection →
    NonzeroTangentEvaluationDeterminant

def LocalTangentMinorInequality : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ),
    (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (s : LogTangentForms ρ) (n N₀ D : ℕ) (τ : Fin D → Fin n → ℤ),
    IsUnisolvent F τ (N₀ + (2 * N₀ + 1) * s.m) → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (v : AbsoluteValue F ℝ) (z : Fin (r + 1) → F)
    (y : Fin n → Fin (r + 1) → F) (b b₀ : Fin (r + 1))
    (selectionMatrix : Fin D → (Fin (2 * N₀ + 1) → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1))),
    (∀ j, IsTangentVectorAt3 ρ z (y j)) → z b ≠ 0 → (∀ l, v (z l) ≤ v (z b)) → augmentedMinor z y ≠ 0 →
      v (evaluationMatrix2 τ fun k => formProduct (restrictedTangentForm s z y b₀) (tangentWedgeForm z y) (selectionMatrix k).1 (selectionMatrix k).2).det ^ n *
          v (z b) ^ (n * ((N₀ + (2 * N₀ + 1) * s.m + 1) * D) + (N₀ + (2 * N₀ + 1) * s.m) * D) ≤
        (Λ * localCoefficientProduct2 s v ^ ((2 * N₀ + 1) * D)) ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) *
          (⨆ I, v (augmentedMinor z y I)) ^ ((N₀ + (2 * N₀ + 1) * s.m) * D) ∧
      (IsNonarchimedean v →
        v (evaluationMatrix2 τ fun k => formProduct (restrictedTangentForm s z y b₀) (tangentWedgeForm z y) (selectionMatrix k).1 (selectionMatrix k).2).det ^ n *
            v (z b) ^ (n * ((N₀ + (2 * N₀ + 1) * s.m + 1) * D) + (N₀ + (2 * N₀ + 1) * s.m) * D) ≤
          (localCoefficientProduct2 s v ^ ((2 * N₀ + 1) * D)) ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) *
            (⨆ I, v (augmentedMinor z y I)) ^ ((N₀ + (2 * N₀ + 1) * s.m) * D))

def LocalMinorEstimateReduction : Prop :=
  BoundedTangentNormalization → TangentFrameChangePreservesTangency → TangentFrameSubstitution → RestrictedTangentFormHomogeneity → LogFormsHomogeneousAndSpanning → InterpolationDeterminantTransform → HomogeneousSubstitutionDetPower →
    LocalSelectionDeterminantBound → LocalTangentMinorInequality

def TangentHeightBoundFromLocalEstimates : Prop :=
  NonzeroTangentEvaluationDeterminant → LocalTangentMinorInequality → HeightBoundFromLocalInequalities → CoefficientFactorBounds → TangentMinorHeightLowerBound2

end ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound
