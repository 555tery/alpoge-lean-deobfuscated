/- Reading edition
Formulates local bounds for normalized tangent frames and evaluation determinants,
together with coefficient support conditions and a passage from local inequalities to
global heights.
-/

module
public import P.Arithmetic.T.TangentIncidenceRadicalReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound

open MvPolynomial _root_.Height

def BoundedTangentNormalization : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F)
    (b : Fin (r + 1)), augmentedMinor z y ≠ 0 → z b ≠ 0 →
    ∃ (G : Matrix (Fin n) (Fin n) F) (c : Fin n → F), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ 1) ∧
      v (z b) ≤ v G.det * ⨆ I, v (augmentedMinor z y I)

def LocalSelectionDeterminantBound : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (s : LogTangentForms ρ)
    (n N₀ a D : ℕ) (τ : Fin D → Fin n → ℤ), N₀ ≤ (s.m + 1) * a → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (v : AbsoluteValue F ℝ)
    (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (b b₀ : Fin (r + 1))
    (selectionMatrix : Fin D → (Fin a → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1))),
    (∀ j, IsTangentVectorAt3 ρ z (y j)) → z b ≠ 0 → (∀ l, v (z l) ≤ v (z b)) → (∀ j l, v (y j l) ≤ 1) →
      v (evaluationMatrix2 τ fun k => formProduct (restrictedTangentForm s z y b₀) (tangentWedgeForm z y) (selectionMatrix k).1 (selectionMatrix k).2).det *
          v (z b) ^ (((s.m + 1) * a - N₀) * D) ≤
        Λ * localCoefficientProduct2 s v ^ (a * D) * v (z b₀) ^ ((s.M + s.m + 1) * a * D) ∧
      (IsNonarchimedean v →
        v (evaluationMatrix2 τ fun k => formProduct (restrictedTangentForm s z y b₀) (tangentWedgeForm z y) (selectionMatrix k).1 (selectionMatrix k).2).det *
            v (z b) ^ (((s.m + 1) * a - N₀) * D) ≤
          localCoefficientProduct2 s v ^ (a * D) * v (z b₀) ^ ((s.M + s.m + 1) * a * D))

def HeightBoundFromLocalInequalities : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (c : AbsoluteValue F ℝ → ℝ), (∀ v, 1 ≤ c v) →
    (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := F) => c v).Finite →
    ∃ C : ℝ, ∀ (α β γ δ : ℕ) (κ π : Type) [Fintype κ] [Fintype π] (u w : F) (Z : κ → F) (P : π → F), u ≠ 0 →
      w ≠ 0 → (∀ v, (v ∈ AdmissibleAbsValues.archAbsVal (K := F) ∨ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F)) →
        v u ^ α * (⨆ i, v (Z i)) ^ β ≤ c v * v w ^ γ * (⨆ i, v (P i)) ^ δ) →
      β * logHeight Z ≤ δ * logHeight P + C

def CoefficientFactorBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (s : LogTangentForms ρ), (∀ v, 1 ≤ localCoefficientProduct2 s v) ∧
      (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := F) => localCoefficientProduct2 s v).Finite

end ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound
