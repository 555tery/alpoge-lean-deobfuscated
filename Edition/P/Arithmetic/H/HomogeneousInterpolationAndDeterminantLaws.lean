/- Reading edition
Defines spanning and interpolation statements for homogeneous polynomials, transformation
laws for augmented minors, and reductions for determinants of linear substitutions.
-/

module
public import P.Arithmetic.T.TangentFramePolynomialConstructions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound

open MvPolynomial

def LogFormsHomogeneousAndSpanning : Prop :=
  ∀ (K : Type) [Field K] (r n : ℕ) (z : Fin (r + 1) → K) (y : Fin n → Fin (r + 1) → K),
    (∀ p, (tangentWedgeForm z y p).IsHomogeneous 1) ∧
      (augmentedMinor z y ≠ 0 → ∀ j, (X j : MvPolynomial (Fin n) K) ∈ Submodule.span K (Set.range (tangentWedgeForm z y)))

def AugmentedMinorFrameChange : Prop :=
  ∀ (K : Type) [CommRing K] (κ : Type) (n : ℕ) (z : κ → K) (y : Fin n → κ → K) (G : Matrix (Fin n) (Fin n) K)
    (c : Fin n → K) (I : Fin (n + 1) → κ),
    augmentedMinor z (fun j => ∑ k, G j k • y k + c j • z) I = G.det * augmentedMinor z y I

def HomogeneousFormProductSpanning : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (α π : Type) (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K)
    (m N₀ : ℕ), 0 < m → (∀ e, (ω e).IsHomogeneous m) → (∀ p, (l p).IsHomogeneous 1) →
    (∀ j, (X j : MvPolynomial (Fin n) K) ∈ Submodule.span K (Set.range l)) →
    (∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N₀ → q ∈ Ideal.span (Set.range ω)) →
    ∀ (a : ℕ) (q : MvPolynomial (Fin n) K), q.IsHomogeneous (N₀ + a * m) →
      q ∈ Submodule.span K (Set.range fun AB : (Fin a → α) × (Fin N₀ → π) => formProduct ω l AB.1 AB.2)

def VariablePowersIdealContainment : Prop :=
  ∀ (K : Type) [Field K] (n k : ℕ) (J : Ideal (MvPolynomial (Fin n) K)), 0 < n → (∀ j, X j ^ k ∈ J) →
    ∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous (n * k) → q ∈ J

def UnisolventBasisSelection : Prop :=
  ∀ (K : Type) [Field K] (n N D : ℕ) (τ : Fin D → Fin n → ℤ), IsUnisolvent K τ N →
    ∀ (β : Type) (e : β → MvPolynomial (Fin n) K), (∀ b, (e b).IsHomogeneous N) →
      (∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N → q ∈ Submodule.span K (Set.range e)) →
      ∃ selectionMatrix : Fin D → β, (evaluationMatrix2 τ (e ∘ selectionMatrix)).det ≠ 0

def IntegerUnisolventPoints : Prop :=
  ∀ n N : ℕ, ∃ (D : ℕ) (τ : Fin D → Fin n → ℤ), ∀ (K : Type) [Field K] [CharZero K], IsUnisolvent K τ N

def InterpolationDeterminantTransform : Prop :=
  ∀ (K : Type) [Field K] (n N D : ℕ) (τ : Fin D → Fin n → ℤ), IsUnisolvent K τ N →
    Module.finrank K (homogeneousSubmodule (Fin n) K N) = D ∧
      ∀ (G : Matrix (Fin n) (Fin n) K) (e : Fin D → MvPolynomial (Fin n) K), (∀ k, (e k).IsHomogeneous N) →
        (evaluationMatrix2 τ fun k => subst G (e k)).det = LinearMap.det (homogeneousSubstitution5 G N) * (evaluationMatrix2 τ e).det

def HomogeneousSubstitutionComposition : Prop :=
  ∀ (K : Type) [Field K] (n N : ℕ) (G H : Matrix (Fin n) (Fin n) K),
    homogeneousSubstitution5 (G * H) N = (homogeneousSubstitution5 H N).comp (homogeneousSubstitution5 G N)

def DiagonalSubstitutionDeterminant : Prop :=
  ∀ (K : Type) [Field K] (n N : ℕ) (d : Fin n → K),
    LinearMap.det (homogeneousSubstitution5 (Matrix.diagonal d) N) ^ n =
      (∏ i, d i) ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))

def TransvectionSubstitutionDeterminant : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (i j : Fin n) (c : K), i ≠ j →
    LinearMap.det (homogeneousSubstitution5 (Matrix.transvection i j c) N) = 1

def HomogeneousSubstitutionDetPower : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (G : Matrix (Fin n) (Fin n) K),
    LinearMap.det (homogeneousSubstitution5 G N) ^ n = G.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))

def SubstitutionDeterminantReduction : Prop := HomogeneousSubstitutionComposition → DiagonalSubstitutionDeterminant →
    TransvectionSubstitutionDeterminant → HomogeneousSubstitutionDetPower

end ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound
