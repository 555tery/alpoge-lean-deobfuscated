import RationalAbc.Elimination.SubspaceReduction
import RationalAbc.Elimination.WeightedRemainder
import Mathlib

/-!
# Interfaces for the leading-coefficient relation and determinant

Project 11, P.M90124. Original mathematics: Alpöge–Anonymous–Claude.
These are the common hypotheses and target predicates, not proof imports.
The interface names match the parallel leading-coefficient-relation branch.
-/

open MvPolynomial Finsupp
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M90124 · lines 7–8
def WeightAtMost {σ R : Type} [CommSemiring R] (w : σ → ℕ) (Q : MvPolynomial σ R) (y : ℕ) : Prop :=
  ∀ a ∈ Q.support, weight w a ≤ y

-- Project 11 · P.M90124 · lines 42–46
structure TriangularShift {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) : Prop where
  base : ∀ v ∉ Set.range f, τ (X v) = C (X v)
  lead : ∀ v, ∀ β ∈ (τ (X (f v)) - X v).support, weight (w ∘ f) β < w (f v)
  total : ∀ Q y, WeightAtMost w Q y → ∀ β, ∀ a ∈ ((τ Q).coeff β).support, weight w a + weight (w ∘ f) β ≤ y

-- Project 11 · P.M90124 · lines 48–50
def liftShiftPolynomial {σ φ K : Type} [Field K] (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (Q : MvPolynomial σ K) : MvPolynomial φ (Polynomial (MvPolynomial σ K)) :=
  C Polynomial.X * MvPolynomial.map Polynomial.C (τ Q)

-- Project 11 · P.M90124 · lines 52–60
structure RelationHypotheses {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g : ℕ) : Prop where
  shift : TriangularShift w f τ
  fg : U.FG
  weightBound : ∀ Q ∈ U, WeightAtMost w Q γ
  lt : γ < g
  box : ∀ v, a v * w (f v) = g
  complementWitness : ∃ R ∈ Ideal.span (U : Set (MvPolynomial σ K)), R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ

-- Project 11 · P.M90124 · lines 62–68
def LeadingCoefficientRelation : Prop :=
  ∀ (σ φ K : Type) [Fintype σ] [Fintype φ] [Field K] [Infinite K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g : ℕ), RelationHypotheses w f τ U a γ g →
    ∃ f₀ ∈ U, ∃ (h : φ → MvPolynomial σ K) (M : Polynomial (MvPolynomial σ K)),
      (∀ v, h v ∈ U) ∧ M.leadingCoeff ≠ 0 ∧ M.leadingCoeff ∈ supported K (Set.range f)ᶜ ∧
      C M ∈ Ideal.span (insert (liftShiftPolynomial τ f₀) (Set.range fun v => X v ^ a v + liftShiftPolynomial τ (h v)))

-- Project 11 · P.M90124 · lines 97–97
def LeadingCoefficientRelationFromReduction : Prop := PolynomialDependence → SubspaceReduction → LeadingCoefficientRelation

end RationalAbcReading.Elimination
