/- Reading edition
Defines minimal Lie-closed rational subspaces containing a point and an effective
companion condition giving bounded integral spanning vectors and denominators, then
asserts such companions exist uniformly.
-/

import P.SpecialPoints.E.EffectiveZilberPinkFormulations

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2
open PureShimura2 Matrix

variable {n : ℕ} (L : LieLattice2 n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → Frame2 L J₀ → ℂ)

def isMinimalLieSpan (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  IsLeast {U | (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ J ∈ domain2 L J₀ U} U

def Over (K : IntermediateField ℚ ℂ) (J : Fin n → ℝ) : Prop :=
  J ∈ hermitianDomain2 L J₀ ∧ ∀ x ∈ cone2 L J₀ θ {J}, ∀ i j, x i / x j ∈ K

def EffectiveSubspaceAndDenominatorBounds (M : ℕ) (ζ : ℂ) (κ : ℕ) : Prop :=
  ∀ D K, FinitelyGeneratedOfDegree2 D K → ζ ∈ K → ∀ J, Over L J₀ θ K J →
    (∃ γ ∈ level2 L J₀ M, ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, |a i| ≤ (κ * D) ^ κ) ∧
      isMinimalLieSpan L J₀ (Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)) (act2 γ J)) ∧
    ∀ U (φ : Matrix (Fin n) (Fin n) ℚ), isMinimalLieSpan L J₀ U J → (∀ x ∈ U, ∀ y ∈ U, φ *ᵥ (ad L ℚ x *ᵥ y) =
        ad L ℚ (φ *ᵥ x) *ᵥ (φ *ᵥ y)) →
      Over L J₀ θ K (φ.map (Rat.cast : ℚ → ℝ) *ᵥ J) → ∃ N : ℕ, 0 < N ∧ N ≤ (κ * D) ^ κ ∧ ∀ a : Fin n → ℤ,
        (fun i => (a i : ℚ)) ∈ U → ∃ b : Fin n → ℤ, ((N : ℚ) • φ *ᵥ fun i => (a i : ℚ)) = fun i => (b i : ℚ)

def importedTwoVarietyStatement : Prop := everyAtom fun L J₀ M s => ∃ (r : ℕ) (θ : Fin r → Frame2 L J₀ → ℂ), ∃ ζ,
  ImportedModel L J₀ θ M (ackermannBound2 s) ζ ∧ EffectiveSubspaceAndDenominatorBounds L J₀ θ M ζ (ackermannBound2 s)

end PureShimuraBounds2
