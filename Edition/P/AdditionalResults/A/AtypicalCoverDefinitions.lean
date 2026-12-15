/- Reading edition
Defines a finite cover of atypical subvarieties by sets of controlled count and
complexity, a uniform version with explicit constants over congruence subgroups, and its
explicit specialization.
-/

import P.AdditionalResults.E.ExplicitOptimalSubvarietyBounds

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.X
open Siegel2
variable {g : ℕ}

def AtypicalCover (Γ : Subgroup (SubFamily g)) (K : Set ℂ) (M : ℕ) (ω ω' : ℝ) (S V : Set (CoordinateFamily g)) : Prop :=
  ∃ 𝒬 : Set (Set (CoordinateFamily g)), 𝒬.Finite ∧ (𝒬.ncard : ℝ) ≤ ω ∧
    (∀ Q ∈ 𝒬, Atypical2 (forms2 Γ) Γ S V Q ∧ HasBoundedThetaRelations K M (dim (forms2 Γ) Q) ω Q ∧
      ∃ T, IsLeast {T | IsSpecialSet Γ T ∧ Q ⊆ T} T ∧ ComplexityAtMost2 Γ ω' T) ∧
    ∀ W, Atypical2 (forms2 Γ) Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def AtypicalCoverBounds (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (SubFamily g), (∀ γ : SubFamily g, CongruentMod M γ.1 1 → γ ∈ Γ) → ∀ S V, IsSpecialSet Γ S → Closed2 (forms2 Γ) V → V ⊆ S →
    ∀ δ D e K, 0 < e → FinitelyGeneratedOfDegree2 D K → IsCutOutByThetaEquations K M δ V →
      AtypicalCover Γ K M (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) S V

def ExplicitAtypicalCover : Prop := ∀ g M, 0 < M → level2 g ∣ M → AtypicalCoverBounds g M (SampleDomain g M) (ackermannBound2 M)

end GrowthBounds.X
